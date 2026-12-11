#include "share/atspre_staload.hats"
#use array as A
#use builder as B
#use env as E
#use list as L
#use process as P
#use result as R

(* The microbenchmark of the fast SHA-256 (sha256#40, sha256#91; it replaces
   tests/bench/run.sh, now this program): hashes 1 MiB many times and reports time a MiB and
   instructions a byte.

     dist/debug/bench_run <repository-dir> [debug|release]

   Run from the root of a checkout of sha256, committed (bats upload refuses a
   dirty tree), with bats on PATH. Native only. It copies the repository to
   dist/bench-work/repo, uploads the checkout into the copy (the only sha256
   there), locks and builds the tests/bench/bench package against the copy, and
   prints, for hash, for the incremental API (pieces of 4096 bytes) and for
   proved_hash, the least wall time a MiB of 5 runs of 20 MiB and, when
   valgrind is there, the instructions a byte measured by callgrind as the
   difference of a run of 3 MiB and a run of 1 MiB (so the fill of the buffer
   is not counted). The digest of hash and of proved is the same; the
   incremental API hashes the first 4096 bytes 256 times, a message of its own,
   so its digest is another one, the same in every run. *)

fn die (msg: string): void = let
  val () = prerrln! (msg)
in exit_void(1) end

(* ---- an argument entry, from a string or from bytes ---- *)

fn arg {sn:nat | sn <= 1024} (s: string sn): $P.arg_entry = let
  var b = $B.create()
  val () = $B.bput(b, s)
  val @(arr, len) = $B.into_arr(b)
in @(arr, len) end

fn arg_joined {sp:nat | sp <= 1024}{st:nat | st <= 1024}
  (head: string sp, tail: string st): $P.arg_entry = let
  var b = $B.create()
  val () = $B.bput(b, head)
  val () = $B.bput(b, tail)
  val @(arr, len) = $B.into_arr(b)
in @(arr, len) end

fn arg_path {sp:nat | sp <= 1024}{sm:nat | sm <= 1024}{st:nat | st <= 1024}
  (head: string sp, middle: string sm, tail: string st): $P.arg_entry = let
  var b = $B.create()
  val () = $B.bput(b, head)
  val () = $B.bput(b, middle)
  val () = $B.bput(b, tail)
  val @(arr, len) = $B.into_arr(b)
in @(arr, len) end

fun copy_range {l:agz}{n:pos}{lo:agz}{c:pos}{s:nat}{len:nat | len <= c; s + len <= n}{i:nat | i <= len} .<len - i>.
  (src: !$A.arr(byte, l, n), start: int s, dst: !$A.arr(byte, lo, c), len: int len, i: int i): void =
  if i >= len then ()
  else let
    val () = $A.set<byte>(dst, i, $A.get<byte>(src, start + i))
  in copy_range(src, start, dst, len, i + 1) end

(* The bytes start up to stop of src, an entry of their own *)
fn arg_bytes {l:agz}{n:pos}{s:nat}{e:nat | s < e; e <= n; e - s <= 524288}
  (src: !$A.arr(byte, l, n), start: int s, stop: int e): $P.arg_entry = let
  val len = stop - start
  val dst = $A.alloc<byte>(len)
  val () = copy_range(src, start, dst, len, 0)
in @(dst, len) end

(* ---- the answer of a command, as bytes ---- *)

stadef FLAT_CAP = 65536

fn alloc_flat (): [l:agz] $A.arr(byte, l, FLAT_CAP) = $A.alloc<byte>(65536)


fun put_bytes {l:agz}{c:pos}{n:nat | n <= c}{i:nat | i <= n} .<n - i>.
  (a: !$A.arr(byte, l, c), n: int n, i: int i, to_error: bool): void =
  if i >= n then ()
  else let
    val ch = int2char0(byte2int0($A.get<byte>(a, i)))
    val () = (if to_error then prerr_char(ch) else print_char(ch))
  in put_bytes(a, n, i + 1, to_error) end

fun put_chunks {k:nat} .<k>. (cs: $B.rope_sized_list(k), to_error: bool): void =
  case+ cs of
  | ~$B.rope_sized_nil() => ()
  | ~$B.rope_sized_cons(a, n, rest) => let
      val () = put_bytes(a, n, 0, to_error)
      val () = $A.free<byte>(a)
    in put_chunks(rest, to_error) end

fn put_rope (r: $B.sized_rope, to_error: bool): void =
  put_chunks($B.sized_rope_chunks(r), to_error)

fn free_rope (r: $B.sized_rope): void = let
  val cs = $B.sized_rope_chunks(r)
in $B.rope_sized_list_free(cs) end

(* The ends of the chunks, one after the other, in one array of FLAT_CAP bytes:
   how many bytes it holds; text past FLAT_CAP is a failure, said *)

fun flatten_bytes {l:agz}{c:pos}{n:nat | n <= c}{i:nat | i <= n}{lo:agz}{p:nat | p <= FLAT_CAP} .<n - i>.
  (a: !$A.arr(byte, l, c), n: int n, i: int i, out: !$A.arr(byte, lo, FLAT_CAP), pos: int p): [q:nat | q <= FLAT_CAP] int q =
  if i >= n then pos
  else if pos >= 65536 then (let val () = die("a command wrote more than 65536 bytes") in pos end)
  else let
    val () = $A.set<byte>(out, pos, $A.get<byte>(a, i))
  in flatten_bytes(a, n, i + 1, out, pos + 1) end

fun flatten_chunks {k:nat}{lo:agz}{p:nat | p <= FLAT_CAP} .<k>.
  (cs: $B.rope_sized_list(k), out: !$A.arr(byte, lo, FLAT_CAP), pos: int p): [q:nat | q <= FLAT_CAP] int q =
  case+ cs of
  | ~$B.rope_sized_nil() => pos
  | ~$B.rope_sized_cons(a, n, rest) => let
      val q = flatten_bytes(a, n, 0, out, pos)
      val () = $A.free<byte>(a)
    in flatten_chunks(rest, out, q) end

(* ---- reading numbers out of text ---- *)

(* Does the string s lie in the bytes of a from i *)
fun matches_at {l:agz}{c:pos}{m:nat | m <= c}{sn:nat}{j:nat | j <= sn}{i:nat} .<sn - j>.
  (a: !$A.arr(byte, l, c), m: int m, s: string sn, j: int j, i: int i): bool =
  if j >= sz2i(string1_length(s)) then true
  else if i + j >= m then false
  else if byte2int0($A.get<byte>(a, i + j)) = char2int0(s[j]) then matches_at(a, m, s, j + 1, i)
  else false

(* The place after the first s at or after i in the first m bytes, or ~1 *)
fun after_text {l:agz}{c:pos}{m:nat | m <= c}{sn:nat}{i:nat | i <= m} .<m - i>.
  (a: !$A.arr(byte, l, c), m: int m, s: string sn, i: int i): [r:int | r >= ~1] int r =
  if i >= m then ~1
  else if matches_at(a, m, s, 0, i) then i + sz2i(string1_length(s))
  else after_text(a, m, s, i + 1)

(* The digits from i, as a number (at most 9 digits), and the place after them *)
fun digits_from {l:agz}{c:pos}{m:nat | m <= c}{i:nat | i <= m}{k:nat | k <= 9} .<m - i>.
  (a: !$A.arr(byte, l, c), m: int m, i: int i, value: int, count: int k)
  : @(int, [j:nat | i <= j; j <= m] int j) =
  if i >= m then @(value, i)
  else let
    val v = byte2int0($A.get<byte>(a, i))
  in
    if v >= 48 && v <= 57 then
      (if count >= 9 then (let val () = die("a number of more than 9 digits") in @(value, i) end)
       else digits_from(a, m, i + 1, value * 10 + (v - 48), count + 1))
    else @(value, i)
  end

(* The digits from i as a number of at most 15 digits, for a count of instructions *)
fun digits_wide {l:agz}{c:pos}{m:nat | m <= c}{i:nat | i <= m}{k:nat | k <= 15} .<m - i>.
  (a: !$A.arr(byte, l, c), m: int m, i: int i, value: llint, count: int k): llint =
  if i >= m then value
  else let
    val v = byte2int0($A.get<byte>(a, i))
  in
    if v >= 48 && v <= 57 then
      (if count >= 15 then (let val () = die("a number of more than 15 digits") in value end)
       else digits_wide(a, m, i + 1, value * 10LL + g0int2int_int_llint(v - 48), count + 1))
    else value
  end

(* The number that follows the first s in the first m bytes of a: the digits
   before a point and the two after it, as hundredths *)
fn hundredths_after {l:agz}{c:pos}{m:nat | m <= c}{sn:nat}
  (a: !$A.arr(byte, l, c), m: int m, s: string sn): int = let
  val p = after_text(a, m, s, 0)
in
  if p < 0 then (let val () = die("the benchmark did not print its time") in 0 end)
  else let
    val p1 = (if p <= m then p else m): [p1:nat | p1 <= m] int p1
    val @(whole, q) = digits_from(a, m, p1, 0, 0)
  in
    if q < m then
      (if byte2int0($A.get<byte>(a, q)) = 46 then let
         val @(frac, r) = digits_from(a, m, q + 1, 0, 0)
       in
         if r = q + 3 then whole * 100 + frac
         else (let val () = die("the benchmark's time has no two decimals") in 0 end)
       end
       else (let val () = die("the benchmark's time has no decimals") in 0 end))
    else (let val () = die("the benchmark's time has no decimals") in 0 end)
  end
end

(* The number that follows the first s, as a count of instructions *)
fn count_after {l:agz}{c:pos}{m:nat | m <= c}{sn:nat}
  (a: !$A.arr(byte, l, c), m: int m, s: string sn): llint = let
  val p = after_text(a, m, s, 0)
in
  if p < 0 then (let val () = die("callgrind did not print its count") in 0LL end)
  else let
    val p1 = (if p <= m then p else m): [p1:nat | p1 <= m] int p1
  in digits_wide(a, m, p1, 0LL, 0) end
end

(* ---- running commands ---- *)

fn run_ok {sn:nat | sn < 524288} (what: string, program: string sn, arguments: $L.listv($P.arg_entry)): void =
  case+ $P.run_or_fail(program, arguments) of
  | ~$R.ok(out) => free_rope(out)
  | ~$R.err(f) => let
      val () = put_rope($P.run_failure_message(f), true)
    in die(what) end

fn run_ok_in {sn:nat | sn < 524288}{sd:nat | sd < 524288}
  (what: string, program: string sn, directory: string sd, arguments: $L.listv($P.arg_entry)): void =
  case+ $P.run_or_fail_in_directory(program, directory, arguments) of
  | ~$R.ok(out) => free_rope(out)
  | ~$R.err(f) => let
      val () = put_rope($P.run_directory_failure_message(f), true)
    in die(what) end

(* A command of the benchmark: its status must be 0; what it wrote to stdout
   and to stderr, in the arrays given (of FLAT_CAP bytes), and how many bytes each holds *)
fn run_flat {sn:nat | sn < 524288}{lo:agz}{le:agz}
  (what: string, program: string sn, arguments: $L.listv($P.arg_entry),
   flat_out: !$A.arr(byte, lo, FLAT_CAP), flat_err: !$A.arr(byte, le, FLAT_CAP))
  : @([mo:nat | mo <= FLAT_CAP] int mo, [me:nat | me <= FLAT_CAP] int me) =
  case+ $P.run_status(program, arguments) of
  | ~$R.ok(e) => let
      val+ ~$P.run_exit_mk(status, out, err) = e
      val mo = flatten_chunks($B.sized_rope_chunks(out), flat_out, 0)
      val me = flatten_chunks($B.sized_rope_chunks(err), flat_err, 0)
      val () = (if status = 0 then () else (let
        val () = put_bytes(flat_err, me, 0, true)
      in die(what) end))
    in @(mo, me) end
  | ~$R.err(f) => let
      val () = put_rope($P.run_failure_message(f), true)
      val () = die(what)
    in @(0, 0) end

(* ---- the benchmark ---- *)

(* env BENCH_API=<api> BENCH_ITERATIONS=<iterations> <rest> *)
fn bench_env {sa:nat | sa <= 64}{si:nat | si <= 16}
  (api: string sa, iterations: string si, rest: $L.listv($P.arg_entry)): $L.listv($P.arg_entry) =
  $L.list_vt_cons(arg_joined("BENCH_API=", api),
    $L.list_vt_cons(arg_joined("BENCH_ITERATIONS=", iterations), rest))

fn bench_binary {sm:nat | sm <= 16} (mode: string sm): $P.arg_entry =
  arg_path("dist/bench-work/w/dist/", mode, "/bench")

(* One run: its time in hundredths of a millisecond a MiB, and what it wrote to
   stdout (the digest) *)
fn timed_run {sa:nat | sa <= 64}{sm:nat | sm <= 16} (api: string sa, mode: string sm)
  : [lo:agz][mo:nat | mo <= FLAT_CAP] @(int, $A.arr(byte, lo, FLAT_CAP), int mo) = let
  val args = bench_env(api, "20", $L.list_vt_cons(bench_binary(mode), $L.list_vt_nil()))
  val out = alloc_flat()
  val err = alloc_flat()
  val @(mo, me) = run_flat("the benchmark", "env", args, out, err)
  val h = hundredths_after(err, me, "MiB: ")
  val () = $A.free<byte>(err)
in @(h, out, mo) end

fun more_runs {sa:nat | sa <= 64}{sm:nat | sm <= 16}{n:nat} .<n>.
  (api: string sa, mode: string sm, n: int n, least: int): int =
  if n > 0 then let
    val @(h, out, _) = timed_run(api, mode)
    val () = $A.free<byte>(out)
  in more_runs(api, mode, n - 1, (if h < least then h else least)) end
  else least

(* The instructions callgrind counts for a run of the given MiB *)
fn instructions {sa:nat | sa <= 64}{si:nat | si <= 16}{sm:nat | sm <= 16}
  (api: string sa, iterations: string si, mode: string sm): llint = let
  val rest = $L.list_vt_cons(arg("valgrind"), $L.list_vt_cons(arg("--tool=callgrind"),
    $L.list_vt_cons(arg("--callgrind-out-file=dist/bench-work/callgrind.out"),
      $L.list_vt_cons(bench_binary(mode), $L.list_vt_nil()))))
  val out = alloc_flat()
  val err = alloc_flat()
  val @(_, me) = run_flat("callgrind", "env", bench_env(api, iterations, rest), out, err)
  val n = count_after(err, me, "Collected : ")
  val () = $A.free<byte>(out)
  val () = $A.free<byte>(err)
in n end

fn has_valgrind (): bool =
  case+ $P.run_status("valgrind", $L.list_vt_cons(arg("--version"), $L.list_vt_nil())) of
  | ~$R.ok(e) => let val () = $P.run_exit_free(e) in true end
  | ~$R.err(f) => let val () = free_rope($P.run_failure_message(f)) in false end

fn print_hundredths (h: int): void = let
  val () = print! (h / 100, ".")
  val () = (if h mod 100 < 10 then print! ("0") else ())
in print! (h mod 100) end

fn print_per_byte (one: llint, three: llint): void = let
  val d = (three - one) / 2LL
  val whole = d / 1048576LL
  val tenths = ((d mod 1048576LL) * 10LL + 524288LL) / 1048576LL
  val () = (if tenths >= 10LL then print! (whole + 1LL, ".0")
            else print! (whole, ".", tenths))
in println! (" (callgrind, (3 MiB - 1 MiB) / 2 MiB)") end

fn bench_api {sa:nat | sa <= 64}{sm:nat | sm <= 16} (api: string sa, mode: string sm, valgrind: bool): void = let
  val () = println! ("== ", mode, ", ", api)
  val @(first, _, _) = (let val @(h, out, mo) = timed_run(api, mode) val () = $A.free<byte>(out) in @(h, 0, 0) end)
  val @(last, digest, mo) = timed_run(api, mode)
  val least = more_runs(api, mode, 3, (if last < first then last else first))
  val () = print! ("time: ")
  val () = print_hundredths(least)
  val () = println! (" ms a MiB (least of 5 runs of 20 MiB)")
  val () = put_bytes(digest, mo, 0, false)
  val () = $A.free<byte>(digest)
in
  if valgrind then let
    val one = instructions(api, "1", mode)
    val three = instructions(api, "3", mode)
    val () = print! ("instructions a byte: ")
  in print_per_byte(one, three) end
  else ()
end

fn bench_all {sm:nat | sm <= 16} (mode: string sm): void = let
  val valgrind = has_valgrind()
  val () = bench_api("hash", mode, valgrind)
  val () = bench_api("incremental", mode, valgrind)
in bench_api("proved", mode, valgrind) end

(* ---- the work directory ---- *)

fn work_clean (): void =
  run_ok("rm of dist/bench-work", "rm",
    $L.list_vt_cons(arg("-rf"), $L.list_vt_cons(arg("dist/bench-work"), $L.list_vt_nil())))

fn mode_arg (release: bool): $P.arg_entry =
  if release then arg("release") else arg("debug")

fn prepare {l:agz}{n:pos}{s:nat}{e:nat | s < e; e <= n; e - s <= 524288}
  (a: !$A.arr(byte, l, n), start: int s, stop: int e, release: bool): void = let
  val () = work_clean()
  val () = run_ok("mkdir of dist/bench-work", "mkdir",
    $L.list_vt_cons(arg("-p"), $L.list_vt_cons(arg("dist/bench-work"), $L.list_vt_nil())))
  val () = run_ok("copy of the repository", "cp",
    $L.list_vt_cons(arg("-R"), $L.list_vt_cons(arg_bytes(a, start, stop),
      $L.list_vt_cons(arg("dist/bench-work/repo"), $L.list_vt_nil()))))
  val () = run_ok("removing the copy's sha256", "rm",
    $L.list_vt_cons(arg("-rf"), $L.list_vt_cons(arg("dist/bench-work/repo/sha256"), $L.list_vt_nil())))
  val () = run_ok("bats upload", "bats",
    $L.list_vt_cons(arg("upload"), $L.list_vt_cons(arg("--repository"),
      $L.list_vt_cons(arg("dist/bench-work/repo"), $L.list_vt_nil()))))
  val () = run_ok("copy of tests/bench/bench", "cp",
    $L.list_vt_cons(arg("-R"), $L.list_vt_cons(arg("tests/bench/bench"),
      $L.list_vt_cons(arg("dist/bench-work/w"), $L.list_vt_nil()))))
  val () = run_ok_in("bats lock", "bats", "dist/bench-work/w",
    $L.list_vt_cons(arg("lock"), $L.list_vt_cons(arg("--dev"), $L.list_vt_cons(arg("--repository"),
      $L.list_vt_cons(arg("../repo"), $L.list_vt_nil())))))
  val () = run_ok_in("bats build", "bats", "dist/bench-work/w",
    $L.list_vt_cons(arg("build"), $L.list_vt_cons(arg("--only"), $L.list_vt_cons(mode_arg(release),
      $L.list_vt_cons(arg("--only"), $L.list_vt_cons(arg("native"), $L.list_vt_cons(arg("--repository"),
        $L.list_vt_cons(arg("../repo"), $L.list_vt_nil()))))))))
in end

(* ---- arguments: <repository> [debug|release], NUL after each ---- *)

fun find_nul {l:agz}{n:pos}{k:nat | k <= n}{i:nat | i <= k} .<k - i>.
  (a: !$A.arr(byte, l, n), k: int k, i: int i): [j:nat | i <= j; j <= k] int j =
  if i >= k then i
  else if byte2int0($A.get<byte>(a, i)) = 0 then i
  else find_nul(a, k, i + 1)

fun same_text {l:agz}{n:pos}{k:nat | k <= n}{sn:nat}{j:nat | j <= sn}{st:nat} .<sn - j>.
  (a: !$A.arr(byte, l, n), start: int st, s: string sn, j: int j, k: int k): bool =
  if j >= sz2i(string1_length(s)) then true
  else if start + j >= k then false
  else if byte2int0($A.get<byte>(a, start + j)) = char2int0(s[j]) then same_text(a, start, s, j + 1, k)
  else false

fn usage (): void = die("usage: bench_run <repository-dir> [debug|release]")

fn run_arguments {l:agz}{k:nat | k <= 4096}{r:nat | r < k}{r_end:nat | r < r_end; r_end < k}
  (a: !$A.arr(byte, l, 4096), k: int k, repository: int r, repository_end: int r_end): void = let
  val mode = repository_end + 1
  val mode_end = find_nul(a, k, mode)
  val release =
    (if mode >= mode_end then true
     else if same_text(a, mode, "release", 0, k) && mode_end = mode + 7 then true
     else if same_text(a, mode, "debug", 0, k) && mode_end = mode + 5 then false
     else (let val () = usage() in true end)): bool
  val () = prepare(a, repository, repository_end, release)
  val () = (if release then bench_all("release") else bench_all("debug"))
in work_clean() end

implement main0 () = let
  val a = $A.alloc<byte>(4096)
  val k = (case+ $E.args_read(a, 4096) of | ~$R.some(c) => c | ~$R.none() => 0): [c:nat | c <= 4096] int c
  val program_end = find_nul(a, k, 0)
in
  if program_end + 1 < k then let
    val repository = program_end + 1
    val repository_end = find_nul(a, k, repository)
  in
    if repository < repository_end then
      (if repository_end < k then let
         val () = run_arguments(a, k, repository, repository_end)
       in $A.free<byte>(a) end
       else let val () = usage() in $A.free<byte>(a) end)
    else let val () = usage() in $A.free<byte>(a) end
  end
  else let val () = usage() in $A.free<byte>(a) end
end
