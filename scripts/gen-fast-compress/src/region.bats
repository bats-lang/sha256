(* region -- writes the body of the fast SHA-256 block function (`_compress`
   in src/lib.bats): the 64 rounds of FIPS 180-4, section 6.2.2 written out
   one after another, with the round constants as literals and the message
   schedule as named words, so a block needs no table, no schedule array, no
   loop and no eight-word tuple (sha256#88; it replaces gen-fast-compress.py).

     bats --run-in scripts/gen-fast-compress run --repository <dir>
         rewrite the generated region of src/lib.bats
     bats --run-in scripts/gen-fast-compress run --repository <dir> -- --check
         fail when the region is not what this writes

   `bats run` runs the program in this package's directory, so src/lib.bats is
   ../../src/lib.bats. The region is between the two marker lines named in
   `apply`. Every way a run ends is a `failure` or `Done`, and its words are
   the one function `failure_words`, so `bats test` (region_tests.bats) reaches
   each of them. Nothing here is proved (the proved SHA-256 is `proved_hash`);
   the fast code is tested against it and against shasum (tests/dynamic/proved,
   vectors). *)

#include "share/atspre_staload.hats"
#use array as A
#use builder as B
#use env as E
#use file as F
#use result as R

(* Why a run failed, other than a call of the file package *)
#pub datatype failure =
  | Command_line_unreadable
  | Usage
  | Too_large
  | Write_empty
  | Write_cut
  | No_begin_marker
  | No_end_marker
  | End_before_begin
  | Region_differs

(* The call of the file package that failed *)
#pub datatype io_step =
  | Opening
  | Reading
  | Closing
  | Creating
  | Writing

(* How a run, or a step of it, ended *)
#pub datavtype outcome =
  | Done
  | Failed of (failure)
  | Io_failed of (io_step, $F.io_error)

(* What the command line asks: rewrite the region (no argument), check it
   (--check), or neither *)
#pub datavtype mode =
  | Rewrite
  | Check
  | Bad_command of (failure)

(* The words of a failure, for its message *)
#pub fn failure_words (f: failure): string

(* The words before the reason of a call that failed, for its message *)
#pub fn step_words (s: io_step): string

(* Whether o is Done *)
#pub fn is_done (o: !outcome): bool

(* o let go *)
#pub fn outcome_free (o: outcome): void

(* The status of the program for the outcome; a failure's words are written
   on standard error *)
#pub fn report (o: outcome): int

(* The first of the two that failed, else Done *)
#pub fn first_failure (first: outcome, second: outcome): outcome

(* What the answer of a close is *)
#pub fn closed (r: $R.result(int, $F.io_error)): outcome

(* What a write of n bytes that answered o did *)
#pub fn written {n:nat} (o: $F.write_outcome(n), n: int n): outcome

(* The mode the arguments read into b[0, total) ask for (args_read's answer:
   the program's name, a NUL, then each argument and a NUL) *)
#pub fn mode_of {l:agz}{bn:pos}
  (read: $R.option([k:nat | k <= bn] int k), b: !$A.borrow(byte, l, bn)): mode

(* The mode this program's command line asks for *)
#pub fn command_mode (): mode

(* The file at path opened *)
#pub fn open_path {pn:pos | pn < 4096}
  (path: string pn, access: $F.access, opening: $F.opening): $R.result($F.fd, $F.io_error)

(* f closed *)
#pub fn close_fd (f: $F.fd): outcome

(* The chunks written to f, in order, up to the first failure; every chunk is
   freed *)
#pub fun write_chunks {k:nat} (f: !$F.fd, cs: $B.rope_sized_list(k)): outcome

(* What the mode asks, done with the region of the file at input: checked
   against what this writes, or written whole to output *)
#pub fn run {inn,outn:pos | inn < 4096; outn < 4096}
  (m: mode, input: string inn, output: string outn): outcome

(* ---- the round constants, FIPS 180-4 section 4.2.2 ---- *)

fn k_word {t:nat | t < 64} (t: int t): string(8) =
  case+ t of
  | 0 => "428a2f98"
  | 1 => "71374491"
  | 2 => "b5c0fbcf"
  | 3 => "e9b5dba5"
  | 4 => "3956c25b"
  | 5 => "59f111f1"
  | 6 => "923f82a4"
  | 7 => "ab1c5ed5"
  | 8 => "d807aa98"
  | 9 => "12835b01"
  | 10 => "243185be"
  | 11 => "550c7dc3"
  | 12 => "72be5d74"
  | 13 => "80deb1fe"
  | 14 => "9bdc06a7"
  | 15 => "c19bf174"
  | 16 => "e49b69c1"
  | 17 => "efbe4786"
  | 18 => "0fc19dc6"
  | 19 => "240ca1cc"
  | 20 => "2de92c6f"
  | 21 => "4a7484aa"
  | 22 => "5cb0a9dc"
  | 23 => "76f988da"
  | 24 => "983e5152"
  | 25 => "a831c66d"
  | 26 => "b00327c8"
  | 27 => "bf597fc7"
  | 28 => "c6e00bf3"
  | 29 => "d5a79147"
  | 30 => "06ca6351"
  | 31 => "14292967"
  | 32 => "27b70a85"
  | 33 => "2e1b2138"
  | 34 => "4d2c6dfc"
  | 35 => "53380d13"
  | 36 => "650a7354"
  | 37 => "766a0abb"
  | 38 => "81c2c92e"
  | 39 => "92722c85"
  | 40 => "a2bfe8a1"
  | 41 => "a81a664b"
  | 42 => "c24b8b70"
  | 43 => "c76c51a3"
  | 44 => "d192e819"
  | 45 => "d6990624"
  | 46 => "f40e3585"
  | 47 => "106aa070"
  | 48 => "19a4c116"
  | 49 => "1e376c08"
  | 50 => "2748774c"
  | 51 => "34b0bcb5"
  | 52 => "391c0cb3"
  | 53 => "4ed8aa4a"
  | 54 => "5b9cca4f"
  | 55 => "682e6ff3"
  | 56 => "748f82ee"
  | 57 => "78a5636f"
  | 58 => "84c87814"
  | 59 => "8cc70208"
  | 60 => "90befffa"
  | 61 => "a4506ceb"
  | 62 => "bef9a3f7"
  | _ => "c67178f2"

(* ---- writing the region ---- *)

fn put {sn:nat} (r: !$B.sized_rope, s: string sn): void = $B.sized_rope_bput(r, s)

fn put_num (r: !$B.sized_rope, x: int): void = let
  var b = $B.create()
  val () = $B.put_int(b, x)
in $B.sized_rope_append(r, b) end

(* A value of the rounds, by its name: h0 to h7 (the chaining value) are 0 to
   7, a<t> is 100 + t and e<t> is 200 + t. *)
fn put_name (r: !$B.sized_rope, v: int): void =
  if v < 100 then (put(r, "h"); put_num(r, v))
  else if v < 200 then (put(r, "a"); put_num(r, v - 100))
  else (put(r, "e"); put_num(r, v - 200))

fun put_words {t:nat | t <= 16} .<16 - t>. (r: !$B.sized_rope, t: int t): void =
  if t >= 16 then ()
  else let
    val () = put(r, "  val w")
    val () = put_num(r, t)
    val () = put(r, " = _word(data, bo + ")
    val () = put_num(r, 4 * t)
    val () = put(r, ")\n")
  in put_words(r, t + 1) end

fun put_chaining {i:nat | i <= 8} .<8 - i>. (r: !$B.sized_rope, i: int i): void =
  if i >= 8 then ()
  else let
    val () = put(r, "  val h")
    val () = put_num(r, i)
    val () = put(r, " = $A.get<uint>(h, ")
    val () = put_num(r, i)
    val () = put(r, ")\n")
  in put_chaining(r, i + 1) end

fn put_final (r: !$B.sized_rope, i: int, v: int): void = let
  val () = put(r, "  val () = $A.set<uint>(h, ")
  val () = put_num(r, i)
  val () = put(r, ", h")
  val () = put_num(r, i)
  val () = put(r, " + ")
  val () = put_name(r, v)
in put(r, ")\n") end

(* Round t with the working variables a to h named by their values; after it,
   a is the new a, e the new e, and the others move down one. *)
fun put_rounds {t:nat | t <= 64} .<64 - t>.
  (r: !$B.sized_rope, t: int t,
   a: int, b: int, c: int, d: int, e: int, f: int, g: int, hh: int): void =
  if t >= 64 then let
    val () = put_final(r, 0, a)
    val () = put_final(r, 1, b)
    val () = put_final(r, 2, c)
    val () = put_final(r, 3, d)
    val () = put_final(r, 4, e)
    val () = put_final(r, 5, f)
    val () = put_final(r, 6, g)
  in put_final(r, 7, hh) end
  else let
    val () = (if t >= 16 then let
        val () = put(r, "  val w")
        val () = put_num(r, t)
        val () = put(r, " = _schedule(w")
        val () = put_num(r, t - 2)
        val () = put(r, ", w")
        val () = put_num(r, t - 7)
        val () = put(r, ", w")
        val () = put_num(r, t - 15)
        val () = put(r, ", w")
        val () = put_num(r, t - 16)
      in put(r, ")\n") end
      else ())
    val () = put(r, "  val @(e")
    val () = put_num(r, t)
    val () = put(r, ", a")
    val () = put_num(r, t)
    val () = put(r, ") = _round(")
    val () = put_name(r, a)
    val () = put(r, ", ")
    val () = put_name(r, b)
    val () = put(r, ", ")
    val () = put_name(r, c)
    val () = put(r, ", ")
    val () = put_name(r, d)
    val () = put(r, ", ")
    val () = put_name(r, e)
    val () = put(r, ", ")
    val () = put_name(r, f)
    val () = put(r, ", ")
    val () = put_name(r, g)
    val () = put(r, ", ")
    val () = put_name(r, hh)
    val () = put(r, ", 0x")
    val () = put(r, k_word(t))
    val () = put(r, "u + w")
    val () = put_num(r, t)
    val () = put(r, ")\n")
  in put_rounds(r, t + 1, 100 + t, a, b, c, 200 + t, e, f, g) end

fn generate (r: !$B.sized_rope): void = let
  val () = put(r, "  (* the 16 words of the block *)\n")
  val () = put_words(r, 0)
  val () = put(r, "  (* the chaining value *)\n")
  val () = put_chaining(r, 0)
in put_rounds(r, 0, 0, 1, 2, 3, 4, 5, 6, 7) end


(* ---- how a run ends ---- *)

implement failure_words (f) =
  case+ f of
  | Command_line_unreadable() => "the command line cannot be read"
  | Usage() => "usage: gen_fast_compress [--check]"
  | Too_large() => "src/lib.bats is larger than 1 MiB"
  | Write_empty() => "a write of src/lib.bats wrote nothing"
  | Write_cut() => "a write of src/lib.bats was cut short"
  | No_begin_marker() => "src/lib.bats has no begin marker"
  | No_end_marker() => "src/lib.bats has no end marker"
  | End_before_begin() => "the end marker of src/lib.bats is not after the line of its begin marker"
  | Region_differs() => "the generated region of src/lib.bats is not what scripts/gen-fast-compress writes"

implement step_words (s) =
  case+ s of
  | Opening() => "src/lib.bats cannot be opened: "
  | Reading() => "src/lib.bats cannot be read: "
  | Closing() => "src/lib.bats cannot be closed: "
  | Creating() => "src/lib.bats cannot be opened to be written: "
  | Writing() => "src/lib.bats cannot be written: "

implement is_done (o) =
  case+ o of
  | Done() => true
  | Failed(_) => false
  | Io_failed(_, _) => false

implement outcome_free (o) =
  case+ o of
  | ~Done() => ()
  | ~Failed(_) => ()
  | ~Io_failed(_, _) => ()

implement report (o) =
  case+ o of
  | ~Done() => 0
  | ~Failed(f) => let
      val () = prerrln! (failure_words(f))
    in 1 end
  | ~Io_failed(s, e) => let
      val () = prerr! (step_words(s))
      val () = prerrln! ($F.io_error_text(e))
    in 1 end

implement first_failure (first, second) =
  if is_done(first) then let
    val () = outcome_free(first)
  in second end
  else let
    val () = outcome_free(second)
  in first end

implement closed (r) =
  case+ r of
  | ~$R.ok(_) => Done()
  | ~$R.err(e) => Io_failed(Closing(), e)

implement written (o, n) =
  case+ o of
  | ~$F.FullWrite(_) => Done()
  | ~$F.EmptyWrite() => if n > 0 then Failed(Write_empty()) else Done()
  | ~$F.PartialWrite(_, _) => Failed(Write_cut())
  | ~$F.FailedWrite(e) => Io_failed(Writing(), e)

(* ---- the command line ---- *)

(* The first NUL of b[i, k), or k. *)
fun nul_at {l:agz}{bn:pos}{k:nat | k <= bn}{i:nat | i <= k} .<k - i>.
  (b: !$A.borrow(byte, l, bn), k: int k, i: int i): [j:nat | j <= k] int j =
  if i >= k then i
  else if byte2int0($A.read<byte>(b, i)) = 0 then i
  else nul_at(b, k, i + 1)

(* Whether s[0, sn) is at b[p, p + sn). *)
fun matches_at {l:agz}{bn:nat}{sn:nat}{p:nat | p + sn <= bn}{k:nat | k <= sn} .<sn - k>.
  (b: !$A.borrow(byte, l, bn), s: string sn, sn: int sn, p: int p, k: int k): bool =
  if k >= sn then true
  else if byte2int0($A.read<byte>(b, p + k)) = char2int0(s[k]) then matches_at(b, s, sn, p, k + 1)
  else false

implement mode_of (read, b) =
  case+ read of
  | ~$R.none() => Bad_command(Command_line_unreadable())
  | ~$R.some(total) => let
      val first = nul_at(b, total, 0) + 1
    in
      if first >= total then Rewrite()
      else if total - first = 8 then
        (if matches_at(b, "--check", 7, first, 0) then
           (if byte2int0($A.read<byte>(b, first + 7)) = 0 then Check() else Bad_command(Usage()))
         else Bad_command(Usage()))
      else Bad_command(Usage())
    end

implement command_mode () = let
  val buf = $A.alloc<byte>(4096)
  val read = $E.args_read(buf, 4096)
  val @(fz, b) = $A.freeze<byte>(buf)
  val m = mode_of{..}{4096}(read, b)
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in m end

(* ---- the file ---- *)

stadef MAX = 1048576

implement open_path (path, access, opening) = let
  var b = $B.create()
  val () = $B.bput(b, path)
  val @(a, n) = $B.into_arr(b)
  val @(fz, bw) = $A.freeze<byte>(a)
  val @(left, right) = $A.borrow_split<byte>(fz, bw, n)
  val r = $F.file_open(left, n, access, opening, 420)
  val () = $A.drop<byte>(fz, $A.borrow_join<byte>(fz, left, right))
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

implement close_fd (f) = closed($F.file_close(f))

(* Reads f to its end into whole[pos, ...): how it ended, and the count of
   bytes in whole. *)
fun read_all {l:agz}{pos:nat | pos <= MAX} .<MAX - pos>.
  (f: !$F.fd, whole: !$A.arr(byte, l, MAX), pos: int pos): @(outcome, [n:nat | n <= MAX] int n) = let
  val chunk = $A.alloc<byte>(65536)
in
  case+ $F.file_read(f, chunk, 65536) of
  | ~$R.err(e) => let
      val () = $A.free<byte>(chunk)
    in @(Io_failed(Reading(), e), pos) end
  | ~$R.ok(k) =>
      if k = 0 then let
        val () = $A.free<byte>(chunk)
      in @(Done(), pos) end
      else if pos + k > 1048576 then let
        val () = $A.free<byte>(chunk)
      in @(Failed(Too_large()), pos) end
      else let
        val @(fz, bc) = $A.freeze<byte>(chunk)
        val @(left, right) = $A.borrow_split<byte>(fz, bc, k)
        val () = $A.write_borrow(whole, pos, left, k)
        val () = $A.drop<byte>(fz, $A.borrow_join<byte>(fz, left, right))
        val () = $A.free<byte>($A.thaw<byte>(fz))
      in read_all(f, whole, pos + k) end
end

(* The file at path in whole[0, n): how reading it ended, and the count n. *)
fn load {l:agz}{pn:pos | pn < 4096}
  (whole: !$A.arr(byte, l, MAX), path: string pn): @(outcome, [n:nat | n <= MAX] int n) =
  case+ open_path(path, $F.ReadOnly(), $F.OpenExisting()) of
  | ~$R.ok(f) => let
      val @(read, n) = read_all(f, whole, 0)
      val shut = close_fd(f)
    in @(first_failure(read, shut), n) end
  | ~$R.err(e) => @(Io_failed(Opening(), e), 0)

(* The first p from `from` at which s is in b[0, n), if any. *)
fun find {l:agz}{n:nat | n <= MAX}{sn:pos}{p:nat} .<max(n - p, 0)>.
  (b: !$A.borrow(byte, l, MAX), n: int n, s: string sn, sn: int sn, p: int p)
  : $R.option([q:nat | q + sn <= n] int q) =
  if p + sn > n then $R.none()
  else if matches_at(b, s, sn, p, 0) then $R.some(p)
  else find(b, n, s, sn, p + 1)

(* Whether a[0, m) is b[pos, pos + m). *)
fun chunk_same {la:agz}{cap:pos}{m:nat | m <= cap}{l:agz}{pos:nat | pos + m <= MAX}{q:nat | q <= m} .<m - q>.
  (a: !$A.arr(byte, la, cap), m: int m, b: !$A.borrow(byte, l, MAX), pos: int pos, q: int q): bool =
  if q >= m then true
  else if byte2int0($A.get<byte>(a, q)) = byte2int0($A.read<byte>(b, pos + q)) then chunk_same(a, m, b, pos, q + 1)
  else false

(* Whether the chunks hold exactly b[pos, n); every chunk is freed. *)
fun same {k:nat}{l:agz}{n:nat | n <= MAX}{pos:nat | pos <= n} .<k>.
  (cs: $B.rope_sized_list(k), b: !$A.borrow(byte, l, MAX), n: int n, pos: int pos): bool =
  case+ cs of
  | ~$B.rope_sized_nil() => pos = n
  | ~$B.rope_sized_cons(a, m, rest) =>
      if pos + m > n then let
        val () = $A.free<byte>(a)
        val () = $B.rope_sized_list_free(rest)
      in false end
      else let
        val ok = chunk_same(a, m, b, pos, 0)
        val () = $A.free<byte>(a)
      in
        if ok then same(rest, b, n, pos + m)
        else let
          val () = $B.rope_sized_list_free(rest)
        in false end
      end

fun write_each {k:nat} .<k>. (f: !$F.fd, cs: $B.rope_sized_list(k)): outcome =
  case+ cs of
  | ~$B.rope_sized_nil() => Done()
  | ~$B.rope_sized_cons(a, m, rest) => let
      val @(fz, ba) = $A.freeze<byte>(a)
      val @(left, right) = $A.borrow_split<byte>(fz, ba, m)
      val went = written($F.file_write_outcome(f, left, m), m)
      val () = $A.drop<byte>(fz, $A.borrow_join<byte>(fz, left, right))
      val () = $A.free<byte>($A.thaw<byte>(fz))
    in
      if is_done(went) then let
        val () = outcome_free(went)
      in write_each(f, rest) end
      else let
        val () = $B.rope_sized_list_free(rest)
      in went end
    end

implement write_chunks (f, cs) = write_each(f, cs)

(* The chunks written to the file at path, made empty first *)
fn write_out {k:nat}{pn:pos | pn < 4096} (cs: $B.rope_sized_list(k), path: string pn): outcome =
  case+ open_path(path, $F.WriteOnly(), $F.CreateOrTruncate()) of
  | ~$R.ok(f) => let
      val wrote = write_chunks(f, cs)
      val shut = close_fd(f)
    in first_failure(wrote, shut) end
  | ~$R.err(e) => let
      val () = $B.rope_sized_list_free(cs)
    in Io_failed(Creating(), e) end

(* b[0, n) with its region made by generate: checked against b, or written
   to output *)
fn apply {l:agz}{n:nat | n <= MAX}{outn:pos | outn < 4096}
  (check: bool, b: !$A.borrow(byte, l, MAX), n: int n, output: string outn): outcome = let
  (* the marker lines of the region *)
  val bm = "(* begin generated by scripts/gen-fast-compress *)"
  val em = "(* end generated by scripts/gen-fast-compress *)"
  val bn = sz2i(string1_length(bm))
  val en = sz2i(string1_length(em))
  val r = $B.sized_rope_create()
  val made = (case+ find(b, n, bm, bn, 0) of
    | ~$R.none() => Failed(No_begin_marker())
    | ~$R.some(p) =>
        (case+ find(b, n, em, en, 0) of
        | ~$R.none() => Failed(No_end_marker())
        | ~$R.some(j) => let
            val i = p + bn + 1
          in
            if i > j then Failed(End_before_begin())
            else let
              val () = $B.sized_rope_copy(r, b, 0, i)
              val () = generate(r)
              val () = $B.sized_rope_copy(r, b, j, n)
            in Done() end
          end)): outcome
  val chunks = $B.sized_rope_chunks(r)
in
  if is_done(made) then let
    val () = outcome_free(made)
  in
    if check then (if same(chunks, b, n, 0) then Done() else Failed(Region_differs()))
    else write_out(chunks, output)
  end
  else let
    val () = $B.rope_sized_list_free(chunks)
  in made end
end

(* The file at input read, and its region checked or written to output *)
fn regenerate {inn,outn:pos | inn < 4096; outn < 4096}
  (check: bool, input: string inn, output: string outn): outcome = let
  val whole = $A.alloc<byte>(1048576)
  val @(loaded, n) = load(whole, input)
  val @(fz, b) = $A.freeze<byte>(whole)
  val o = (if is_done(loaded) then let
      val () = outcome_free(loaded)
    in apply(check, b, n, output) end
    else loaded): outcome
  val () = $A.drop<byte>(fz, b)
in
  let val () = $A.free<byte>($A.thaw<byte>(fz)) in o end
end

implement run (m, input, output) =
  case+ m of
  | ~Bad_command(f) => Failed(f)
  | ~Check() => regenerate(true, input, output)
  | ~Rewrite() => regenerate(false, input, output)
