#include "share/atspre_staload.hats"
#use array as A
#use builder as B
#use file as F
#use list as L
#use process as P
#use result as R

(* Writes the `expected` files of the dynamic tests digest, sizes and proved
   (sha256#92; it replaces their make-expected.py). Run from the root of a
   checkout of sha256: it first asserts the published digests (FIPS 180-2
   appendix B, FIPS 180-1 appendices A and B, the one-million-a message), then
   writes tests/dynamic/{digest,sizes,proved}/expected.

   Every digest is the answer of `shasum -a 256` or `shasum -a 1` (the platform's
   own tool, on macOS and Linux alike) fed the message on its standard input,
   never of the package under test, so the oracle is not circular. *)

fn die (msg: string): void = let
  val () = prerrln! (msg)
in exit_void(1) end

fn close_fd (f: $F.fd): void = let
  val r = $F.file_close(f)
in $R.discard<int><$F.io_error>(r) end

(* The first k bytes of a, written to f; the array is given back. *)
fn write_prefix {l:agz}{c:pos}{k:nat | k <= c}
  (f: !$F.fd, a: $A.arr(byte, l, c), k: int k): $A.arr(byte, l, c) =
  if k > 0 then let
    val @(fz, b) = $A.freeze<byte>(a)
    val @(left, right) = $A.borrow_split<byte>(fz, b, k)
    val r = $F.file_write(f, left, k)
    val () = (case+ r of
      | ~$R.ok(_) => ()
      | ~$R.err(e) => die($F.io_error_text(e)))
    val whole = $A.borrow_join<byte>(fz, left, right)
    val () = $A.drop<byte>(fz, whole)
  in $A.thaw<byte>(fz) end
  else a

fn emit_str {sn:nat | sn <= 200} (f: !$F.fd, s: string sn): void = let
  var b = $B.create()
  val () = $B.bput(b, s)
  val @(a, n) = $B.into_arr(b)
  val a = write_prefix(f, a, n)
in $A.free<byte>(a) end

fn emit_int (f: !$F.fd, v: int): void = let
  var b = $B.create()
  val () = $B.put_int(b, v)
  val @(a, n) = $B.into_arr(b)
  val a = write_prefix(f, a, n)
in $A.free<byte>(a) end

fn nl (f: !$F.fd): void = emit_str(f, "\n")

fn arg {sn:nat | sn <= 1024} (s: string sn): $P.arg_entry = let
  var b = $B.create()
  val () = $B.bput(b, s)
  val @(arr, len) = $B.into_arr(b)
in @(arr, len) end

(* The first hl characters the child writes, into hex *)
fun copy_hex {lc:agz}{lh:agz}{hl:pos | hl <= 64}{got:nat}{k:nat | k <= 128}{i:nat | i <= k} .<k - i>.
  (chunk: !$A.arr(byte, lc, 128), hex: !$A.arr(byte, lh, 64), hl: int hl,
   got: int got, k: int k, i: int i): [g:nat] int g =
  if i >= k then got
  else if got < hl then let
    val () = $A.set<byte>(hex, got, $A.get<byte>(chunk, i))
  in copy_hex(chunk, hex, hl, got + 1, k, i + 1) end
  else copy_hex(chunk, hex, hl, got, k, i + 1)

(* The child's output is read to its end (a few reads of 128 bytes at most). *)
fun drain {lc:agz}{lh:agz}{hl:pos | hl <= 64}{got:nat}{fuel:nat} .<fuel>.
  (fd: !$F.fd, chunk: !$A.arr(byte, lc, 128), hex: !$A.arr(byte, lh, 64),
   hl: int hl, got: int got, fuel: int fuel): void =
  if fuel > 0 then
    (case+ $F.file_read(fd, chunk, 128) of
    | ~$R.ok(k) =>
        if k = 0 then ()
        else let
          val got2 = copy_hex(chunk, hex, hl, got, k, 0)
        in drain(fd, chunk, hex, hl, got2, fuel - 1) end
    | ~$R.err(e) => die($F.io_error_text(e)))
  else ()

(* The hex digest (hl characters in the first bytes of the result) of the first
   k bytes of a, by `shasum -a <alg>`. *)
fn digest_core {sn:pos | sn <= 8}{hl:pos | hl <= 64}{l:agz}{c:pos}{k:nat | k <= c}
  (alg: string sn, hl: int hl, a: $A.arr(byte, l, c), k: int k)
  : [lh:agz] @($A.arr(byte, l, c), $A.arr(byte, lh, 64)) = let
  val (nul | pa) = $P.path_of_string_proved("shasum")
  val @(fp, bp) = $A.barr_freeze(pa)
  val argv = $L.list_vt_cons(arg("shasum"), $L.list_vt_cons(arg("-a"),
    $L.list_vt_cons(arg(alg), $L.list_vt_nil())))
  val r = $P.spawn_inherit_env_proved(nul | bp, argv, $P.pipe_new(), $P.pipe_new(), $P.inherit())
  val () = $A.cborrow_drop(fp, bp)
  val () = $A.barr_free($A.barr_thaw(fp))
in
  case+ r of
  | ~$R.ok(sp) => let
      val+ ~$P.spawn_pipes_mk(child, sin_p, sout_p, serr_p) = sp
      val+ ~$P.pipe_fd(in_fd) = sin_p
      val a = write_prefix(in_fd, a, k)
      val () = close_fd(in_fd)
      val () = $P.pipe_end_close(serr_p)
      val+ ~$P.pipe_fd(out_fd) = sout_p
      val hex = $A.alloc<byte>(64)
      val chunk = $A.alloc<byte>(128)
      val () = drain(out_fd, chunk, hex, hl, 0, 32)
      val () = $A.free<byte>(chunk)
      val () = close_fd(out_fd)
      val () = (case+ $P.child_wait_outcome(child) of
        | ~$P.child_exited(s) => if s = 0 then () else die("shasum failed")
        | ~$P.child_signaled(_) => die("shasum was killed")
        | ~$P.child_wait_failed(_) => die("waiting for shasum failed")
        | ~$P.child_wait_unexpected(_) => die("shasum ended in an unexpected way"))
    in @(a, hex) end
  | ~$R.err(_) => let
      val () = die("cannot run shasum")
      val h = $A.alloc<byte>(64)
    in @(a, h) end
end

(* Writes the hex of the first k bytes of a to f; a is given back. *)
fn put256 {l:agz}{c:pos}{k:nat | k <= c} (f: !$F.fd, a: $A.arr(byte, l, c), k: int k)
  : $A.arr(byte, l, c) = let
  val @(a, hex) = digest_core("256", 64, a, k)
  val hex = write_prefix(f, hex, 64)
  val () = $A.free<byte>(hex)
in a end

fn put1 {l:agz}{c:pos}{k:nat | k <= c} (f: !$F.fd, a: $A.arr(byte, l, c), k: int k)
  : $A.arr(byte, l, c) = let
  val @(a, hex) = digest_core("1", 40, a, k)
  val hex = write_prefix(f, hex, 40)
  val () = $A.free<byte>(hex)
in a end

(* ---- messages ---- *)

(* kind 0: 97 + i mod p; kind 1: 97 + (i / 4) mod 20 + i mod 4;
   kind 2: the low byte of x, x := (75 x + 74) mod 65537 each byte *)
fun fill {l:agz}{c:pos}{n:nat | n <= c}{i:nat | i <= n}{p:pos | p <= 100}{x:nat | x < 65537} .<n - i>.
  (a: !$A.arr(byte, l, c), n: int n, kind: int, p: int p, i: int i, x: int x): void =
  if i >= n then ()
  else let
    val v = (if kind = 0 then 97 + nmod(i, p)
             else if kind = 1 then 97 + nmod(ndiv(i, 4), 20) + nmod(i, 4)
             else nmod(x, 256)): [v:nat | v < 256] int v
    val () = $A.set<byte>(a, i, $A.int2byte(v))
    val x2 = nmod(75 * x + 74, 65537)
  in fill(a, n, kind, p, i + 1, x2) end

fn gen_msg {n:nat | n <= 1048576}{p:pos | p <= 100}{x:nat | x < 65537}
  (n: int n, kind: int, p: int p, seed: int x): [l:agz][c:pos | n <= c] $A.arr(byte, l, c) = let
  val c = (if n > 0 then n else 1): [c:pos | n <= c; c <= 1048576] int c
  val a = $A.alloc<byte>(c)
  val () = fill(a, n, kind, p, 0, seed)
in a end

fn str_msg {sn:pos | sn <= 200} (s: string sn): [l:agz][c:pos | sn <= c] $A.arr(byte, l, c) = let
  var b = $B.create()
  val () = $B.bput(b, s)
  val @(a, n) = $B.into_arr(b)
in a end

(* ---- the published digests, asserted first ---- *)

fun same_from {lh:agz}{hl:pos | hl <= 64}{i:nat | i <= hl} .<hl - i>.
  (hex: !$A.arr(byte, lh, 64), hl: int hl, s: string hl, i: int i): bool =
  if i >= hl then true
  else if byte2int0($A.get<byte>(hex, i)) = char2int0(s[i]) then same_from(hex, hl, s, i + 1)
  else false

fn check {sn:pos | sn <= 64}{hl:pos | hl <= 64}{lh:agz}
  (name: string, hex: $A.arr(byte, lh, 64), hl: int hl, want: string sn): void = let
  val ok = (if string1_length(want) = hl then same_from(hex, hl, want, 0) else false)
  val () = $A.free<byte>(hex)
in
  if ok then () else let
    val () = prerr! ("published digest differs: ")
  in die(name) end
end

fn want256 {l:agz}{c:pos}{k:nat | k <= c}{sn:pos | sn <= 64}
  (name: string, a: $A.arr(byte, l, c), k: int k, want: string sn): $A.arr(byte, l, c) = let
  val @(a, hex) = digest_core("256", 64, a, k)
  val () = check(name, hex, 64, want)
in a end

fn want1 {l:agz}{c:pos}{k:nat | k <= c}{sn:pos | sn <= 64}
  (name: string, a: $A.arr(byte, l, c), k: int k, want: string sn): $A.arr(byte, l, c) = let
  val @(a, hex) = digest_core("1", 40, a, k)
  val () = check(name, hex, 40, want)
in a end

fn assert_published (): void = let
  val a = gen_msg(0, 0, 1, 0)
  val a = want256("empty", a, 0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
  val a = want1("empty", a, 0, "da39a3ee5e6b4b0d3255bfef95601890afd80709")
  val () = $A.free<byte>(a)
  val a = str_msg("abc")
  val a = want256("abc", a, 3, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  val a = want1("abc", a, 3, "a9993e364706816aba3e25717850c26c9cd0d89d")
  val () = $A.free<byte>(a)
  val a = str_msg("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
  val a = want256("nist-448", a, 56, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
  val a = want1("nist-448", a, 56, "84983e441c3bd26ebaae4aa1f95129e5e54670f1")
  val () = $A.free<byte>(a)
  val a = str_msg("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")
  val a = want256("nist-896", a, 112, "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1")
  val a = want1("nist-896", a, 112, "a49b2446a02c645bf419f995b67091253a04a259")
  val () = $A.free<byte>(a)
  val a = gen_msg(1000000, 0, 1, 0)
  val a = want256("million-a", a, 1000000, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")
  val a = want1("million-a", a, 1000000, "34aa973cd4c4daa4f61eeb2bdbad27316534016f")
  val () = $A.free<byte>(a)
in () end

(* ---- tests/dynamic/digest/expected ---- *)

fn dcase {sn:nat | sn <= 200}{n:nat | n <= 1048576}{p:pos | p <= 100}
  (f: !$F.fd, one: bool, name: string sn, kind: int, p: int p, n: int n): void = let
  val a = gen_msg(n, kind, p, 0)
  val () = if one then emit_str(f, "sha1 ") else ()
  val () = emit_str(f, name)
  val () = emit_str(f, " ")
in
  if one then let
    val a = put1(f, a, n)
    val () = nl(f)
  in $A.free<byte>(a) end
  else let
    val a = put256(f, a, n)
    val () = nl(f)
  in $A.free<byte>(a) end
end

fn gen_digest (f: !$F.fd): void = let
  val () = dcase(f, false, "empty", 0, 26, 0)
  val () = dcase(f, false, "abc", 0, 26, 3)
  val () = dcase(f, false, "b2", 1, 1, 56)
  val () = dcase(f, false, "a55", 0, 26, 55)
  val () = dcase(f, false, "a56", 0, 26, 56)
  val () = dcase(f, false, "a63", 0, 26, 63)
  val () = dcase(f, false, "a64", 0, 26, 64)
  val () = dcase(f, false, "a65", 0, 26, 65)
  val () = dcase(f, false, "a119", 0, 26, 119)
  val () = dcase(f, false, "a120", 0, 26, 120)
  val () = dcase(f, false, "a128", 0, 26, 128)
  val () = dcase(f, false, "aj1000", 0, 10, 1000)
  val () = dcase(f, false, "abc/1", 0, 26, 3)
  val () = dcase(f, false, "b2/1", 1, 1, 56)
  val () = dcase(f, false, "a56/7", 0, 26, 56)
  val () = dcase(f, false, "a64/64", 0, 26, 64)
  val () = dcase(f, false, "a65/64", 0, 26, 65)
  val () = dcase(f, false, "a120/13", 0, 26, 120)
  val () = dcase(f, false, "aj1000/7", 0, 10, 1000)
  val () = dcase(f, false, "aj1000/64", 0, 10, 1000)
  val () = dcase(f, false, "aj1000/1", 0, 10, 1000)
  val () = dcase(f, false, "aj10000/4097", 0, 10, 10000)
  val () = dcase(f, false, "empty", 0, 26, 0)
  val () = dcase(f, false, "abc", 0, 26, 3)
  val () = dcase(f, false, "b2", 1, 1, 56)
  val () = dcase(f, false, "a55", 0, 26, 55)
  val () = dcase(f, false, "a56", 0, 26, 56)
  val () = dcase(f, false, "a63", 0, 26, 63)
  val () = dcase(f, false, "a64", 0, 26, 64)
  val () = dcase(f, false, "a65", 0, 26, 65)
  val () = dcase(f, false, "a119", 0, 26, 119)
  val () = dcase(f, false, "a120", 0, 26, 120)
  val () = dcase(f, false, "a128", 0, 26, 128)
  val () = dcase(f, false, "aj1000", 0, 10, 1000)
  val () = dcase(f, false, "aj10000", 0, 10, 10000)
  val () = dcase(f, true, "empty", 0, 26, 0)
  val () = dcase(f, true, "abc", 0, 26, 3)
  val () = dcase(f, true, "b2", 1, 1, 56)
  val () = dcase(f, true, "a55", 0, 26, 55)
  val () = dcase(f, true, "a56", 0, 26, 56)
  val () = dcase(f, true, "a63", 0, 26, 63)
  val () = dcase(f, true, "a64", 0, 26, 64)
  val () = dcase(f, true, "a65", 0, 26, 65)
  val () = dcase(f, true, "a119", 0, 26, 119)
  val () = dcase(f, true, "a120", 0, 26, 120)
  val () = dcase(f, true, "a128", 0, 26, 128)
  val () = dcase(f, true, "aj1000", 0, 10, 1000)
in dcase(f, true, "aj10000", 0, 10, 10000) end

(* ---- tests/dynamic/sizes/expected ---- *)

fn size_line {n:pos | n <= 1048576} (f: !$F.fd, n: int n): void = let
  val a = gen_msg(n, 0, 26, 0)
  val () = emit_str(f, "sha256 ")
  val () = emit_int(f, n)
  val () = emit_str(f, " ")
  val a = put256(f, a, n)
  val () = nl(f)
  val () = emit_str(f, "proved-sha256 ")
  val () = emit_int(f, n)
  val () = emit_str(f, " ")
  val a = put256(f, a, n)
  val () = nl(f)
  val () = emit_str(f, "sha1 ")
  val () = emit_int(f, n)
  val () = emit_str(f, " ")
  val a = put1(f, a, n)
  val () = nl(f)
in $A.free<byte>(a) end

fn prefix_line {sn:nat | sn <= 200}{l:agz}{c:pos}{k:nat | k <= c}
  (f: !$F.fd, label: string sn, a: $A.arr(byte, l, c), k: int k): $A.arr(byte, l, c) = let
  val () = emit_str(f, label)
  val () = emit_int(f, k)
  val () = emit_str(f, " of 5000 ")
  val a = put256(f, a, k)
  val () = nl(f)
in a end

fn gen_sizes (f: !$F.fd): void = let
  val () = size_line(f, 4095)
  val () = size_line(f, 4096)
  val () = size_line(f, 4097)
  val () = size_line(f, 8191)
  val () = size_line(f, 8192)
  val () = size_line(f, 8193)
  val () = size_line(f, 65535)
  val () = size_line(f, 65536)
  val () = size_line(f, 65537)
  val a = gen_msg(5000, 0, 26, 0)
  val a = prefix_line(f, "prefix ", a, 0)
  val a = prefix_line(f, "proved-prefix ", a, 0)
  val a = prefix_line(f, "prefix ", a, 4100)
  val a = prefix_line(f, "proved-prefix ", a, 4100)
  val a = prefix_line(f, "prefix ", a, 5000)
  val a = prefix_line(f, "proved-prefix ", a, 5000)
in $A.free<byte>(a) end

(* ---- tests/dynamic/proved/expected ---- *)

fun prefixes256 {l:agz}{c:pos | 201 <= c}{k:nat | k <= 201} .<201 - k>.
  (f: !$F.fd, a: $A.arr(byte, l, c), k: int k): $A.arr(byte, l, c) =
  if k >= 201 then a
  else let
    val () = emit_str(f, "sha256 ")
    val () = emit_int(f, k)
    val () = emit_str(f, " ")
    val a = put256(f, a, k)
    val () = nl(f)
  in prefixes256(f, a, k + 1) end

fun prefixes1 {l:agz}{c:pos | 201 <= c}{k:nat | k <= 201} .<201 - k>.
  (f: !$F.fd, a: $A.arr(byte, l, c), k: int k): $A.arr(byte, l, c) =
  if k >= 201 then a
  else let
    val () = emit_str(f, "sha1 ")
    val () = emit_int(f, k)
    val () = emit_str(f, " ")
    val a = put1(f, a, k)
    val () = nl(f)
  in prefixes1(f, a, k + 1) end

(* 40 lengths 201 + y mod 4800, y := (75 y + 74) mod 65537, of the 5001 pseudo-random bytes *)
fun randoms {l:agz}{c:pos | 5001 <= c}{j:nat | j <= 40}{y:nat | y < 65537} .<40 - j>.
  (f: !$F.fd, a: $A.arr(byte, l, c), j: int j, y: int y): $A.arr(byte, l, c) =
  if j >= 40 then a
  else let
    val y2 = nmod(75 * y + 74, 65537)
    val len = 201 + nmod(y2, 4800)
    val () = emit_str(f, "random ")
    val () = emit_int(f, len)
    val () = emit_str(f, " ")
    val a = put256(f, a, len)
    val () = nl(f)
  in randoms(f, a, j + 1, y2) end

fn whole {sn:nat | sn <= 200}{l:agz}{c:pos}{n:nat | n <= c}
  (f: !$F.fd, name: string sn, a: $A.arr(byte, l, c), n: int n): void = let
  val () = emit_str(f, name)
  val () = emit_str(f, " ")
  val () = emit_int(f, n)
  val () = emit_str(f, " fast ")
  val a = put256(f, a, n)
  val () = nl(f)
  val () = emit_str(f, name)
  val () = emit_str(f, " ")
  val () = emit_int(f, n)
  val () = emit_str(f, " proved ")
  val a = put256(f, a, n)
  val () = nl(f)
  val () = emit_str(f, name)
  val () = emit_str(f, " ")
  val () = emit_int(f, n)
  val () = emit_str(f, " ")
  val a = put1(f, a, n)
  val () = nl(f)
in $A.free<byte>(a) end

fn gen_proved (f: !$F.fd): void = let
  val d = gen_msg(201, 0, 26, 0)
  val d = prefixes256(f, d, 0)
  val () = emit_str(f, "sha256 prefixes 0 to 200, fast and proved differ 0 times\n")
  val r = gen_msg(5001, 2, 1, 12345)
  val r = randoms(f, r, 0, 777)
  val () = $A.free<byte>(r)
  val () = emit_str(f, "sha256 random lengths, fast and proved differ 0 times\n")
  val () = emit_str(f, "sha1 empty ")
  val d = put1(f, d, 0)
  val () = nl(f)
  val d = prefixes1(f, d, 1)
  val () = $A.free<byte>(d)
  val () = whole(f, "abc", str_msg("abc"), 3)
  val () = whole(f, "nist-448", str_msg("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"), 56)
  val () = whole(f, "nist-896", str_msg("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"), 112)
  val () = whole(f, "million-a", gen_msg(1000000, 0, 1, 0), 1000000)
  val () = whole(f, "mebibyte-pattern", gen_msg(1048576, 0, 26, 0), 1048576)
  val () = whole(f, "mebibyte-pseudo", gen_msg(1048576, 2, 1, 4242), 1048576)
in emit_str(f, "whole messages, fast and proved differ 0 times\n") end

(* ---- the files ---- *)

fn open_out {sn:pos | sn <= 200} (path: string sn): $F.fd = let
  var b = $B.create()
  val () = $B.bput(b, path)
  val @(a, n) = $B.into_arr(b)
  val @(fz, bw) = $A.freeze<byte>(a)
  val @(left, right) = $A.borrow_split<byte>(fz, bw, n)
  val r = $F.file_open(left, n, $F.WriteOnly(), $F.CreateOrTruncate(), 420)
  val whole = $A.borrow_join<byte>(fz, left, right)
  val () = $A.drop<byte>(fz, whole)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in
  case+ r of
  | ~$R.ok(f) => f
  | ~$R.err(e) => let
      val () = prerrln! ("cannot open ", path, ": ", $F.io_error_text(e))
      val () = die("no output file")
    in $F.fd_mk(~1) end
end

implement main0 () = let
  val () = assert_published ()
  val f = open_out("tests/dynamic/digest/expected")
  val () = gen_digest(f)
  val () = close_fd(f)
  val f = open_out("tests/dynamic/sizes/expected")
  val () = gen_sizes(f)
  val () = close_fd(f)
  val f = open_out("tests/dynamic/proved/expected")
  val () = gen_proved(f)
in close_fd(f) end
