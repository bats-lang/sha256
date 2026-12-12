#include "share/atspre_staload.hats"
#use array as A
#use builder as B
#use file as F
#use result as R

staload "shasum.sats"

(* Writes the `expected` files of the dynamic tests digest, sizes and proved
   (sha256#92; it replaces their make-expected.py). Run from the root of a
   checkout of sha256: it first asserts the published digests (FIPS 180-2
   appendix B, FIPS 180-1 appendices A and B, the one-million-a message), then
   writes tests/dynamic/{digest,sizes,proved}/expected.

   Every digest is the answer of `shasum -a 256` or `shasum -a 1` (the platform's
   own tool, on macOS and Linux alike) fed the message on its standard input,
   never of the package under test, so the oracle is not circular. *)

(* Writes the hex of the first k bytes of a to f, the count written being the
   count shasum gave; a is given back. *)
fn put_digest {sn:pos | sn <= 8}{hl:pos | hl <= 64}{l:agz}{c:pos}{k:nat | k <= c}
  (f: !$F.fd, alg: string sn, hl: int hl, a: $A.arr(byte, l, c), k: int k)
  : $A.arr(byte, l, c) =
  case+ digest_core(alg, hl, a, k) of
  | ~digest_got(a, hex, g) => let
      val hex = write_prefix(f, hex, g)
      val () = $A.free<byte>(hex)
    in a end
  | ~digest_short(a, g) => let
      val () = say_short(g)
    in a end
  | ~digest_failed(a, why) => let
      val () = die(why)
    in a end

fn put256 {l:agz}{c:pos}{k:nat | k <= c} (f: !$F.fd, a: $A.arr(byte, l, c), k: int k)
  : $A.arr(byte, l, c) = put_digest(f, "256", 64, a, k)

fn put1 {l:agz}{c:pos}{k:nat | k <= c} (f: !$F.fd, a: $A.arr(byte, l, c), k: int k)
  : $A.arr(byte, l, c) = put_digest(f, "1", 40, a, k)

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

(* Asserts the digest of the first k bytes of a is want; a is given back. *)
fn want_digest {an:pos | an <= 8}{hl:pos | hl <= 64}{l:agz}{c:pos}{k:nat | k <= c}{sn:pos | sn <= 64}
  (alg: string an, hl: int hl, name: string, a: $A.arr(byte, l, c), k: int k, want: string sn)
  : $A.arr(byte, l, c) =
  case+ digest_core(alg, hl, a, k) of
  | ~digest_got(a, hex, g) => let
      val () = check(name, hex, g, want)
    in a end
  | ~digest_short(a, g) => let
      val () = say_short(g)
    in a end
  | ~digest_failed(a, why) => let
      val () = die(why)
    in a end

fn want256 {l:agz}{c:pos}{k:nat | k <= c}{sn:pos | sn <= 64}
  (name: string, a: $A.arr(byte, l, c), k: int k, want: string sn): $A.arr(byte, l, c) =
  want_digest("256", 64, name, a, k, want)

fn want1 {l:agz}{c:pos}{k:nat | k <= c}{sn:pos | sn <= 64}
  (name: string, a: $A.arr(byte, l, c), k: int k, want: string sn): $A.arr(byte, l, c) =
  want_digest("1", 40, name, a, k, want)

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

(* Which expected file is written. *)
datatype output_file =
  | digest_file
  | sizes_file
  | proved_file

(* Opens path and writes the file `which` names into it. *)
fn write_out {sn:pos | sn <= 200} (path: string sn, which: output_file): void =
  case+ open_out(path) of
  | ~opened_out_file(f) => let
      val () = (case+ which of
        | digest_file() => gen_digest(f)
        | sizes_file() => gen_sizes(f)
        | proved_file() => gen_proved(f))
    in close_fd(f) end
  | ~opened_out_failed(why) => let
      val () = prerrln! ("cannot open ", path, ": ", why)
    in die("no output file") end

implement main0 () = let
  val () = assert_published ()
  val () = write_out("tests/dynamic/digest/expected", digest_file())
  val () = write_out("tests/dynamic/sizes/expected", sizes_file())
in write_out("tests/dynamic/proved/expected", proved_file()) end
