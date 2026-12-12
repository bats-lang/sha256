#include "share/atspre_staload.hats"
#use array as A
#use builder as B
#use file as F

staload "shasum.sats"

(* Writes the `expected` files of the dynamic tests bitlen, initial_value and
   initial_value_w32 (sha256#94; it replaces their make-expected.py). Run from
   the root of a checkout of sha256. Its helpers are shasum.bats, shared with
   make_expected.bats and make_test.bats.

   Integer arithmetic only, in limbs of 16 bits so that no value passes 2^22,
   and each limb is under 65536 in its type:
   - bitlen: 8 * n for n = 2^32 n2 + 2^16 nh + 64 q + b, as its eight bytes,
     big endian: the limbs of n are 64 q + b, nh and n2 (n2 < 8192), each times
     8 with the carry into the next limb.
   - initial_value: SHA-256's H(0) from the definition (FIPS 180-4 5.3.3):
     floor(sqrt(p) * 2^32) = isqrt(p * 2^64) mod 2^32 for the first eight
     primes, by the restoring square root over limbs of 16 bits.
     SHA-1's H(0) (5.3.1) are the standard's five constants. *)

(* The builder's bytes, written to f. *)
fn emit {n:nat | n <= 524288} (f: !$F.fd, b: $B.builder(n)): void = let
  val @(a, n) = $B.into_arr(b)
  val a = write_prefix(f, a, n)
in $A.free<byte>(a) end

(* ---- hex of a limb ---- *)

fn hexd {d:nat | d < 16} (d: int d): [v:nat | v < 256] int v =
  if d < 10 then 48 + d else 87 + d

fn put_hex4 {n:nat | n + 4 <= 524288}{x:nat | x < 65536}
  (b: !$B.builder(n) >> $B.builder(n + 4), x: int x): void = let
  val () = $B.put_byte(b, hexd(ndiv(x, 4096)))
  val () = $B.put_byte(b, hexd(nmod(ndiv(x, 256), 16)))
  val () = $B.put_byte(b, hexd(nmod(ndiv(x, 16), 16)))
in $B.put_byte(b, hexd(nmod(x, 16))) end

(* ---- bitlen ---- *)

(* the eight bytes of 8 * n, limb by limb, each limb times 8 plus the carry in *)
fn line_bitlen {n2:nat | n2 < 8192}{nh:nat | nh < 65536}{q:nat | q < 1024}{b:nat | b < 64}
  (f: !$F.fd, n2: int n2, nh: int nh, q: int q, b: int b): void = let
  val t0 = (64 * q + b) * 8
  val limb0 = nmod(t0, 65536)
  val t1 = nh * 8 + ndiv(t0, 65536)
  val limb1 = nmod(t1, 65536)
  val limb2 = n2 * 8 + ndiv(t1, 65536)
  var out = $B.create()
  val () = $B.put_int(out, n2)
  val () = $B.bput(out, " ")
  val () = $B.put_int(out, nh)
  val () = $B.bput(out, " ")
  val () = $B.put_int(out, q)
  val () = $B.bput(out, " ")
  val () = $B.put_int(out, b)
  val () = $B.bput(out, " 0000")
  val () = put_hex4(out, limb2)
  val () = put_hex4(out, limb1)
  val () = put_hex4(out, limb0)
  val () = $B.put_newline(out)
in emit(f, out) end

fn gen_bitlen (f: !$F.fd): void = let
  val () = line_bitlen(f, 0, 0, 0, 0)
  val () = line_bitlen(f, 0, 0, 0, 1)
  val () = line_bitlen(f, 0, 0, 0, 55)
  val () = line_bitlen(f, 0, 0, 0, 63)
  val () = line_bitlen(f, 0, 0, 1, 0)
  val () = line_bitlen(f, 0, 0, 1, 7)
  val () = line_bitlen(f, 0, 0, 127, 63)
  val () = line_bitlen(f, 0, 0, 128, 0)
  val () = line_bitlen(f, 0, 0, 1022, 63)
  val () = line_bitlen(f, 0, 0, 1023, 0)
  val () = line_bitlen(f, 0, 0, 1023, 63)
  val () = line_bitlen(f, 0, 1, 0, 0)
  val () = line_bitlen(f, 0, 1, 1023, 63)
  val () = line_bitlen(f, 0, 8191, 1023, 63)
  val () = line_bitlen(f, 0, 8192, 0, 0)
  val () = line_bitlen(f, 0, 65535, 0, 0)
  val () = line_bitlen(f, 0, 65535, 1023, 63)
  val () = line_bitlen(f, 1, 0, 0, 0)
  val () = line_bitlen(f, 1, 65535, 1023, 63)
  val () = line_bitlen(f, 4095, 0, 0, 0)
  val () = line_bitlen(f, 8191, 0, 0, 0)
  val () = line_bitlen(f, 8191, 65535, 1023, 63)
in line_bitlen(f, 8190, 40000, 777, 33) end

(* ---- the initial values ---- *)

(* M - T for M = 65536 * mh + ml and T = 65536 * th + tl, when M >= T *)
fn take {mh:nat}{th:nat}{ml:nat | ml < 65536}{tl:nat | tl <= 65536; mh > th || (mh >= th && ml >= tl)}
  (mh: int mh, th: int th, ml: int ml, tl: int tl):
  [h:nat][l:nat | l < 65536] @(int h, int l) =
  if ml >= tl then @(mh - th, ml - tl) else @(mh - th - 1, ml - tl + 65536)

(* One step of the restoring square root on the next pair of bits of the number
   (pair, 0 to 3). The value 65536 * h + l is kept as the pair (h, l). With the
   root so far R and the remainder M (the bits read so far = R^2 + M), the step
   is M := 4 M + pair; T := 4 R + 1; if M >= T then (M := M - T; R := 2 R + 1)
   else R := 2 R. The state is (rh, rl, mh, ml). *)
fn root_step {rh:nat}{rl:nat | rl < 65536}{mh:nat}{ml:nat | ml < 65536}{pair:nat | pair < 4}
  (rh: int rh, rl: int rl, mh: int mh, ml: int ml, pair: int pair):
  [a:nat][b:nat | b < 65536][c:nat][d:nat | d < 65536] @(int a, int b, int c, int d) = let
  val m4 = ml * 4 + pair
  val ml4 = nmod(m4, 65536)
  val mh4 = mh * 4 + ndiv(m4, 65536)
  val r4 = rl * 4
  val th = rh * 4 + ndiv(r4, 65536)
  val tl = nmod(r4, 65536) + 1
  val r2 = rl * 2
  val r2l = nmod(r2, 65536)
  val r2h = rh * 2 + ndiv(r2, 65536)
in
  if mh4 > th then let
    val @(nmh, nml) = take(mh4, th, ml4, tl)
    val s = r2l + 1
  in @(r2h + ndiv(s, 65536), nmod(s, 65536), nmh, nml) end
  else if mh4 = th then
    (if ml4 >= tl then let
      val @(nmh, nml) = take(mh4, th, ml4, tl)
      val s = r2l + 1
    in @(r2h + ndiv(s, 65536), nmod(s, 65536), nmh, nml) end
    else @(r2h, r2l, mh4, ml4))
  else @(r2h, r2l, mh4, ml4)
end

(* k steps on pairs of zero bits *)
fun root_steps {k:nat}{rh:nat}{rl:nat | rl < 65536}{mh:nat}{ml:nat | ml < 65536} .<k>.
  (rh: int rh, rl: int rl, mh: int mh, ml: int ml, k: int k):
  [a:nat][b:nat | b < 65536][c:nat][d:nat | d < 65536] @(int a, int b, int c, int d) =
  if k = 0 then @(rh, rl, mh, ml)
  else let
    val @(rh2, rl2, mh2, ml2) = root_step(rh, rl, mh, ml, 0)
  in root_steps(rh2, rl2, mh2, ml2, k - 1) end

(* floor(sqrt(p) * 2^32) mod 2^32, as the pair of its two 16-bit limbs: the
   three pairs of bits of p (under 64), then the 32 pairs of zeros of 2^64 *)
fn sqrt_word {p:nat | p < 64} (p: int p): [h:nat | h < 65536][l:nat | l < 65536] @(int h, int l) = let
  val @(a1, b1, c1, d1) = root_step(0, 0, 0, 0, ndiv(p, 16))
  val @(a2, b2, c2, d2) = root_step(a1, b1, c1, d1, nmod(ndiv(p, 4), 4))
  val @(a3, b3, c3, d3) = root_step(a2, b2, c2, d2, nmod(p, 4))
  val @(rh, rl, _, _) = root_steps(a3, b3, c3, d3, 32)
in @(nmod(rh, 65536), rl) end

fn put_word {n:nat | n + 9 <= 524288}{h:nat | h < 65536}{l:nat | l < 65536}
  (b: !$B.builder(n) >> [m:nat | m <= n + 9] $B.builder(m), w: @(int h, int l)): void = let
  val () = put_hex4(b, w.0)
  val () = put_hex4(b, w.1)
in $B.bput(b, " ") end

fn gen_initial (f: !$F.fd): void = let
  var out = $B.create()
  val () = $B.bput(out, "sha256 ")
  val () = put_word(out, sqrt_word(2))
  val () = put_word(out, sqrt_word(3))
  val () = put_word(out, sqrt_word(5))
  val () = put_word(out, sqrt_word(7))
  val () = put_word(out, sqrt_word(11))
  val () = put_word(out, sqrt_word(13))
  val () = put_word(out, sqrt_word(17))
  val () = put_word(out, sqrt_word(19))
  val () = $B.put_newline(out)
  val () = $B.bput(out, "sha1 67452301 efcdab89 98badcfe 10325476 c3d2e1f0 ")
  val () = $B.put_newline(out)
in emit(f, out) end

(* ---- the files ---- *)

(* Which file is written. *)
datatype output_file =
  | bitlen_file
  | initial_file

fn write_out {sn:pos | sn <= 200} (path: string sn, which: output_file): void =
  case+ open_out(path) of
  | ~opened_out_file(f) => let
      val () = (case+ which of
        | bitlen_file() => gen_bitlen(f)
        | initial_file() => gen_initial(f))
    in close_fd(f) end
  | ~opened_out_failed(why) => let
      val () = prerrln! ("cannot open ", path, ": ", why)
    in die("no output file") end

implement main0 () = let
  val () = write_out("tests/dynamic/bitlen/expected", bitlen_file())
  val () = write_out("tests/dynamic/initial_value/expected", initial_file())
in write_out("tests/dynamic/initial_value_w32/expected", initial_file()) end
