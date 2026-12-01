#include "share/atspre_staload.hats"
#use array as A
#use builder as B
#use file as F
#use result as R

(* Writes the `expected` files of the dynamic tests bitlen, initial_value and
   initial_value_w32 (sha256#94; it replaces their make-expected.py). Run from
   the root of a checkout of sha256.

   Integer arithmetic only, in limbs of 16 bits so that no value passes 2^22:
   - bitlen: 8 * n for n = 2^32 n2 + 2^16 nh + 64 q + b, as its eight bytes,
     big endian: the limbs of n are 64 q + b, nh and n2 (n2 < 8192), each times
     8 with the carry into the next limb.
   - initial_value: SHA-256's H(0) from the definition (FIPS 180-4 5.3.3):
     floor(sqrt(p) * 2^32) = isqrt(p * 2^64) mod 2^32 for the first eight
     primes, by the restoring square root over a (high, low) pair of limbs.
     SHA-1's H(0) (5.3.1) are the standard's five constants. *)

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

fn emit {n:nat | n <= 524288} (f: !$F.fd, b: $B.builder(n)): void = let
  val @(a, n) = $B.into_arr(b)
  val a = write_prefix(f, a, n)
in $A.free<byte>(a) end

(* ---- hex of a limb ---- *)

fn hexd (d: int): [v:nat | v < 256] int v = let
  val e = g1ofg0(d)
in
  if e >= 0 then (if e < 10 then 48 + e else if e < 16 then 87 + e else 63) else 63
end

fn put_hex4 {n:nat | n + 4 <= 524288}
  (b: !$B.builder(n) >> $B.builder(n + 4), x: int): void = let
  val () = $B.put_byte(b, hexd(x / 4096))
  val () = $B.put_byte(b, hexd((x / 256) % 16))
  val () = $B.put_byte(b, hexd((x / 16) % 16))
in $B.put_byte(b, hexd(x % 16)) end

(* ---- bitlen ---- *)

(* the eight bytes of 8 * n, limb by limb, each limb times 8 plus the carry in *)
fn line_bitlen (f: !$F.fd, n2: int, nh: int, q: int, b: int): void = let
  val t0 = (64 * q + b) * 8
  val limb0 = t0 % 65536
  val t1 = nh * 8 + t0 / 65536
  val limb1 = t1 % 65536
  val limb2 = n2 * 8 + t1 / 65536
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

(* The integer square root r of a small p (r * r <= p < (r + 1) * (r + 1)) *)
fun small_root {k:nat} .<k>. (p: int, r: int, k: int k): int =
  if k = 0 then r
  else if (r + 1) * (r + 1) <= p then small_root(p, r + 1, k - 1)
  else r

(* One step of the restoring square root on the pair of zero bits that follow
   the bits of p: the value 65536 * h + l is kept as the pair (h, l). With the
   root so far R and the remainder M (p * 4^j = R^2 + M), the step is
   M := 4 M; T := 4 R + 1; if M >= T then (M := M - T; R := 2 R + 1) else R := 2 R.
   After 32 steps R = isqrt(p * 2^64). *)
fun root_steps {k:nat} .<k>.
  (rh: int, rl: int, mh: int, ml: int, k: int k): @(int, int) =
  if k = 0 then @(rh, rl)
  else let
    val m4 = ml * 4
    val ml4 = m4 % 65536
    val mh4 = mh * 4 + m4 / 65536
    val r4 = rl * 4
    val th = rh * 4 + r4 / 65536
    val tl = (r4 % 65536) + 1
    val r2 = rl * 2
    val r2l = r2 % 65536
    val r2h = rh * 2 + r2 / 65536
  in
    if mh4 > th || (mh4 = th && ml4 >= tl) then let
      val d = ml4 - tl
      val borrow = (if d < 0 then 1 else 0): int
      val nml = (if d < 0 then d + 65536 else d): int
      val nmh = mh4 - th - borrow
      val s = r2l + 1
    in root_steps(r2h + s / 65536, s % 65536, nmh, nml, k - 1) end
    else root_steps(r2h, r2l, mh4, ml4, k - 1)
  end

(* floor(sqrt(p) * 2^32) mod 2^32, as the pair of its two 16-bit limbs *)
fn sqrt_word (p: int): @(int, int) = let
  val r = small_root(p, 0, 8)
  val @(rh, rl) = root_steps(0, r, 0, p - r * r, 32)
in @(rh % 65536, rl) end

fn put_word {n:nat | n + 9 <= 524288}
  (b: !$B.builder(n) >> [m:nat | m <= n + 9] $B.builder(m), w: @(int, int)): void = let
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
  val f = open_out("tests/dynamic/bitlen/expected")
  val () = gen_bitlen(f)
  val () = close_fd(f)
  val f = open_out("tests/dynamic/initial_value/expected")
  val () = gen_initial(f)
  val () = close_fd(f)
  val f = open_out("tests/dynamic/initial_value_w32/expected")
  val () = gen_initial(f)
in close_fd(f) end
