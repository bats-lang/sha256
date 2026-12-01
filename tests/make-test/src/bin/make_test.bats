#include "share/atspre_staload.hats"
#use arith as AR
#use array as A
#use builder as B
#use file as F
#use list as L
#use process as P
#use result as R

(* Writes the `expected` files of the dynamic tests rounds and rounds_w32 and
   the reference constants they were made with (sha256#93; it replaces their
   make-test.py). Run from the root of a checkout of sha256.

   The expected output is made by an independent SHA-256 and SHA-1 written here
   in C unsigned arithmetic from the standard's formulas (FIPS 180-4), whose
   digests of the vectors are compared with the answer of the platform's own
   `shasum` (spawned, never the package under test) and whose first rounds of
   "abc" are compared with the published traces (FIPS 180-2 appendix B.1 and
   A.1). The round constants are computed from their definitions, not copied:
   the integer cube roots of p * 2^96 and square roots of n * 2^60 and p * 2^64
   are found bit by bit on numbers of limbs of 12 bits (the roots are of about
   2^103 and 2^69, more than a word holds).

   Written: tests/dynamic/rounds/expected, tests/dynamic/rounds_w32/expected
   (the same text) and tests/dynamic/reference-constants. *)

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

fun add_into {lh,lv:agz}{n:nat}{i:nat | i <= n} .<n - i>.
  (h: !$A.arr(uint, lh, n), v: !$A.arr(uint, lv, n), n: int n, i: int i): void =
  if i >= n then ()
  else let
    val () = $A.set<uint>(h, i, $A.get<uint>(h, i) + $A.get<uint>(v, i))
  in add_into(h, v, n, i + 1) end

fun load_into {lv,lh:agz}{n:nat}{i:nat | i <= n} .<n - i>.
  (v: !$A.arr(uint, lv, n), h: !$A.arr(uint, lh, n), n: int n, i: int i): void =
  if i >= n then ()
  else let
    val () = $A.set<uint>(v, i, $A.get<uint>(h, i))
  in load_into(v, h, n, i + 1) end

(* ---- numbers of 12 limbs of 12 bits, little endian, in arrays ---- *)

fun zero_from {l:agz}{i:nat | i <= 12} .<12 - i>. (a: !$A.arr(uint, l, 12), i: int i): void =
  if i >= 12 then ()
  else let
    val () = $A.set<uint>(a, i, 0u)
  in zero_from(a, i + 1) end

fun mul_row {la,lb,lr:agz}{i:nat | i < 12}{j:nat | j <= 12 - i} .<12 - i - j>.
  (a: !$A.arr(uint, la, 12), b: !$A.arr(uint, lb, 12), r: !$A.arr(uint, lr, 12), i: int i, j: int j): void =
  if j >= 12 - i then ()
  else let
    val () = $A.set<uint>(r, i + j, $A.get<uint>(r, i + j) + $A.get<uint>(a, i) * $A.get<uint>(b, j))
  in mul_row(a, b, r, i, j + 1) end

fun mul_rows {la,lb,lr:agz}{i:nat | i <= 12} .<12 - i>.
  (a: !$A.arr(uint, la, 12), b: !$A.arr(uint, lb, 12), r: !$A.arr(uint, lr, 12), i: int i): void =
  if i >= 12 then ()
  else let
    val () = mul_row(a, b, r, i, 0)
  in mul_rows(a, b, r, i + 1) end

(* each limb is below 2^12 after its carry moves up *)
fun carry_up {lr:agz}{k:nat | k <= 11} .<11 - k>. (r: !$A.arr(uint, lr, 12), k: int k): void =
  if k >= 11 then ()
  else let
    val x = $A.get<uint>(r, k)
    val () = $A.set<uint>(r, k, x land 0xfffu)
    val () = $A.set<uint>(r, k + 1, $A.get<uint>(r, k + 1) + (x >> 12))
  in carry_up(r, k + 1) end

(* r := a * b (the numbers of this program are under 2^144) *)
fn mul_big {la,lb,lr:agz}
  (a: !$A.arr(uint, la, 12), b: !$A.arr(uint, lb, 12), r: !$A.arr(uint, lr, 12)): void = let
  val () = zero_from(r, 0)
  val () = mul_rows(a, b, r, 0)
in carry_up(r, 0) end

fun cmp_from {la,lb:agz}{k:nat | k <= 12} .<k>.
  (a: !$A.arr(uint, la, 12), b: !$A.arr(uint, lb, 12), k: int k): int =
  if k <= 0 then 0
  else let
    val x = $A.get<uint>(a, k - 1)
    val y = $A.get<uint>(b, k - 1)
  in
    if x < y then ~1 else if x > y then 1 else cmp_from(a, b, k - 1)
  end

(* does x^d <= n (d is 2 or 3), with three scratch numbers (s3 is a copy of x, as a call borrows each array once) *)
fn fits {lx,ln,l1,l2,l3:agz}
  (x: !$A.arr(uint, lx, 12), n: !$A.arr(uint, ln, 12), s1: !$A.arr(uint, l1, 12),
   s2: !$A.arr(uint, l2, 12), s3: !$A.arr(uint, l3, 12), d: int): bool = let
  val () = load_into(s3, x, 12, 0)
  val () = mul_big(x, s3, s1)
in
  if d = 3 then let
    val () = mul_big(s1, x, s2)
  in cmp_from(s2, n, 12) <= 0 end
  else cmp_from(s1, n, 12) <= 0
end

(* the bits of limb l from the top: set one, keep it when x^d is still <= n *)
fun search_bits {lx,ln,l1,l2,l3:agz}{l:nat | l < 12}{b:nat | b <= 12} .<b>.
  (x: !$A.arr(uint, lx, 12), n: !$A.arr(uint, ln, 12), s1: !$A.arr(uint, l1, 12),
   s2: !$A.arr(uint, l2, 12), s3: !$A.arr(uint, l3, 12), d: int, l: int l, b: int b): void =
  if b <= 0 then ()
  else let
    val old = $A.get<uint>(x, l)
    val () = $A.set<uint>(x, l, old lor (1u << (b - 1)))
    val () = if fits(x, n, s1, s2, s3, d) then () else $A.set<uint>(x, l, old)
  in search_bits(x, n, s1, s2, s3, d, l, b - 1) end

(* the roots are below 2^36: three limbs, the top one first *)
fun search_limbs {lx,ln,l1,l2,l3:agz}{l:nat | l <= 3} .<l>.
  (x: !$A.arr(uint, lx, 12), n: !$A.arr(uint, ln, 12), s1: !$A.arr(uint, l1, 12),
   s2: !$A.arr(uint, l2, 12), s3: !$A.arr(uint, l3, 12), d: int, l: int l): void =
  if l <= 0 then ()
  else let
    val () = search_bits(x, n, s1, s2, s3, d, l - 1, 12)
  in search_limbs(x, n, s1, s2, s3, d, l - 1) end

(* the low 32 bits of the integer d-th root of c * 2^(12 li + sh) *)
fn root_word {li:nat | li < 12}{sh:nat} (c: int, li: int li, sh: int sh, d: int): uint = let
  val x = $A.alloc<uint>(12)
  val n = $A.alloc<uint>(12)
  val s1 = $A.alloc<uint>(12)
  val s2 = $A.alloc<uint>(12)
  val s3 = $A.alloc<uint>(12)
  val () = $A.set<uint>(n, li, g0int2uint_int_uint(c) << sh)
  val () = search_limbs(x, n, s1, s2, s3, d, 3)
  val w = $A.get<uint>(x, 0) lor ($A.get<uint>(x, 1) << 12) lor (($A.get<uint>(x, 2) land 0xffu) << 24)
  val () = $A.free<uint>(x)
  val () = $A.free<uint>(n)
  val () = $A.free<uint>(s1)
val () = $A.free<uint>(s2)
in ($A.free<uint>(s3); w) end

(* trial division of n by d up to the root of n; fuel is n - d *)
fun is_prime_from {f:nat} .<f>. (fuel: int f, n: int, d: int): bool =
  if fuel <= 0 then true
  else if d * d > n then true
  else if n - (n / d) * d = 0 then false
  else is_prime_from(fuel - 1, n, d + 1)

(* the next prime after n, searching at most 400 numbers (the 64th prime is 311) *)
fun next_prime_from {f:nat} .<f>. (fuel: int f, n: int): int =
  if fuel <= 0 then n
  else if is_prime_from(400, n + 1, 2) then n + 1 else next_prime_from(fuel - 1, n + 1)

fn next_prime (n: int): int = next_prime_from(400, n)

(* the first 32 bits of the fractional part of the cube roots of the first 64
   primes (FIPS 180-4, section 4.2.2) *)
fun fill_k256 {l:agz}{i:nat | i <= 64} .<64 - i>.
  (kt: !$A.arr(uint, l, 64), i: int i, p: int): void =
  if i >= 64 then ()
  else let
    val () = $A.set<uint>(kt, i, root_word(p, 8, 0, 3))
  in fill_k256(kt, i + 1, next_prime(p)) end

(* the same of the square roots of the first 8 primes (section 5.3.3) *)
fun fill_h256 {l:agz}{i:nat | i <= 8} .<8 - i>.
  (h: !$A.arr(uint, l, 8), i: int i, p: int): void =
  if i >= 8 then ()
  else let
    val () = $A.set<uint>(h, i, root_word(p, 5, 4, 2))
  in fill_h256(h, i + 1, next_prime(p)) end

(* SHA-1's constants (section 4.2.1): the first 30 bits of the square roots of 2, 3, 5, 10 *)
fn fill_k1 {l:agz} (k: !$A.arr(uint, l, 4)): void = let
  val () = $A.set<uint>(k, 0, root_word(2, 5, 0, 2))
  val () = $A.set<uint>(k, 1, root_word(3, 5, 0, 2))
  val () = $A.set<uint>(k, 2, root_word(5, 5, 0, 2))
in $A.set<uint>(k, 3, root_word(10, 5, 0, 2)) end

(* ---- words out ---- *)

fn hex_code (d: int): int = if d < 10 then 48 + d else 87 + d

fn nibble {i:nat | i <= 7} (w: uint, i: int i): int = g0uint2int_uint_int((w >> (28 - 4 * i)) land 0xfu)

fun put_hex8 {l:agz}{i:nat | i <= 8} .<8 - i>.
  (buf: !$A.arr(byte, l, 8), w: uint, i: int i): void =
  if i >= 8 then ()
  else let
    val () = $A.set<byte>(buf, i, $A.int2byte($AR.low_byte(hex_code(nibble(w, i)))))
  in put_hex8(buf, w, i + 1) end

fn emit_word (f: !$F.fd, w: uint): void = let
  val buf = $A.alloc<byte>(8)
  val () = put_hex8(buf, w, 0)
  val buf = write_prefix(f, buf, 8)
in $A.free<byte>(buf) end

fun emit_words {l:agz}{nw:nat | nw <= 8}{i:nat | i <= nw} .<nw - i>.
  (f: !$F.fd, v: !$A.arr(uint, l, 8), nw: int nw, i: int i): void =
  if i >= nw then ()
  else let
    val () = if i > 0 then emit_str(f, " ") else ()
    val () = emit_word(f, $A.get<uint>(v, i))
  in emit_words(f, v, nw, i + 1) end

fun emit_words64 {l:agz}{i:nat | i <= 64} .<64 - i>.
  (f: !$F.fd, v: !$A.arr(uint, l, 64), i: int i): void =
  if i >= 64 then ()
  else let
    val () = if i > 0 then emit_str(f, " ") else ()
    val () = emit_word(f, $A.get<uint>(v, i))
  in emit_words64(f, v, i + 1) end

(* ---- the independent references, in C unsigned arithmetic ---- *)

fn rotr {k:int | 0 < k; k < 32} (x: uint, k: int k): uint = (x >> k) lor (x << (32 - k))
fn rotl {k:int | 0 < k; k < 32} (x: uint, k: int k): uint = (x << k) lor (x >> (32 - k))

fn load_be {l:agz}{i:nat | i + 4 <= 128} (buf: !$A.arr(byte, l, 128), i: int i): uint = let
  val b0 = g0int2uint_int_uint(byte2int0($A.get<byte>(buf, i)))
  val b1 = g0int2uint_int_uint(byte2int0($A.get<byte>(buf, i + 1)))
  val b2 = g0int2uint_int_uint(byte2int0($A.get<byte>(buf, i + 2)))
  val b3 = g0int2uint_int_uint(byte2int0($A.get<byte>(buf, i + 3)))
in (b0 << 24) lor (b1 << 16) lor (b2 << 8) lor b3 end

fun load16 {lw,lb:agz}{off:nat | off + 64 <= 128}{t:nat | t <= 16} .<16 - t>.
  (w: !$A.arr(uint, lw, 80), buf: !$A.arr(byte, lb, 128), off: int off, t: int t): void =
  if t >= 16 then ()
  else let
    val () = $A.set<uint>(w, t, load_be(buf, off + 4 * t))
  in load16(w, buf, off, t + 1) end

fun sched256 {lw:agz}{t:nat | 16 <= t; t <= 64} .<64 - t>.
  (w: !$A.arr(uint, lw, 80), t: int t): void =
  if t >= 64 then ()
  else let
    val x2 = $A.get<uint>(w, t - 2)
    val x15 = $A.get<uint>(w, t - 15)
    val s1 = rotr(x2, 17) lxor rotr(x2, 19) lxor (x2 >> 10)
    val s0 = rotr(x15, 7) lxor rotr(x15, 18) lxor (x15 >> 3)
    val () = $A.set<uint>(w, t, s1 + $A.get<uint>(w, t - 7) + s0 + $A.get<uint>(w, t - 16))
  in sched256(w, t + 1) end

fun sched1 {lw:agz}{t:nat | 16 <= t; t <= 80} .<80 - t>.
  (w: !$A.arr(uint, lw, 80), t: int t): void =
  if t >= 80 then ()
  else let
    val x = $A.get<uint>(w, t - 3) lxor $A.get<uint>(w, t - 8) lxor $A.get<uint>(w, t - 14) lxor $A.get<uint>(w, t - 16)
    val () = $A.set<uint>(w, t, rotl(x, 1))
  in sched1(w, t + 1) end

(* ---- published traces ---- *)

fn want_word (got: uint, want: uint): void =
  if got = want then () else die("a first round differs from the published trace")

fn published256 {l:agz} (v: !$A.arr(uint, l, 8)): void = let
  val () = want_word($A.get<uint>(v, 0), 0x5d6aebcdu)
  val () = want_word($A.get<uint>(v, 1), 0x6a09e667u)
  val () = want_word($A.get<uint>(v, 2), 0xbb67ae85u)
  val () = want_word($A.get<uint>(v, 3), 0x3c6ef372u)
  val () = want_word($A.get<uint>(v, 4), 0xfa2a4622u)
  val () = want_word($A.get<uint>(v, 5), 0x510e527fu)
  val () = want_word($A.get<uint>(v, 6), 0x9b05688cu)
in want_word($A.get<uint>(v, 7), 0x1f83d9abu) end

fn published1_first {l:agz} (v: !$A.arr(uint, l, 8)): void = let
  val () = want_word($A.get<uint>(v, 0), 0x0116fc33u)
  val () = want_word($A.get<uint>(v, 1), 0x67452301u)
  val () = want_word($A.get<uint>(v, 2), 0x7bf36ae2u)
  val () = want_word($A.get<uint>(v, 3), 0x98badcfeu)
in want_word($A.get<uint>(v, 4), 0x10325476u) end

fn published1_last {l:agz} (v: !$A.arr(uint, l, 8)): void = let
  val () = want_word($A.get<uint>(v, 0), 0x42541b35u)
  val () = want_word($A.get<uint>(v, 1), 0x5738d5e1u)
  val () = want_word($A.get<uint>(v, 2), 0x21834873u)
  val () = want_word($A.get<uint>(v, 3), 0x681e6df6u)
in want_word($A.get<uint>(v, 4), 0xd8fdf6adu) end

(* ---- the rounds, with the trace line after each ---- *)

fn emit_trace {sn:nat | sn <= 200}{sk:nat | sk <= 200}{l:agz}{nw:nat | nw <= 8}
  (f: !$F.fd, name: string sn, bi: int, kind: string sk, t: int, v: !$A.arr(uint, l, 8), nw: int nw): void = let
  val () = emit_str(f, name)
  val () = emit_str(f, " block ")
  val () = emit_int(f, bi)
  val () = emit_str(f, " ")
  val () = emit_str(f, kind)
  val () = emit_str(f, " t=")
  val () = if t < 10 then emit_str(f, "0") else ()
  val () = emit_int(f, t)
  val () = emit_str(f, " ")
  val () = emit_words(f, v, nw, 0)
in nl(f) end

fun rounds256 {sn:nat | sn <= 200}{lw,lv,lk:agz}{t:nat | t <= 64} .<64 - t>.
  (f: !$F.fd, tr: bool, first: bool, name: string sn, bi: int,
   w: !$A.arr(uint, lw, 80), v: !$A.arr(uint, lv, 8), kt: !$A.arr(uint, lk, 64), t: int t): void =
  if t >= 64 then ()
  else let
    val a = $A.get<uint>(v, 0) val b = $A.get<uint>(v, 1) val c = $A.get<uint>(v, 2) val d = $A.get<uint>(v, 3)
    val e = $A.get<uint>(v, 4) val g5 = $A.get<uint>(v, 5) val g6 = $A.get<uint>(v, 6) val h = $A.get<uint>(v, 7)
    val t1 = h + (rotr(e, 6) lxor rotr(e, 11) lxor rotr(e, 25)) + ((e land g5) lxor ((lnot e) land g6))
             + $A.get<uint>(kt, t) + $A.get<uint>(w, t)
    val t2 = (rotr(a, 2) lxor rotr(a, 13) lxor rotr(a, 22)) + ((a land b) lxor (a land c) lxor (b land c))
    val () = $A.set<uint>(v, 0, t1 + t2) val () = $A.set<uint>(v, 1, a) val () = $A.set<uint>(v, 2, b)
    val () = $A.set<uint>(v, 3, c) val () = $A.set<uint>(v, 4, d + t1) val () = $A.set<uint>(v, 5, e)
    val () = $A.set<uint>(v, 6, g5) val () = $A.set<uint>(v, 7, g6)
    val () = if tr then emit_trace(f, name, bi, "sha256", t, v, 8) else ()
    val () = if first then (if t = 0 then published256(v) else ()) else ()
  in rounds256(f, tr, first, name, bi, w, v, kt, t + 1) end

fun rounds1 {sn:nat | sn <= 200}{lw,lv,lk:agz}{t:nat | t <= 80} .<80 - t>.
  (f: !$F.fd, tr: bool, first: bool, name: string sn, bi: int,
   w: !$A.arr(uint, lw, 80), v: !$A.arr(uint, lv, 8), k1: !$A.arr(uint, lk, 4), t: int t): void =
  if t >= 80 then ()
  else let
    val a = $A.get<uint>(v, 0) val b = $A.get<uint>(v, 1) val c = $A.get<uint>(v, 2)
    val d = $A.get<uint>(v, 3) val e = $A.get<uint>(v, 4)
    val fv = (if t < 20 then (b land c) lor ((lnot b) land d)
              else if t < 40 then b lxor c lxor d
              else if t < 60 then (b land c) lor (b land d) lor (c land d)
              else b lxor c lxor d): uint
    val kv = (if t < 20 then $A.get<uint>(k1, 0)
              else if t < 40 then $A.get<uint>(k1, 1)
              else if t < 60 then $A.get<uint>(k1, 2)
              else $A.get<uint>(k1, 3)): uint
    val () = $A.set<uint>(v, 0, rotl(a, 5) + fv + e + kv + $A.get<uint>(w, t))
    val () = $A.set<uint>(v, 1, a) val () = $A.set<uint>(v, 2, rotl(b, 30))
    val () = $A.set<uint>(v, 3, c) val () = $A.set<uint>(v, 4, d)
    val () = if tr then emit_trace(f, name, bi, "sha1", t, v, 5) else ()
    val () = if first then (if t = 0 then published1_first(v) else if t = 79 then published1_last(v) else ()) else ()
  in rounds1(f, tr, first, name, bi, w, v, k1, t + 1) end

fn block256 {sn:nat | sn <= 200}{lh,lb,lw,lv,lk:agz}{off:nat | off + 64 <= 128}
  (f: !$F.fd, tr: bool, first: bool, name: string sn, bi: int,
   h: !$A.arr(uint, lh, 8), buf: !$A.arr(byte, lb, 128), off: int off, kt: !$A.arr(uint, lk, 64),
   w: !$A.arr(uint, lw, 80), v: !$A.arr(uint, lv, 8)): void = let
  val () = load16(w, buf, off, 0)
  val () = sched256(w, 16)
  val () = load_into(v, h, 8, 0)
  val () = rounds256(f, tr, first, name, bi, w, v, kt, 0)
in add_into(h, v, 8, 0) end

fn block1 {sn:nat | sn <= 200}{lh,lb,lw,lv,lk:agz}{off:nat | off + 64 <= 128}
  (f: !$F.fd, tr: bool, first: bool, name: string sn, bi: int,
   h: !$A.arr(uint, lh, 8), buf: !$A.arr(byte, lb, 128), off: int off, k1: !$A.arr(uint, lk, 4),
   w: !$A.arr(uint, lw, 80), v: !$A.arr(uint, lv, 8)): void = let
  val () = load16(w, buf, off, 0)
  val () = sched1(w, 16)
  val () = load_into(v, h, 8, 0)
  val () = rounds1(f, tr, first, name, bi, w, v, k1, 0)
in add_into(h, v, 8, 0) end

fun blocks256 {sn:nat | sn <= 200}{lh,lb,lw,lv,lk:agz}{nb:nat | nb <= 2}{b:nat | b <= nb} .<nb - b>.
  (f: !$F.fd, tr: bool, chk: bool, name: string sn, h: !$A.arr(uint, lh, 8), buf: !$A.arr(byte, lb, 128),
   kt: !$A.arr(uint, lk, 64), w: !$A.arr(uint, lw, 80), v: !$A.arr(uint, lv, 8), nb: int nb, b: int b): void =
  if b >= nb then ()
  else let
    val () = block256(f, tr, (if chk then b = 0 else false), name, b, h, buf, 64 * b, kt, w, v)
  in blocks256(f, tr, chk, name, h, buf, kt, w, v, nb, b + 1) end

fun blocks1 {sn:nat | sn <= 200}{lh,lb,lw,lv,lk:agz}{nb:nat | nb <= 2}{b:nat | b <= nb} .<nb - b>.
  (f: !$F.fd, tr: bool, chk: bool, name: string sn, h: !$A.arr(uint, lh, 8), buf: !$A.arr(byte, lb, 128),
   k1: !$A.arr(uint, lk, 4), w: !$A.arr(uint, lw, 80), v: !$A.arr(uint, lv, 8), nb: int nb, b: int b): void =
  if b >= nb then ()
  else let
    val () = block1(f, tr, (if chk then b = 0 else false), name, b, h, buf, 64 * b, k1, w, v)
  in blocks1(f, tr, chk, name, h, buf, k1, w, v, nb, b + 1) end

(* ---- the digest against the platform's ---- *)

fun word_matches {lh,ls:agz}{j:nat | j < 8}{k:nat | k <= 8} .<8 - k>.
  (hex: !$A.arr(byte, lh, 64), st: !$A.arr(uint, ls, 8), j: int j, k: int k): bool =
  if k >= 8 then true
  else if byte2int0($A.get<byte>(hex, 8 * j + k)) = hex_code(nibble($A.get<uint>(st, j), k))
  then word_matches(hex, st, j, k + 1)
  else false

fun words_match {lh,ls:agz}{nw:nat | nw <= 8}{j:nat | j <= nw} .<nw - j>.
  (hex: !$A.arr(byte, lh, 64), st: !$A.arr(uint, ls, 8), nw: int nw, j: int j): bool =
  if j >= nw then true
  else if word_matches(hex, st, j, 0) then words_match(hex, st, nw, j + 1)
  else false

(* ---- the vectors ---- *)

(* 0: "abc"; 1: the 448-bit message "abcdbcdecdef...nopq"; 2: 64 bytes that are not text *)
fn byte_at (vector: int, i: int): int =
  if vector = 0 then 97 + i
  else if vector = 1 then 97 + i / 4 + (i - 4 * (i / 4))
  else (i * 7 + 3) - 256 * ((i * 7 + 3) / 256)

fn message_length (vector: int): [n:pos | n <= 128] int n =
  if vector = 0 then 3 else if vector = 1 then 56 else 64

(* the padded message in 128 bytes (64 are used for "abc"): the message, the
   byte 0x80, zeros and the length in bits as 64 bits, big endian *)
fun pad_fill {l:agz}{i:nat | i <= 128} .<128 - i>.
  (cells: !$A.arr(byte, l, 128), vector: int, i: int i): void =
  if i >= 128 then ()
  else let
    val length = message_length(vector)
    val padded_length = (if vector = 0 then 64 else 128): int
    val value =
      (if i < length then byte_at(vector, i)
       else if i = length then 128
       else if i = padded_length - 1 then (length * 8) - 256 * ((length * 8) / 256)
       else if i = padded_length - 2 then (length * 8) / 256
       else 0): int
    val () = $A.set<byte>(cells, i, $A.int2byte($AR.low_byte(value)))
  in pad_fill(cells, vector, i + 1) end

fn must_match (ok: bool): void =
  if ok then () else die("the digest differs from the platform's")

fn emit_digest {sn:nat | sn <= 200}{sk:nat | sk <= 200}{l:agz}
  (f: !$F.fd, name: string sn, kind: string sk, st: !$A.arr(uint, l, 8), nw: int): void = let
  val () = emit_str(f, name)
  val () = emit_str(f, " ")
  val () = emit_str(f, kind)
  val () = emit_str(f, " digest ")
in
  if nw = 5 then let
    val () = emit_words(f, st, 5, 0)
  in emit_str(f, " differing=0\n") end
  else let
    val () = emit_words(f, st, 8, 0)
  in emit_str(f, " differing=0\n") end
end

fn run_vector {sn:nat | sn <= 200}{lk,lc,l1:agz}
  (f: !$F.fd, vector: int, name: string sn, kt: !$A.arr(uint, lk, 64),
   h256: !$A.arr(uint, lc, 8), k1: !$A.arr(uint, l1, 4)): void = let
  val buf = $A.alloc<byte>(128)
  val () = pad_fill(buf, vector, 0)
  val length = message_length(vector)
  val nb = (if vector = 0 then 1 else 2): [nb:nat | nb <= 2] int nb
  val tr = vector < 2
  val w = $A.alloc<uint>(80)
  val v = $A.alloc<uint>(8)
  val h = $A.alloc<uint>(8)
  (* SHA-256 *)
  val () = load_into(h, h256, 8, 0)
  val () = blocks256(f, tr, (vector = 0), name, h, buf, kt, w, v, nb, 0)
  val @(buf, hex) = digest_core("256", 64, buf, length)
  val () = must_match(words_match(hex, h, 8, 0))
  val () = $A.free<byte>(hex)
  val () = emit_digest(f, name, "sha256", h, 8)
  (* SHA-1 *)
  val () = $A.set<uint>(h, 0, 0x67452301u) val () = $A.set<uint>(h, 1, 0xefcdab89u)
  val () = $A.set<uint>(h, 2, 0x98badcfeu) val () = $A.set<uint>(h, 3, 0x10325476u)
  val () = $A.set<uint>(h, 4, 0xc3d2e1f0u)
  val () = blocks1(f, tr, (vector = 0), name, h, buf, k1, w, v, nb, 0)
  val @(buf, hex) = digest_core("1", 40, buf, length)
  val () = must_match(words_match(hex, h, 5, 0))
  val () = $A.free<byte>(hex)
  val () = emit_digest(f, name, "sha1", h, 5)
  val () = $A.free<byte>(buf)
  val () = $A.free<uint>(w)
  val () = $A.free<uint>(v)
  val () = $A.free<uint>(h)
in end

(* ---- the files ---- *)

fun emit_k256 {l:agz}{i:nat | i <= 64} .<64 - i>.
  (f: !$F.fd, kt: !$A.arr(uint, l, 64), i: int i): void =
  if i >= 64 then ()
  else let
    val () = emit_str(f, "sha256 K")
    val () = emit_int(f, i)
    val () = emit_str(f, " ")
    val () = emit_word(f, $A.get<uint>(kt, i))
    val () = nl(f)
  in emit_k256(f, kt, i + 1) end

fun emit_k1_range {l:agz}{g:nat | g < 4}{j:nat | j <= 20} .<20 - j>.
  (f: !$F.fd, k1: !$A.arr(uint, l, 4), g: int g, j: int j): void =
  if j >= 20 then ()
  else let
    val () = emit_str(f, "sha1 K")
    val () = emit_int(f, 20 * g + j)
    val () = emit_str(f, " ")
    val () = emit_word(f, $A.get<uint>(k1, g))
    val () = nl(f)
  in emit_k1_range(f, k1, g, j + 1) end

fn emit_k1 {l:agz} (f: !$F.fd, k1: !$A.arr(uint, l, 4)): void = let
  val () = emit_k1_range(f, k1, 0, 0)
  val () = emit_k1_range(f, k1, 1, 0)
  val () = emit_k1_range(f, k1, 2, 0)
in emit_k1_range(f, k1, 3, 0) end

fn gen_expected {lk,lc,l1:agz}
  (f: !$F.fd, kt: !$A.arr(uint, lk, 64), h256: !$A.arr(uint, lc, 8), k1: !$A.arr(uint, l1, 4)): void = let
  val () = emit_k256(f, kt, 0)
  val () = emit_k1(f, k1)
  val () = run_vector(f, 0, "abc", kt, h256, k1)
  val () = run_vector(f, 1, "448-bit message", kt, h256, k1)
in run_vector(f, 2, "64 bytes", kt, h256, k1) end

fn gen_constants {lk,lc:agz} (f: !$F.fd, kt: !$A.arr(uint, lk, 64), h256: !$A.arr(uint, lc, 8)): void = let
  val () = emit_str(f, "sha256_k ")
  val () = emit_words64(f, kt, 0)
  val () = nl(f)
  val () = emit_str(f, "sha256_h ")
  val () = emit_words(f, h256, 8, 0)
in nl(f) end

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
  val kt = $A.alloc<uint>(64)
  val () = fill_k256(kt, 0, 2)
  val h256 = $A.alloc<uint>(8)
  val () = fill_h256(h256, 0, 2)
  val k1 = $A.alloc<uint>(4)
  val () = fill_k1(k1)
  (* the first and the last constants of FIPS 180-4, and the first hash value *)
  val () = want_word($A.get<uint>(kt, 0), 0x428a2f98u)
  val () = want_word($A.get<uint>(kt, 63), 0xc67178f2u)
  val () = want_word($A.get<uint>(h256, 0), 0x6a09e667u)
  val f = open_out("tests/dynamic/rounds/expected")
  val () = gen_expected(f, kt, h256, k1)
  val () = close_fd(f)
  val f = open_out("tests/dynamic/rounds_w32/expected")
  val () = gen_expected(f, kt, h256, k1)
  val () = close_fd(f)
  val f = open_out("tests/dynamic/reference-constants")
  val () = gen_constants(f, kt, h256)
  val () = close_fd(f)
  val () = $A.free<uint>(kt)
  val () = $A.free<uint>(h256)
in $A.free<uint>(k1) end
