#include "share/atspre_staload.hats"
#use array as A
#use builder as B
#use file as F
#use list as L
#use process as P
#use result as R

(* What the two generators of the tests' `expected` files share (sha256#92,
   sha256#93): writing bytes and numbers to a file, stopping with a message, and
   the digest the platform's own `shasum` gives a message fed on its standard
   input, which is the oracle, never the package under test. *)

(* The raise that ends the program after the message. *)
exception DieExn of ()

(* Stops the program with the message: the uncaught exception ends it with a
   failure status. *)
#pub fn die (msg: string): void

implement die (msg) = let
  val () = prerrln! (msg)
in $raise(DieExn()) end

#pub fn close_fd (f: $F.fd): void

implement close_fd (f) = let
  val r = $F.file_close(f)
in $R.discard<int><$F.io_error>(r) end

(* The first k bytes of a, written to f; the array is given back. *)
#pub fn write_prefix {l:agz}{c:pos}{k:nat | k <= c}
  (f: !$F.fd, a: $A.arr(byte, l, c), k: int k): $A.arr(byte, l, c)

implement write_prefix (f, a, k) =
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

#pub fn emit_str {sn:nat | sn <= 200} (f: !$F.fd, s: string sn): void

implement emit_str (f, s) = let
  var b = $B.create()
  val () = $B.bput(b, s)
  val @(a, n) = $B.into_arr(b)
  val a = write_prefix(f, a, n)
in $A.free<byte>(a) end

#pub fn emit_int (f: !$F.fd, v: int): void

implement emit_int (f, v) = let
  var b = $B.create()
  val () = $B.put_int(b, v)
  val @(a, n) = $B.into_arr(b)
  val a = write_prefix(f, a, n)
in $A.free<byte>(a) end

#pub fn nl (f: !$F.fd): void

implement nl (f) = emit_str(f, "\n")

(* What opening an output file gave. *)
#pub datavtype opened_out =
  | opened_out_file of $F.fd
  | opened_out_failed of string

(* The file at path, made empty and opened for writing, or why it was not. *)
#pub fn open_out {sn:pos | sn <= 200} (path: string sn): opened_out

implement open_out (path) = let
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
  | ~$R.ok(f) => opened_out_file(f)
  | ~$R.err(e) => opened_out_failed($F.io_error_text(e))
end

fn arg {sn:nat | sn <= 1024} (s: string sn): $P.arg_entry = let
  var b = $B.create()
  val () = $B.bput(b, s)
  val @(arr, len) = $B.into_arr(b)
in @(arr, len) end

(* The first hl characters the child writes, into hex; the count so far, at most hl *)
fun copy_hex {lc:agz}{lh:agz}{hl:pos | hl <= 64}{got:nat | got <= hl}{k:nat | k <= 128}{i:nat | i <= k} .<k - i>.
  (chunk: !$A.arr(byte, lc, 128), hex: !$A.arr(byte, lh, 64), hl: int hl,
   got: int got, k: int k, i: int i): [g:nat | g <= hl] int g =
  if i >= k then got
  else if got < hl then let
    val () = $A.set<byte>(hex, got, $A.get<byte>(chunk, i))
  in copy_hex(chunk, hex, hl, got + 1, k, i + 1) end
  else copy_hex(chunk, hex, hl, got, k, i + 1)

(* What reading the child's output gave: how many of the hl digest characters
   came, or the read's failure. *)
datavtype drained (hl:int) =
  | {g:nat | g <= hl} drained_count(hl) of int g
  | drained_read_failed(hl) of $F.io_error

(* The child's output is read to its end (a few reads of 128 bytes at most). *)
fun drain {lc:agz}{lh:agz}{hl:pos | hl <= 64}{got:nat | got <= hl}{fuel:nat} .<fuel>.
  (fd: !$F.fd, chunk: !$A.arr(byte, lc, 128), hex: !$A.arr(byte, lh, 64),
   hl: int hl, got: int got, fuel: int fuel): drained(hl) =
  if fuel > 0 then
    (case+ $F.file_read(fd, chunk, 128) of
    | ~$R.ok(k) =>
        if k = 0 then drained_count(got)
        else let
          val got2 = copy_hex(chunk, hex, hl, got, k, 0)
        in drain(fd, chunk, hex, hl, got2, fuel - 1) end
    | ~$R.err(e) => drained_read_failed(e))
  else drained_count(got)

fn drained_free {hl:int} (d: drained(hl)): void =
  case+ d of
  | ~drained_count(_) => ()
  | ~drained_read_failed(_) => ()

(* How shasum ended. *)
datavtype shasum_end =
  | shasum_ended_ok
  | shasum_ended_badly of string

fn wait_shasum (child: $P.child): shasum_end =
  case+ $P.child_wait_outcome(child) of
  | ~$P.child_exited(s) => if s = 0 then shasum_ended_ok() else shasum_ended_badly("shasum failed")
  | ~$P.child_signaled(_) => shasum_ended_badly("shasum was killed")
  | ~$P.child_wait_failed(_) => shasum_ended_badly("waiting for shasum failed")
  | ~$P.child_wait_unexpected(_) => shasum_ended_badly("shasum ended in an unexpected way")

(* The answer of digest_core: the message array is given back in each case, and
   the digest only when exactly hl characters of it came (the count is hl in the
   type of digest_got), so a short output is never taken for a digest. *)
#pub datavtype digest_answer (l:addr, c:int, hl:int) =
  | {lh:agz}{g:int | g == hl} digest_got(l, c, hl) of ($A.arr(byte, l, c), $A.arr(byte, lh, 64), int g)
  | {g:nat | g < hl} digest_short(l, c, hl) of ($A.arr(byte, l, c), int g)
  | digest_failed(l, c, hl) of ($A.arr(byte, l, c), string)

(* The hex digest (hl characters in the first bytes of the result) of the first
   k bytes of a, by `shasum -a <alg>`. *)
#pub fn digest_core {sn:pos | sn <= 8}{hl:pos | hl <= 64}{l:agz}{c:pos}{k:nat | k <= c}
  (alg: string sn, hl: int hl, a: $A.arr(byte, l, c), k: int k): digest_answer(l, c, hl)

implement digest_core (alg, hl, a, k) = let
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
      val d = drain(out_fd, chunk, hex, hl, 0, 32)
      val () = $A.free<byte>(chunk)
      val () = close_fd(out_fd)
    in
      case+ wait_shasum(child) of
      | ~shasum_ended_badly(why) => let
          val () = $A.free<byte>(hex)
          val () = drained_free(d)
        in digest_failed(a, why) end
      | ~shasum_ended_ok() =>
          (case+ d of
          | ~drained_read_failed(e) => let
              val () = $A.free<byte>(hex)
            in digest_failed(a, $F.io_error_text(e)) end
          | ~drained_count(g) =>
              if g = hl then digest_got(a, hex, g)
              else let
                val () = $A.free<byte>(hex)
              in digest_short(a, g) end)
    end
  | ~$R.err(_) => digest_failed(a, "cannot run shasum")
end

(* A digest shorter than hl characters stops the program, with the count. *)
#pub fn say_short (g: int): void

implement say_short (g) = let
  val () = prerr! ("shasum wrote ")
  val () = prerr! (g)
  val () = prerrln! (" characters, fewer than a digest")
in die("short digest") end
