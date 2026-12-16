(* region_tests -- the tests of region.bats, run by `bats test` in
   scripts/gen-fast-compress: every way a run ends, each by its words or its
   constructor. The fixtures are tests/*.txt; a rewrite is written to
   build/region-test.txt. *)

#include "share/atspre_staload.hats"

#use array as A
#use builder as B
#use file as F
#use result as R

staload "region.sats"

fn _done (o: outcome): bool =
  case+ o of
  | ~Done() => true
  | ~Failed(_) => false
  | ~Io_failed(_, _) => false

fn _failed (o: outcome, f: failure): bool =
  case+ o of
  | ~Done() => false
  | ~Failed(g) => failure_words(g) = failure_words(f)
  | ~Io_failed(_, _) => false

fn _io (o: outcome, s: io_step, e: $F.io_error): bool =
  case+ o of
  | ~Done() => false
  | ~Failed(_) => false
  | ~Io_failed(s2, e2) => step_words(s2) = step_words(s) && $F.io_error_text(e2) = $F.io_error_text(e)

(* The words of a mode: rewrite, check, or its failure's *)
fn _mode_words (m: mode): string =
  case+ m of
  | ~Rewrite() => "rewrite"
  | ~Check() => "check"
  | ~Bad_command(f) => failure_words(f)

(* The words of the mode of a command line of the program alone: its name and
   a NUL *)
fn _mode_of_program {an:nat | an + 1 <= 4096} (program: string an): string = let
  var b = $B.create()
  val () = $B.bput(b, program)
  val () = $B.put_byte(b, 0)
  val @(a, n) = $B.to_arr(b)
  val @(fz, v) = $A.freeze<byte>(a)
  val words = _mode_words(mode_of{..}{$B.BUILDER_CAP}($R.some(n), v))
  val () = $A.drop<byte>(fz, v)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in words end

(* The words of the mode of a command line of the program and one argument,
   each with its NUL *)
fn _mode_of_argument {an:nat}{bn:nat | an + bn + 2 <= 4096}
  (program: string an, argument: string bn): string = let
  var b = $B.create()
  val () = $B.bput(b, program)
  val () = $B.put_byte(b, 0)
  val () = $B.bput(b, argument)
  val () = $B.put_byte(b, 0)
  val @(a, n) = $B.to_arr(b)
  val @(fz, v) = $A.freeze<byte>(a)
  val words = _mode_words(mode_of{..}{$B.BUILDER_CAP}($R.some(n), v))
  val () = $A.drop<byte>(fz, v)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in words end

(* The mode when the command line could not be read *)
fn _mode_unread (): string = let
  val a = $A.alloc<byte>(16)
  val @(fz, v) = $A.freeze<byte>(a)
  val words = _mode_words(mode_of{..}{16}($R.none(), v))
  val () = $A.drop<byte>(fz, v)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in words end

$UNITTEST.run begin

fn test_failure_words (): bool =
  failure_words(Command_line_unreadable()) = "the command line cannot be read"
  && failure_words(Usage()) = "usage: gen_fast_compress [--check]"
  && failure_words(Too_large()) = "src/lib.bats is larger than 1 MiB"
  && failure_words(Write_empty()) = "a write of src/lib.bats wrote nothing"
  && failure_words(Write_cut()) = "a write of src/lib.bats was cut short"
  && failure_words(No_begin_marker()) = "src/lib.bats has no begin marker"
  && failure_words(No_end_marker()) = "src/lib.bats has no end marker"
  && failure_words(End_before_begin()) = "the end marker of src/lib.bats is not after the line of its begin marker"
  && failure_words(Region_differs()) = "the generated region of src/lib.bats is not what scripts/gen-fast-compress writes"

fn test_step_words (): bool =
  step_words(Opening()) = "src/lib.bats cannot be opened: "
  && step_words(Reading()) = "src/lib.bats cannot be read: "
  && step_words(Closing()) = "src/lib.bats cannot be closed: "
  && step_words(Creating()) = "src/lib.bats cannot be opened to be written: "
  && step_words(Writing()) = "src/lib.bats cannot be written: "

fn test_is_done (): bool = let
  val done = Done()
  val failed = Failed(Usage())
  val io = Io_failed(Reading(), $F.NotFound())
  val answers = is_done(done) && ~is_done(failed) && ~is_done(io)
  val () = outcome_free(done)
  val () = outcome_free(failed)
  val () = outcome_free(io)
in answers end

fn test_report (): bool =
  report(Done()) = 0
  && report(Failed(Usage())) = 1
  && report(Io_failed(Reading(), $F.NotFound())) = 1

fn test_first_failure (): bool =
  _failed(first_failure(Done(), Failed(Usage())), Usage())
  && _failed(first_failure(Failed(Too_large()), Io_failed(Closing(), $F.DeviceError())), Too_large())

fn test_closed (): bool =
  _done(closed($R.ok(0)))
  && _io(closed($R.err($F.DeviceError())), Closing(), $F.DeviceError())

fn test_written (): bool =
  _done(written($F.FullWrite(5), 5))
  && _done(written($F.EmptyWrite(), 0))
  && _failed(written($F.EmptyWrite(), 5), Write_empty())
  && _failed(written($F.PartialWrite(2, 5), 5), Write_cut())
  && _io(written($F.FailedWrite($F.StorageFull()), 5), Writing(), $F.StorageFull())

fn test_mode_of (): bool =
  _mode_of_program("gen_fast_compress") = "rewrite"
  && _mode_of_argument("gen_fast_compress", "--check") = "check"
  && _mode_of_argument("gen_fast_compress", "--chec") = "usage: gen_fast_compress [--check]"
  && _mode_unread() = "the command line cannot be read"

fn test_run_bad_command (): bool =
  _failed(run(Bad_command(Usage()), "tests/stale.txt", "tests/stale.txt"), Usage())

fn test_run_check_of_the_package (): bool =
  _done(run(Check(), "../../src/lib.bats", "../../src/lib.bats"))

fn test_run_check_of_a_stale_region (): bool =
  _failed(run(Check(), "tests/stale.txt", "tests/stale.txt"), Region_differs())

fn test_run_markers_missing (): bool =
  _failed(run(Check(), "tests/no-begin.txt", "tests/no-begin.txt"), No_begin_marker())
  && _failed(run(Check(), "tests/no-end.txt", "tests/no-end.txt"), No_end_marker())
  && _failed(run(Check(), "tests/end-before.txt", "tests/end-before.txt"), End_before_begin())

fn test_run_input_unreadable (): bool =
  _io(run(Check(), "tests/missing.txt", "tests/missing.txt"), Opening(), $F.NotFound())
  && _io(run(Check(), "tests", "tests"), Reading(), $F.IsADirectory())

fn test_run_rewrite (): bool =
  _done(run(Rewrite(), "tests/stale.txt", "build/region-test.txt"))
  && _done(run(Check(), "build/region-test.txt", "build/region-test.txt"))

fn test_run_rewrite_unwritable (): bool =
  _io(run(Rewrite(), "tests/stale.txt", "tests/missing/region-test.txt"), Creating(), $F.NotFound())

fn test_write_chunks_refused (): bool =
  case+ open_path("tests/stale.txt", $F.ReadOnly(), $F.OpenExisting()) of
  | ~$R.ok(f) => let
      val r = $B.sized_rope_create()
      val () = $B.sized_rope_bput(r, "x")
      val refused = _io(write_chunks(f, $B.sized_rope_chunks(r)), Writing(), $F.BadDescriptor())
      val shut = _done(close_fd(f))
    in refused && shut end
  | ~$R.err(_) => false

end
