#include "share/atspre_staload.hats"

(* Rewrites the generated region of src/lib.bats, or with --check fails when
   it is not what region.bats writes (sha256#88; region.bats says how). *)

staload "region.sats"

implement main0 () = let
  val status = report(run(command_mode(), "../../src/lib.bats", "../../src/lib.bats"))
in if status = 0 then () else exit_void(status) end
