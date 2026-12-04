#include "share/atspre_staload.hats"
#use array as A

(* A dependent matches ARENA_CLASS exhaustively: this is zip's `class_most`
   (zip_2026.12.2.1250, src/lib.bats), copied as published. A constructor added to
   ARENA_CLASS makes the match nonexhaustive and fails zip's check (array#117
   follow-up, keyword: arena-large). *)
prfn class_most {max:int} (class: $A.ARENA_CLASS(max)): [0 < max; max <= 16777216] void =
  case+ class of
  | $A.Arena64KiB() => ()
  | $A.Arena256KiB() => ()
  | $A.Arena1MiB() => ()
  | $A.Arena4MiB() => ()
  | $A.Arena16MiB() => ()

implement main0 () = ()
