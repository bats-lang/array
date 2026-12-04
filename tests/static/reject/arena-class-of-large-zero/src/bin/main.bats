#include "share/atspre_staload.hats"
#use array as A

(* A size of 0 has no class: arena_class_of_large takes a positive size. *)
fn hold (): void =
  case+ $A.arena_class_of_large(0) of
  | ~$A.arena_fits_large(class | max) =>
    (case+ $A.arena_create_class_large<byte>(class | max) of
     | ~$A.arena_some(ar) => $A.arena_destroy<byte>(ar)
     | ~$A.arena_none() => ())
  | ~$A.arena_too_large_large() => ()

implement main0 () = hold()
