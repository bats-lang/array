#include "share/atspre_staload.hats"
#use array as A

(* 128 MiB is not a class: no constructor of ARENA_CLASS is indexed by
   it, so the 256 MiB one does not prove it (array#117). *)
implement main0 () =
  case+ $A.arena_create_class<byte>($A.Arena256MiB() | 134217728) of
  | ~$A.arena_some(ar) => $A.arena_destroy<byte>(ar)
  | ~$A.arena_none() => ()
