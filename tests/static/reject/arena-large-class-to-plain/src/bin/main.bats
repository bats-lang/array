#include "share/atspre_staload.hats"
#use array as A

(* A class of ARENA_CLASS_LARGE is not an ARENA_CLASS: arena_create_class does not take it (array#117). *)
implement main0 () =
  case+ $A.arena_create_class<byte>($A.ArenaLarge256MiB() | 268435456) of
  | ~$A.arena_some(ar) => $A.arena_destroy<byte>(ar)
  | ~$A.arena_none() => ()
