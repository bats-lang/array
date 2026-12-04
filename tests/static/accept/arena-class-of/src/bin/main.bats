#include "share/atspre_staload.hats"
#use array as A

(* A size known only at run time takes the smallest class that holds
   it (arena_class_of), and a piece of that size fits there. *)
fn hold {n:pos} (n: int n): void =
  case+ $A.arena_class_of(n) of
  | ~$A.arena_fits(class | max) =>
    (case+ $A.arena_create_class<byte>(class | max) of
     | ~$A.arena_some(ar) => let
         val p = $A.arena_alloc<byte>(ar, n)
         val () = $A.arena_return<byte>(ar, p)
       in $A.arena_destroy<byte>(ar) end
     | ~$A.arena_none() => ())
  | ~$A.arena_too_large() => ()

fn hold_large {n:pos} (n: int n): void =
  case+ $A.arena_class_of_large(n) of
  | ~$A.arena_fits_large(class | max) =>
    (case+ $A.arena_create_class_large<byte>(class | max) of
     | ~$A.arena_some(ar) => let
         val p = $A.arena_alloc<byte>(ar, n)
         val () = $A.arena_return<byte>(ar, p)
       in $A.arena_destroy<byte>(ar) end
     | ~$A.arena_none() => ())
  | ~$A.arena_too_large_large() => ()

(* arena_class_of_large: a piece of 40 MB takes the 64 MiB class and one of 200 MB the 256 MiB class (array#117) *)
implement main0 () = let
  val () = hold(300000)
  val () = hold_large(40000000)
in hold_large(200000000) end
