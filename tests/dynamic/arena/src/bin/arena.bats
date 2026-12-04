#include "share/atspre_staload.hats"
#use array as A

(* An arena hands out more than one alloc may (three 1 MiB pieces of a
   4 MiB arena); pieces start as zero bytes, keep what is written to
   them, do not overlap, and all go back before the arena is destroyed. *)
(* The class arena_class_of gives n: the smallest that holds it, or 0
   when none does *)
fn class_of {n:pos} (n: int n): int =
  case+ $A.arena_class_of(n) of
  | ~$A.arena_fits(_ | max) => max
  | ~$A.arena_too_large() => 0

(* The same for arena_class_of_large (array#117): the old answers up to 16 MiB, then the 64 MiB and 256 MiB classes *)
fn large_of {n:pos} (n: int n): int =
  case+ $A.arena_class_of_large(n) of
  | ~$A.arena_fits_large(_ | max) => max
  | ~$A.arena_too_large_large() => 0

implement main0 () = let
  val () = (case+ $A.arena_create_class<byte>($A.Arena4MiB() | 4194304) of
    | ~$A.arena_some(ar) => let
        val p = $A.arena_alloc<byte>(ar, 1048576)
        val q = $A.arena_alloc<byte>(ar, 1048576)
        val r = $A.arena_alloc<byte>(ar, 1048576)
        val z = byte2int0($A.get<byte>(q, 524288))
        val () = $A.set<byte>(p, 1048575, $A.int2byte(1))
        val () = $A.set<byte>(q, 0, $A.int2byte(2))
        val () = $A.set<byte>(q, 1048575, $A.int2byte(3))
        val () = $A.set<byte>(r, 0, $A.int2byte(4))
        val () = println! ("zero ", z, ", edges ",
          byte2int0($A.get<byte>(p, 1048575)), " ",
          byte2int0($A.get<byte>(q, 0)), " ",
          byte2int0($A.get<byte>(q, 1048575)), " ",
          byte2int0($A.get<byte>(r, 0)))
        val () = $A.arena_return<byte>(ar, p)
        val () = $A.arena_return<byte>(ar, q)
        val () = $A.arena_return<byte>(ar, r)
      in $A.arena_destroy<byte>(ar) end
    | ~$A.arena_none() => println! ("FAIL: no arena"))
  val () = (case+ $A.arena_create_class<int>($A.Arena64KiB() | 65536) of
    | ~$A.arena_some(ar) => let
        val p = $A.arena_alloc<int>(ar, 600)
        val q = $A.arena_alloc<int>(ar, 400)
        val () = $A.set<int>(p, 599, ~5)
        val () = $A.set<int>(q, 0, 6)
        val () = println! ("ints ", $A.get<int>(p, 599), " ", $A.get<int>(q, 0), " ", $A.get<int>(q, 399))
        val () = $A.arena_return<int>(ar, q)
        val () = $A.arena_return<int>(ar, p)
      in $A.arena_destroy<int>(ar) end
    | ~$A.arena_none() => println! ("FAIL: no arena"))
  (* the 64 MiB and 256 MiB classes: a piece of the whole arena, its first and last bytes kept (array#117) *)
  val () = (case+ $A.arena_create_class_large<byte>($A.ArenaLarge64MiB() | 67108864) of
    | ~$A.arena_some(ar) => let
        val p = $A.arena_alloc<byte>(ar, 67108864)
        val z = byte2int0($A.get<byte>(p, 33554432))
        val () = $A.set<byte>(p, 0, $A.int2byte(7))
        val () = $A.set<byte>(p, 67108863, $A.int2byte(8))
        val () = println! ("64 MiB ", z, " ", byte2int0($A.get<byte>(p, 0)), " ", byte2int0($A.get<byte>(p, 67108863)))
        val () = $A.arena_return<byte>(ar, p)
      in $A.arena_destroy<byte>(ar) end
    | ~$A.arena_none() => println! ("FAIL: no arena"))
  val () = (case+ $A.arena_create_class_large<byte>($A.ArenaLarge256MiB() | 268435456) of
    | ~$A.arena_some(ar) => let
        val p = $A.arena_alloc<byte>(ar, 268435456)
        val z = byte2int0($A.get<byte>(p, 134217728))
        val () = $A.set<byte>(p, 0, $A.int2byte(9))
        val () = $A.set<byte>(p, 268435455, $A.int2byte(10))
        val () = println! ("256 MiB ", z, " ", byte2int0($A.get<byte>(p, 0)), " ", byte2int0($A.get<byte>(p, 268435455)))
        val () = $A.arena_return<byte>(ar, p)
      in $A.arena_destroy<byte>(ar) end
    | ~$A.arena_none() => println! ("FAIL: no arena"))
  val () = println! ("classes ", class_of(1), " ", class_of(65536), " ", class_of(65537), " ",
    class_of(262145), " ", class_of(1048577), " ", class_of(4194304), " ", class_of(4194305), " ",
    class_of(16777216), " ", class_of(16777217), " ", class_of(67108864))
  val () = println! ("large ", large_of(1), " ", large_of(65537), " ", large_of(16777216), " ", large_of(16777217), " ",
    large_of(67108864), " ", large_of(67108865), " ", large_of(268435456), " ", large_of(268435457))
in () end
