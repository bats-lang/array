(* array -- linear memory safety library for bats *)
(* Typed arrays with linear ownership -- no raw pointers. *)
(* Typed arrays with linear ownership. *)

#include "share/atspre_staload.hats"

(* ============================================================
   Types
   ============================================================ *)

(* An array of n elements of a at l, owned by o: null for an array from
   alloc (free releases it), an arena's address for a piece of that
   arena (only arena_return takes it back). Everything that reads or
   writes an array works for any owner. *)
#pub absvtype arrx(a:t@ype, l:addr, n:int, o:addr)

#pub vtypedef arr(a:t@ype, l:addr, n:int) = arrx(a, l, n, null)

#pub absvtype frozenx(a:t@ype, l:addr, n:int, k:int, o:addr)

#pub vtypedef frozen(a:t@ype, l:addr, n:int, k:int) = frozenx(a, l, n, k, null)

#pub absvtype borrow(a:t@ype, l:addr, n:int)

(* ============================================================
   Allocate / free
   ============================================================ *)

(* n elements, all zero bytes. Only element types for which zero bytes
   are a valid value have an instance: byte, char, bool, int, uint and
   Int ([i:int] int i).
   For any other type (a pointer, say, which would be null) there is no
   instance, so alloc<T> does not compile. *)
#pub fun{a:t@ype}
alloc
  {n:pos | n <= 1048576}
  (n: int n)
  : [l:agz] arr(a, l, n)

(* The allocation could not be had: alloc_none, never a null array (alloc has
   no such case, so at a tight address-space limit it answers a NULL that its
   type cannot show; array allocation-failure). *)
#pub datavtype alloc_made(a:t@ype, n:int) =
  | {l:agz} alloc_some(a, n) of arr(a, l, n)
  | alloc_none(a, n) of ()

(* alloc, with the failure in the type as arena_made does for an arena: the
   caller must match alloc_none. Same instances as alloc. *)
#pub fun{a:t@ype}
alloc_checked
  {n:pos | n <= 1048576}
  (n: int n)
  : alloc_made(a, n)

#pub fun{a:t@ype}
free
  {l:agz}{n:nat}
  (arr: arr(a, l, n))
  : void

(* ============================================================
   Element access (bounds-checked)
   ============================================================ *)

#pub fun{a:t@ype}
get
  {l:agz}{o:addr}{n,i:nat | i < n}
  (arr: !arrx(a, l, n, o), i: int i)
  : a

#pub fun{a:t@ype}
set
  {l:agz}{o:addr}{n,i:nat | i < n}
  (arr: !arrx(a, l, n, o), i: int i, v: a)
  : void

(* ============================================================
   Freeze / thaw borrow protocol
   ============================================================ *)

#pub fun{a:t@ype}
freeze
  {l:agz}{o:addr}{n:nat}
  (arr: arrx(a, l, n, o))
  : @(frozenx(a, l, n, 1, o), borrow(a, l, n))

#pub fun{a:t@ype}
thaw
  {l:agz}{o:addr}{n:nat}
  (f: frozenx(a, l, n, 0, o))
  : arrx(a, l, n, o)

#pub fun{a:t@ype}
dup
  {l:agz}{o:addr}{n:nat}{k:pos}
  (f: !frozenx(a, l, n, k, o) >> frozenx(a, l, n, k+1, o),
   b: !borrow(a, l, n))
  : borrow(a, l, n)

#pub fun{a:t@ype}
drop
  {l:agz}{o:addr}{n:nat}{k:pos}
  (f: !frozenx(a, l, n, k, o) >> frozenx(a, l, n, k-1, o),
   b: borrow(a, l, n))
  : void

(* ============================================================
   Read from borrow (bounds-checked)
   ============================================================ *)

#pub fun{a:t@ype}
read
  {l:agz}{n,i:nat | i < n}
  (b: !borrow(a, l, n), i: int i)
  : a

(* ============================================================
   Borrow split / join
   ============================================================ *)

#pub fun{a:t@ype}
borrow_split
  {l:agz}{o:addr}{n,m:nat | m <= n}{k:pos}
  (f: !frozenx(a, l, n, k, o) >> frozenx(a, l, n, k+1, o),
   b: borrow(a, l, n), m: int m)
  : @(borrow(a, l, m), borrow(a, l+m, n-m))

#pub fun{a:t@ype}
borrow_join
  {l:agz}{o:addr}{n,m:nat}{k:int | k > 1}
  (f: !frozenx(a, l, n+m, k, o) >> frozenx(a, l, n+m, k-1, o),
   left: borrow(a, l, n), right: borrow(a, l+n, m))
  : borrow(a, l, n+m)

(* ============================================================
   Borrow single element
   ============================================================ *)

#pub fun{a:t@ype}
borrow_at
  {l:agz}{o:addr}{n:pos}{i:nat | i < n}{k:pos}
  (f: !frozenx(a, l, n, k, o) >> frozenx(a, l, n, k+1, o),
   b: !borrow(a, l, n), i: int i)
  : borrow(a, l+i, 1)

#pub fun{a:t@ype}
drop_borrow_at
  {l:agz}{o:addr}{n:pos}{i:nat | i < n}{k:int | k > 1}
  (f: !frozenx(a, l, n, k, o) >> frozenx(a, l, n, k-1, o),
   b: borrow(a, l+i, 1))
  : void

(* ============================================================
   Safe text -- compile-time character verification
   ============================================================ *)

#pub stadef SAFE_CHAR (c:int) =
  (c >= 0 && c < 256)

#pub abstype text (n:int) = ptr

#pub absvtype text_builder (n:int, filled:int)

#pub fun text_build
  {n:pos}
  (n: int n)
  : text_builder(n, 0)

#pub fun text_putc
  {c:int | SAFE_CHAR(c)} {n:pos} {i:nat | i < n}
  (b: text_builder(n, i), i: int i, c: int c)
  : text_builder(n, i+1)

#pub fun text_done
  {n:pos}
  (b: text_builder(n, n))
  : text(n)

#pub fun text_get
  {n,i:nat | i < n}
  (t: text(n), i: int i)
  : byte

(* The text of a string's n bytes, not a copy: a string is never freed
   or changed, so its bytes stay as they are. A string literal's text
   costs no allocation, where text_build (and every text built from
   bytes) allocates one that is never freed. The empty literal's text,
   text(0), has no byte to read (text_get needs i < n). *)
#pub fun text_lit
  {n:nat}
  (s: string n)
  : text(n)


(* ============================================================
   Text from bytes -- runtime SAFE_CHAR validation
   ============================================================ *)

#pub datavtype text_result(n:int) =
  | {n:int} text_ok(n) of (text(n))
  | {n:int} text_fail(n) of ()

#pub fun text_from_bytes
  {lb:agz}{n:pos}
  (src: !borrow(byte, lb, n), len: int n): text_result(n)

(* ============================================================
   Utility -- int to byte conversion
   ============================================================ *)

#pub fun int2byte{i:nat | i < 256}(i: int i): byte

(* ============================================================
   Write operations (byte-level)
   ============================================================ *)

#pub fun write_byte
  {l:agz}{o:addr}{n:nat}{i:nat | i < n}{v:nat | v < 256}
  (arr: !arrx(byte, l, n, o), i: int i, v: int v): void

#pub fun write_u16le
  {l:agz}{o:addr}{n:nat}{i:nat | i + 2 <= n}{v:nat | v < 65536}
  (arr: !arrx(byte, l, n, o), i: int i, v: int v): void

(* v as 4 little-endian bytes at i (two's complement), on any host and
   at any offset. *)
#pub fun write_i32
  {l:agz}{o:addr}{n:nat}{i:nat | i + 4 <= n}
  (arr: !arrx(byte, l, n, o), i: int i, v: int): void

#pub fun write_borrow
  {ld:agz}{o:addr}{ls:agz}{m:nat}{n:nat}{off:nat | off + n <= m}
  (dst: !arrx(byte, ld, m, o), off: int off,
   src: !borrow(byte, ls, n), len: int n): void

#pub fun write_text
  {l:agz}{o:addr}{m:nat}{n:nat}{off:nat | off + n <= m}
  (dst: !arrx(byte, l, m, o), off: int off,
   src: text(n), len: int n): void

(* ============================================================
   Content text -- wider character set for attribute values
   ============================================================ *)

#pub stadef SAFE_CONTENT_CHAR(c:int) =
  (c >= 32 && c <= 126)
  && c != 34
  && c != 38
  && c != 60
  && c != 62

#pub absvtype content_text(l:addr, n:int)

#pub absvtype content_text_builder(l:addr, n:int, filled:int)

#pub fun content_text_build
  {n:pos | n <= 1048576}
  (n: int n)
  : [l:agz] content_text_builder(l, n, 0)

#pub fun content_text_putc
  {c:int | SAFE_CONTENT_CHAR(c)} {l:agz} {n:pos} {i:nat | i < n}
  (b: content_text_builder(l, n, i), i: int i, c: int c)
  : content_text_builder(l, n, i+1)

#pub fun content_text_done
  {l:agz} {n:pos}
  (b: content_text_builder(l, n, n))
  : content_text(l, n)

#pub fun content_text_get
  {l:agz} {n,i:nat | i < n}
  (t: !content_text(l, n), i: int i)
  : byte

#pub fun content_text_free
  {l:agz} {n:nat}
  (t: content_text(l, n))
  : void

#pub fun text_to_content
  {n:pos | n <= 1048576}
  (t: text(n), len: int n)
  : [l:agz] content_text(l, n)

#pub fun write_content_text
  {ld:agz}{o:addr}{ls:agz}{m:nat}{n:nat}{off:nat | off + n <= m}
  (dst: !arrx(byte, ld, m, o), off: int off,
   src: !content_text(ls, n), len: int n): void

(* ============================================================
   Arena -- one large region, handed out in pieces
   ============================================================ *)

(* alloc takes at most 1048576 elements, a bound kept on purpose to limit
   fragmentation (allocation size). Code that needs more takes pieces of an arena: a region
   of max elements of a, of which used are handed out, with k pieces
   outstanding. A piece is an arrx owned by the arena (o = la): it reads
   and writes like any array, free does not take it, and only
   arena_return gives it back. An arena is destroyed when no piece is
   outstanding. Pieces are never reused, so every piece is zero bytes;
   as with alloc, arena_create and arena_create_class have instances only
   for element types where zero bytes are a valid value. An arena's size
   is one of the classes (ARENA_CLASS) when made by arena_create_class
   (arena class). *)
#pub absvtype arena(a:t@ype, l:addr, max:int, used:int, k:int)

(* The region could not be had: arena_none, never a null arena. *)
#pub datavtype arena_made(a:t@ype, max:int) =
  | {l:agz} arena_some(a, max) of arena(a, l, max, 0, 0)
  | arena_none(a, max) of ()

(* The sizes an arena made by arena_create_class may have (the deprecated
   arena_create takes any size and has none of this), counted in elements of
   its type (not bytes): five constants fixed at compile time, so a freed
   region is the size of the next one asked for, where regions of any size
   would pile up unused (the allocator's free list, bats-lang/bats#241, does
   not use these classes yet). Each constructor is indexed by a literal:
   a size computed at run time, or a constant that is not one of these,
   has no proof, and arena_create_class does not take it. Powers of 4, from
   65536 to 16777216 elements: a piece above the smallest class fills
   more than a quarter of its arena. For byte arenas that is 64 KiB to
   16 MiB; quire's page arena is PAGE_BYTES, 4 MiB (src/pages.bats), and its
   sync file is SYNC_MAX_BYTES, 16 MiB (src/sync.bats). The constructors
   are the published five and stay five (array#117, keyword: arena-large):
   a dependent matches them exhaustively. *)
#pub dataprop ARENA_CLASS(int) =
  | Arena64KiB(65536)
  | Arena256KiB(262144)
  | Arena1MiB(1048576)
  | Arena4MiB(4194304)
  | Arena16MiB(16777216)

(* The largest class *)
#pub stadef ARENA_MOST = 16777216

(* The classes of ARENA_CLASS and the two above them (arena-large, array#117):
   its own dataprop, so ARENA_CLASS has no new constructor. 64 MiB and 256 MiB
   are the bound of quire's pieces (a fetched book, an entry, a backup:
   BACKUP_MAX_BYTES and the data_size bound of src/book.bats, quire#1277);
   arena_create_class_large takes it. *)
#pub dataprop ARENA_CLASS_LARGE(int) =
  | ArenaLarge64KiB(65536)
  | ArenaLarge256KiB(262144)
  | ArenaLarge1MiB(1048576)
  | ArenaLarge4MiB(4194304)
  | ArenaLarge16MiB(16777216)
  | ArenaLarge64MiB(67108864)
  | ArenaLarge256MiB(268435456)

(* The largest class of ARENA_CLASS_LARGE *)
#pub stadef ARENA_MOST_LARGE = 268435456

(* The smallest class that holds n elements, or none: n is over
   ARENA_MOST *)
#pub datavtype arena_fit(n:int) =
  | {max:int | n <= max} arena_fits(n) of (ARENA_CLASS(max) | int max)
  | arena_too_large(n) of ()

#pub fn arena_class_of {n:pos} (n: int n): arena_fit(n)

(* arena_class_of over ARENA_CLASS_LARGE: the smallest class that holds n
   elements, or none when n is over ARENA_MOST_LARGE (arena-large) *)
#pub datavtype arena_fit_large(n:int) =
  | {max:int | n <= max} arena_fits_large(n) of (ARENA_CLASS_LARGE(max) | int max)
  | arena_too_large_large(n) of ()

#pub fn arena_class_of_large {n:pos} (n: int n): arena_fit_large(n)

(* A region of max elements, max one of the classes (arena class) *)
#pub fun{a:t@ype}
arena_create_class
  {max:int}
  (class: ARENA_CLASS(max) | max: int max)
  : arena_made(a, max)

(* arena_create_class for a class of ARENA_CLASS_LARGE (arena-large) *)
#pub fun{a:t@ype}
arena_create_class_large
  {max:int}
  (class: ARENA_CLASS_LARGE(max) | max: int max)
  : arena_made(a, max)

(* Deprecated, kept beside arena_create_class so no dependent breaks
   (arena class, array#67 removes it): a region of any max up to 268435456 *)
#pub fun{a:t@ype}
arena_create
  {max:pos | max <= 268435456}
  (max: int max)
  : arena_made(a, max)

(* A piece of n elements; one that does not fit does not type-check. *)
#pub fun{a:t@ype}
arena_alloc
  {la:agz}{max,used,k:nat}{n:pos | used + n <= max}
  (ar: !arena(a, la, max, used, k) >> arena(a, la, max, used + n, k + 1),
   n: int n)
  : [l:agz] arrx(a, l, n, la)

#pub fun{a:t@ype}
arena_return
  {la:agz}{max,used:nat}{k:pos}{l:agz}{n:nat}
  (ar: !arena(a, la, max, used, k) >> arena(a, la, max, used, k - 1),
   p: arrx(a, l, n, la))
  : void

#pub fun{a:t@ype}
arena_destroy
  {la:agz}{max,used:nat}
  (ar: arena(a, la, max, used, 0))
  : void

(* ============================================================
   What an array holds
   ============================================================ *)

(* The cells of an array, first to last *)
#pub datasort cells =
  | cnil of ()
  | ccons of (int, cells)

(* CLEN(cs, n): cs has n cells *)
#pub dataprop CLEN(cells, int) =
  | CLEN_nil(cnil(), 0)
  | {c:int}{cs:cells}{n:nat} CLEN_cons(ccons(c, cs), n + 1) of CLEN(cs, n)

(* NTH(cs, i, v): cell i of cs is v *)
#pub dataprop NTH(cells, int, int) =
  | {c:int}{cs:cells} NTH_here(ccons(c, cs), 0, c)
  | {c,v:int}{cs:cells}{i:nat} NTH_there(ccons(c, cs), i + 1, v) of NTH(cs, i, v)

(* SETC(cs, i, v, cs2): cs2 is cs with its cell i set to v *)
#pub dataprop SETC(cells, int, int, cells) =
  | {c,v:int}{cs:cells} SETC_here(ccons(c, cs), 0, v, ccons(v, cs))
  | {c,v:int}{cs,cs2:cells}{i:nat} SETC_there(ccons(c, cs), i + 1, v, ccons(c, cs2)) of SETC(cs, i, v, cs2)

(* APPEND_SIZED(first, second, both, n): both is first and then second, first being n cells; the n is what a lemma's termination metric reads (keyword: append) *)
#pub dataprop APPEND_SIZED(cells, cells, cells, int) =
  | {second:cells} APPEND_SIZED_nil(cnil(), second, second, 0)
  | {x:int}{first,second,both:cells}{n:nat} APPEND_SIZED_cons(ccons(x, first), second, ccons(x, both), n + 1) of APPEND_SIZED(first, second, both, n)

(* APPEND(first, second, both): both is the cells first and then the cells second (keyword: append).
   Made by APPEND_nil and APPEND_cons below: a recursive proof function needs a termination metric, which an
   index-free relation does not give, so the relation holds the size of first beside it. *)
#pub dataprop APPEND(cells, cells, cells) =
  | {first,second,both:cells}{n:nat} APPEND_made(first, second, both) of APPEND_SIZED(first, second, both, n)

#pub prfun APPEND_nil {second:cells} (): APPEND(cnil(), second, second)

primplement APPEND_nil {second} () = APPEND_made(APPEND_SIZED_nil())

#pub prfun APPEND_cons {x:int}{first,second,both:cells} (APPEND(first, second, both)): APPEND(ccons(x, first), second, ccons(x, both))

primplement APPEND_cons {x}{first,second,both} (p) =
  (case+ p of APPEND_made(s) => APPEND_made(APPEND_SIZED_cons(s)))

(* CELLS_EQ(first, second): first and second are the same cells; its one constructor is the only way to have it (keyword: append) *)
#pub dataprop CELLS_EQ(cells, cells) =
  | {cs:cells} CELLS_EQ_refl(cs, cs)

(* HOLDS(buffer, chunk): the borrowed buffer's cells begin with the chunk, the rest being whatever follows (keyword: append) *)
#pub dataprop HOLDS(cells, cells) =
  | {buffer,chunk,rest:cells} HOLDS_mk(buffer, chunk) of APPEND(chunk, rest, buffer)

(* ============================================================
   What the cells of an array are, proved
   ============================================================ *)

(* Setting a cell leaves the number of cells *)
#pub prfun setc_len {cs,cs2:cells}{i:nat}{v:int}{n:nat} (SETC(cs, i, v, cs2), CLEN(cs, n)): CLEN(cs2, n)

prfun _setc_len {cs,cs2:cells}{i:nat}{v:int}{n:nat} .<n>. (s: SETC(cs, i, v, cs2), l: CLEN(cs, n)): CLEN(cs2, n) =
  case+ s of
  | SETC_here() => (case+ l of CLEN_cons(l1) => CLEN_cons(l1))
  | SETC_there(s1) => (case+ l of CLEN_cons(l1) => CLEN_cons(_setc_len(s1, l1)))

primplement setc_len {cs,cs2}{i}{v}{n} (s, l) = _setc_len(s, l)

(* The cell that was set is the value *)
#pub prfun setc_nth_same {cs,cs2:cells}{i:nat}{v:int} (SETC(cs, i, v, cs2)): NTH(cs2, i, v)

prfun _setc_nth_same {cs,cs2:cells}{i:nat}{v:int} .<i>. (s: SETC(cs, i, v, cs2)): NTH(cs2, i, v) =
  case+ s of
  | SETC_here() => NTH_here()
  | SETC_there(s1) => NTH_there(_setc_nth_same(s1))

primplement setc_nth_same {cs,cs2}{i}{v} (s) = _setc_nth_same(s)

(* The others are as they were *)
#pub prfun setc_nth_other {cs,cs2:cells}{i,j:nat | i != j}{v,w:int} (SETC(cs, i, v, cs2), NTH(cs, j, w)): NTH(cs2, j, w)

prfun _setc_nth_other {cs,cs2:cells}{i,j:nat | i != j}{v,w:int} .<i>. (s: SETC(cs, i, v, cs2), p: NTH(cs, j, w)): NTH(cs2, j, w) =
  case+ s of
  | SETC_here() => (case+ p of NTH_there(p1) => NTH_there(p1))
  | SETC_there(s1) =>
    (case+ p of
     | NTH_here() => NTH_here()
     | NTH_there(p1) => NTH_there(_setc_nth_other(s1, p1)))

primplement setc_nth_other {cs,cs2}{i,j}{v,w} (s, p) = _setc_nth_other(s, p)

(* A cell is within the cells *)
#pub prfun nth_in_len {cs:cells}{i:nat}{v:int}{n:nat} (NTH(cs, i, v), CLEN(cs, n)): [i < n] void

prfun _nth_in_len {cs:cells}{i:nat}{v:int}{n:nat} .<i>. (p: NTH(cs, i, v), l: CLEN(cs, n)): [i < n] void =
  case+ p of
  | NTH_here() => (case+ l of CLEN_cons(_) => ())
  | NTH_there(p1) => (case+ l of CLEN_cons(l1) => _nth_in_len(p1, l1))

primplement nth_in_len {cs}{i}{v}{n} (p, l) = _nth_in_len(p, l)

(* A cell has one value *)
#pub prfun nth_functional {cs:cells}{i:nat}{v,w:int} (NTH(cs, i, v), NTH(cs, i, w)): [v == w] void

prfun _nth_functional {cs:cells}{i:nat}{v,w:int} .<i>. (p: NTH(cs, i, v), q: NTH(cs, i, w)): [v == w] void =
  case+ p of
  | NTH_here() => (case+ q of NTH_here() => ())
  | NTH_there(p1) => (case+ q of NTH_there(q1) => _nth_functional(p1, q1))

primplement nth_functional {cs}{i}{v,w} (p, q) = _nth_functional(p, q)

(* The cells first and second have one concatenation (keyword: append) *)
#pub prfun append_functional {first,second,both,other:cells} (APPEND(first, second, both), APPEND(first, second, other)): CELLS_EQ(both, other)

prfun _append_sized_functional {first,second,both,other:cells}{n,m:nat} .<n>.
  (p: APPEND_SIZED(first, second, both, n), q: APPEND_SIZED(first, second, other, m)): CELLS_EQ(both, other) =
  case+ p of
  | APPEND_SIZED_nil() => (case+ q of APPEND_SIZED_nil() => CELLS_EQ_refl())
  | APPEND_SIZED_cons(p1) =>
    (case+ q of
     | APPEND_SIZED_cons(q1) =>
       (case+ _append_sized_functional(p1, q1) of CELLS_EQ_refl() => CELLS_EQ_refl()))

prfn _append_functional {first,second,both,other:cells} (p: APPEND(first, second, both), q: APPEND(first, second, other)): CELLS_EQ(both, other) =
  case+ p of APPEND_made(ps) => (case+ q of APPEND_made(qs) => _append_sized_functional(ps, qs))

primplement append_functional {first,second,both,other} (p, q) = _append_functional(p, q)

(* ============================================================
   Cells that are ints, with a bound (bats-lang/array#49)
   ============================================================ *)

(* ALLIN(cs, lo, hi): every cell of cs is at least lo and at most hi *)
#pub dataprop ALLIN(cells, int, int) =
  | {lo,hi:int} ALLIN_nil(cnil(), lo, hi)
  | {c,lo,hi:int | lo <= c; c <= hi}{cs:cells} ALLIN_cons(ccons(c, cs), lo, hi) of ALLIN(cs, lo, hi)

(* ZEROS(cs, n): cs is n cells, each 0 (what a zeroed allocation holds) *)
#pub dataprop ZEROS(cells, int) =
  | ZEROS_nil(cnil(), 0)
  | {cs:cells}{n:nat} ZEROS_cons(ccons(0, cs), n + 1) of ZEROS(cs, n)

(* A cell of cells that are all within the bound is within it *)
#pub prfun allin_nth {cs:cells}{lo,hi:int}{i:nat}{v:int} (ALLIN(cs, lo, hi), NTH(cs, i, v)): [lo <= v; v <= hi] void

prfun _allin_nth {cs:cells}{lo,hi:int}{i:nat}{v:int} .<i>. (a: ALLIN(cs, lo, hi), p: NTH(cs, i, v)): [lo <= v; v <= hi] void =
  case+ p of
  | NTH_here() => (case+ a of ALLIN_cons(_) => ())
  | NTH_there(p1) => (case+ a of ALLIN_cons(a1) => _allin_nth(a1, p1))

primplement allin_nth {cs}{lo,hi}{i}{v} (a, p) = _allin_nth(a, p)

(* Setting a cell to a value within the bound keeps every cell within it *)
#pub prfun allin_setc {cs,cs2:cells}{lo,hi:int}{i:nat}{v:int | lo <= v; v <= hi}
  (ALLIN(cs, lo, hi), SETC(cs, i, v, cs2)): ALLIN(cs2, lo, hi)

prfun _allin_setc {cs,cs2:cells}{lo,hi:int}{i:nat}{v:int | lo <= v; v <= hi} .<i>.
  (a: ALLIN(cs, lo, hi), s: SETC(cs, i, v, cs2)): ALLIN(cs2, lo, hi) =
  case+ s of
  | SETC_here() => (case+ a of ALLIN_cons(a1) => ALLIN_cons(a1))
  | SETC_there(s1) => (case+ a of ALLIN_cons(a1) => ALLIN_cons(_allin_setc(a1, s1)))

primplement allin_setc {cs,cs2}{lo,hi}{i}{v} (a, s) = _allin_setc(a, s)

(* A bound is kept by a wider one *)
#pub prfun allin_widen {cs:cells}{lo,hi,lo2,hi2:int | lo2 <= lo; hi <= hi2}{n:nat}
  (ALLIN(cs, lo, hi), CLEN(cs, n)): ALLIN(cs, lo2, hi2)

prfun _allin_widen {cs:cells}{lo,hi,lo2,hi2:int | lo2 <= lo; hi <= hi2}{n:nat} .<n>.
  (a: ALLIN(cs, lo, hi), l: CLEN(cs, n)): ALLIN(cs, lo2, hi2) =
  case+ l of
  | CLEN_nil() => ALLIN_nil()
  | CLEN_cons(l1) => (case+ a of ALLIN_cons(a1) => ALLIN_cons(_allin_widen(a1, l1)))

primplement allin_widen {cs}{lo,hi,lo2,hi2}{n} (a, l) = _allin_widen(a, l)

(* Cells that are all 0 are within any bound that holds 0 *)
#pub prfun allin_zeros {cs:cells}{lo,hi:int | lo <= 0; 0 <= hi}{n:nat} (ZEROS(cs, n)): ALLIN(cs, lo, hi)

prfun _allin_zeros {cs:cells}{lo,hi:int | lo <= 0; 0 <= hi}{n:nat} .<n>. (z: ZEROS(cs, n)): ALLIN(cs, lo, hi) =
  case+ z of
  | ZEROS_nil() => ALLIN_nil()
  | ZEROS_cons(z1) => ALLIN_cons(_allin_zeros(z1))

primplement allin_zeros {cs}{lo,hi}{n} (z) = _allin_zeros(z)

(* A cell of cells that are all 0 is 0 *)
#pub prfun zeros_nth {cs:cells}{i:nat}{v:int}{n:nat} (ZEROS(cs, n), NTH(cs, i, v)): [v == 0] void

prfun _zeros_nth {cs:cells}{i:nat}{v:int}{n:nat} .<i>. (z: ZEROS(cs, n), p: NTH(cs, i, v)): [v == 0] void =
  case+ p of
  | NTH_here() => (case+ z of ZEROS_cons(_) => ())
  | NTH_there(p1) => (case+ z of ZEROS_cons(z1) => _zeros_nth(z1, p1))

primplement zeros_nth {cs}{i}{v}{n} (z, p) = _zeros_nth(z, p)

(* Zeroed cells are as many as their number says *)
#pub prfun zeros_len {cs:cells}{n:nat} (ZEROS(cs, n)): CLEN(cs, n)

prfun _zeros_len {cs:cells}{n:nat} .<n>. (z: ZEROS(cs, n)): CLEN(cs, n) =
  case+ z of
  | ZEROS_nil() => CLEN_nil()
  | ZEROS_cons(z1) => CLEN_cons(_zeros_len(z1))

primplement zeros_len {cs}{n} (z) = _zeros_len(z)

(* ============================================================
   The array
   ============================================================ *)

(* n bytes at l holding the cells cs *)
#pub absvtype barr(l:addr, n:int, cs:cells) = ptr


(* n bytes, all zero, which the types know nothing more of *)
#pub fun barr_alloc {n:pos | n <= 1048576} (n: int n): [l:agz][cs:cells] (CLEN(cs, n) | barr(l, n, cs))

#pub fun barr_free {l:agz}{n:nat}{cs:cells} (a: barr(l, n, cs)): void

(* Cell i, with the proof that it is cell i of the cells *)
#pub fun barr_get {l:agz}{n,i:nat | i < n}{cs:cells} (a: !barr(l, n, cs), i: int i)
  : [v:int | 0 <= v; v < 256] (NTH(cs, i, v) | int v)

(* Cells i to i + 3, the bytes of a big-endian word most significant first, with the proof of each *)
#pub fun barr_get_be32 {l:agz}{n,i:nat | i + 3 < n}{cs:cells} (a: !barr(l, n, cs), i: int i)
  : [b0,b1,b2,b3:int | 0 <= b0; b0 < 256; 0 <= b1; b1 < 256; 0 <= b2; b2 < 256; 0 <= b3; b3 < 256]
    (NTH(cs, i, b0), NTH(cs, i + 1, b1), NTH(cs, i + 2, b2), NTH(cs, i + 3, b3)
    | @(int b0, int b1, int b2, int b3))

(* Cell i set to v: the cells that are left, with the proof that they are *)
#pub fun barr_set {l:agz}{n,i:nat | i < n}{cs:cells}{v:int | 0 <= v; v < 256} (a: barr(l, n, cs), i: int i, v: int v)
  : [cs2:cells] (SETC(cs, i, v, cs2) | barr(l, n, cs2))

(* The same three accessors as templates with no template arguments
   (bats-lang/sha256#59): a dependent instantiates a template in its own
   translation unit, so the C compiler inlines the read or the write into
   the dependent's loop, which a call of the functions above (external
   symbols compiled alone) cannot be. Same types, same bodies: barr_get,
   barr_get_be32 and barr_set are these. Use as barr_get_inline(a, i). *)
#pub fun{} barr_get_inline {l:agz}{n,i:nat | i < n}{cs:cells} (a: !barr(l, n, cs), i: int i)
  : [v:int | 0 <= v; v < 256] (NTH(cs, i, v) | int v)

#pub fun{} barr_get_be32_inline {l:agz}{n,i:nat | i + 3 < n}{cs:cells} (a: !barr(l, n, cs), i: int i)
  : [b0,b1,b2,b3:int | 0 <= b0; b0 < 256; 0 <= b1; b1 < 256; 0 <= b2; b2 < 256; 0 <= b3; b3 < 256]
    (NTH(cs, i, b0), NTH(cs, i + 1, b1), NTH(cs, i + 2, b2), NTH(cs, i + 3, b3)
    | @(int b0, int b1, int b2, int b3))

#pub fun{} barr_set_inline {l:agz}{n,i:nat | i < n}{cs:cells}{v:int | 0 <= v; v < 256} (a: barr(l, n, cs), i: int i, v: int v)
  : [cs2:cells] (SETC(cs, i, v, cs2) | barr(l, n, cs2))

(* The array that alloc gives, taken to hold cells nothing is known of; it
   is not an array of alloc any more *)
#pub fun barr_of_arr {l:agz}{n:nat} (a: arr(byte, l, n)): [cs:cells] (CLEN(cs, n) | barr(l, n, cs))

(* The array without its cells, to be written by what knows nothing of them *)
#pub fun barr_to_arr {l:agz}{n:nat}{cs:cells} (a: barr(l, n, cs)): arr(byte, l, n)

(* A piece of an arena (or any arrx) lent as a barr. The lend keeps the
   owner: barr_of_arrx consumes the piece and gives the barr and the proof
   arrx_lent(l, n, o) that the memory at l belongs to o; the proof is a
   linear view, made only here and consumed only by barr_to_arrx, which
   takes the barr back and gives the piece of o again. While it is lent the
   piece has not been returned (the arena's count k is unchanged, so
   arena_destroy cannot be called), and the proof is of this l and n, so
   the piece cannot be given back as another, or to another owner. The
   cells are as for barr_of_arr: nothing is known of them. *)
#pub absview arrx_lent(l:addr, n:int, o:addr)

#pub fun barr_of_arrx {l:agz}{n:nat}{o:addr} (a: arrx(byte, l, n, o))
  : [cs:cells] (CLEN(cs, n), arrx_lent(l, n, o) | barr(l, n, cs))

#pub fun barr_to_arrx {l:agz}{n:nat}{o:addr}{cs:cells} (pf: arrx_lent(l, n, o) | a: barr(l, n, cs))
  : arrx(byte, l, n, o)

(* Another array holding the same cells *)
#pub fun barr_copy {l:agz}{n:pos}{cs:cells} (a: !barr(l, n, cs), n: int n): [m:agz] barr(m, n, cs)

(* ============================================================
   Borrowing an array whose cells are known
   ============================================================ *)

(* The freeze / thaw / borrow protocol of arrx and borrow above, for a
   barr: the borrow is indexed by the same cells, so a read through it
   gives NTH(cs, i, v) as barr_get does, and thawing gives back the barr
   with those very cells. k borrows are out; barr_thaw needs k = 0, so
   no cell is set while a borrow is out. *)
#pub absvtype cfrozen(l:addr, n:int, k:int, cs:cells) = ptr

#pub absvtype cborrow(l:addr, n:int, cs:cells) = ptr

#pub fun barr_freeze {l:agz}{n:nat}{cs:cells} (a: barr(l, n, cs))
  : @(cfrozen(l, n, 1, cs), cborrow(l, n, cs))

#pub fun barr_thaw {l:agz}{n:nat}{cs:cells} (f: cfrozen(l, n, 0, cs)): barr(l, n, cs)

#pub fun cborrow_dup {l:agz}{n:nat}{cs:cells}{k:pos}
  (f: !cfrozen(l, n, k, cs) >> cfrozen(l, n, k+1, cs), b: !cborrow(l, n, cs))
  : cborrow(l, n, cs)

#pub fun cborrow_drop {l:agz}{n:nat}{cs:cells}{k:pos}
  (f: !cfrozen(l, n, k, cs) >> cfrozen(l, n, k-1, cs), b: cborrow(l, n, cs)): void

(* The same bytes as a plain borrow(byte, l, n), for what reads through
   that type (read, write_borrow, ...), counted like a cborrow: it is one
   more borrow out, so barr_thaw (k = 0) is refused until the view is
   given back to cborrow_view_drop. Both borrows are held at once and no
   cell is settable meanwhile. The view is indexed by l and n only, so what
   is read through it is not known (use cborrow_get for the cells' proof). *)
#pub fun cborrow_view {l:agz}{n:nat}{cs:cells}{k:pos}
  (f: !cfrozen(l, n, k, cs) >> cfrozen(l, n, k+1, cs), b: !cborrow(l, n, cs))
  : borrow(byte, l, n)

#pub fun cborrow_view_drop {l:agz}{n:nat}{cs:cells}{k:pos}
  (f: !cfrozen(l, n, k, cs) >> cfrozen(l, n, k-1, cs), b: borrow(byte, l, n)): void

(* Cell i, with the proof that it is cell i of the cells *)
#pub fun cborrow_get {l:agz}{n,i:nat | i < n}{cs:cells} (b: !cborrow(l, n, cs), i: int i)
  : [v:int | 0 <= v; v < 256] (NTH(cs, i, v) | int v)

(* ============================================================
   Int arrays that know their contents (bats-lang/array#49)
   ============================================================ *)

(* n C ints at l holding the cells cs. Element width: an int is 32 bits
   (keyword: iarr width), so a cell is within [-2147483648, 2147483647];
   the names, spans and table entries of the dependents (bats's with-env
   table: positions of a file under 65537 bytes, entry numbers under 1025)
   fit with room to spare, and a 64-bit element is not made until a
   dependent needs one. *)
#pub absvtype iarr(l:addr, n:int, cs:cells) = ptr

(* n zeroed ints: the cells are all 0, as calloc leaves them *)
#pub fun iarr_alloc {n:pos | n <= 1048576} (n: int n)
  : [l:agz][cs:cells] (CLEN(cs, n), ZEROS(cs, n) | iarr(l, n, cs))

#pub fun iarr_free {l:agz}{n:nat}{cs:cells} (a: iarr(l, n, cs)): void

(* Cell i, with the proof that it is cell i of the cells *)
#pub fun iarr_get {l:agz}{n,i:nat | i < n}{cs:cells} (a: !iarr(l, n, cs), i: int i)
  : [v:int | ~2147483648 <= v; v <= 2147483647] (NTH(cs, i, v) | int v)

(* Cell i set to v: the cells that are left, with the proof that they are *)
#pub fun iarr_set {l:agz}{n,i:nat | i < n}{cs:cells}{v:int | ~2147483648 <= v; v <= 2147483647}
  (a: iarr(l, n, cs), i: int i, v: int v)
  : [cs2:cells] (SETC(cs, i, v, cs2) | iarr(l, n, cs2))

(* Cell i of cells that are all within [lo, hi]: the value is indexed by
   the bound, so the caller needs no clamp. Not trusted: iarr_get and
   allin_nth. *)
#pub fun iarr_get_in {l:agz}{n,i:nat | i < n}{cs:cells}{lo,hi:int | ~2147483648 <= lo; hi <= 2147483647}
  (pf: ALLIN(cs, lo, hi) | a: !iarr(l, n, cs), i: int i): [v:int | lo <= v; v <= hi] int v

(* Cell i set to a value within [lo, hi]: the cells are all within it still.
   Not trusted: iarr_set and allin_setc. *)
#pub fun iarr_set_in {l:agz}{n,i:nat | i < n}{cs:cells}{lo,hi:int | ~2147483648 <= lo; hi <= 2147483647}{v:int | lo <= v; v <= hi}
  (pf: ALLIN(cs, lo, hi) | a: iarr(l, n, cs), i: int i, v: int v)
  : [cs2:cells] (ALLIN(cs2, lo, hi) | iarr(l, n, cs2))

(* ============================================================
   C runtime helpers
   ============================================================ *)

$UNSAFE begin
%{#
#ifndef _ARR_RUNTIME_DEFINED
#define _ARR_RUNTIME_DEFINED
static inline void
_arr_set_byte(void *p, int off, int v) {
  ((unsigned char *)p)[off] = (unsigned char)v;
}
static inline void
_arr_set_i32(void *p, int off, int v) {
  unsigned char *d = ((unsigned char *)p) + off;
  unsigned int u = (unsigned int)v;
  d[0] = (unsigned char)u;
  d[1] = (unsigned char)(u >> 8);
  d[2] = (unsigned char)(u >> 16);
  d[3] = (unsigned char)(u >> 24);
}
static inline void
_arr_copy_at(void *dst, int off, void *src, int len) {
  unsigned char *d = ((unsigned char *)dst) + off;
  unsigned char *s = (unsigned char *)src;
  int i;
  for (i = 0; i < len; i++) d[i] = s[i];
}
/* An arena: a zeroed region of max elements of size sz, of which used
   are handed out. Pieces are taken in order and never reused. int
   arithmetic (the wasm runtime has no size_t): max <= 2^28 (what the
   deprecated arena_create passes; arena_create_class passes at most
   ARENA_MOST_LARGE = 2^28) and sz <= 4 (byte, char, bool, int, uint, Int) keep
   max * sz and used * sz within int (2^28 * 4 = 2^30). Nothing here relies on
   the class bound. */
typedef struct { char *base; int used; int sz; } _arr_arena_t;

static inline void *
_arr_arena_create(int max, int sz) {
  _arr_arena_t *a = (_arr_arena_t *)malloc(sizeof(_arr_arena_t));
  if (!a) return (void *)0;
  a->base = (char *)calloc(max, sz);
  if (!a->base) { free(a); return (void *)0; }
  a->used = 0;
  a->sz = sz;
  return (void *)a;
}
static inline void *
_arr_arena_alloc(void *arena, int n) {
  _arr_arena_t *a = (_arr_arena_t *)arena;
  void *p = (void *)(a->base + a->used * a->sz);
  a->used += n;
  return p;
}
static inline void
_arr_arena_destroy(void *arena) {
  _arr_arena_t *a = (_arr_arena_t *)arena;
  free(a->base);
  free((void *)a);
}
#endif /* _ARR_RUNTIME_DEFINED */
%}
end

(* ============================================================
   Implementation -- main local block (trusted unsafe core)
   ============================================================ *)

local

$UNSAFE begin
  assume arrx(a, l, n, o) = ptr l
  assume barr(l, n, cs) = ptr l
  assume frozenx(a, l, n, k, o) = ptr l
  assume arena(a, l, max, used, k) = ptr l
  assume borrow(a, l, n) = ptr l
  assume cfrozen(l, n, k, cs) = ptr l
  assume cborrow(l, n, cs) = ptr l
  assume iarr(l, n, cs) = ptr l
  assume arrx_lent(l, n, o) = unit_v
  assume text(n) = ptr
  assume text_builder(n, i) = ptr
end

in

fn _proven_int2byte{i:nat | i < 256}(i: int i): byte =
  $UNSAFE begin $UNSAFE.cast{byte}(i) end

$UNSAFE begin extern fun _malloc_bytes (n: int): [l:agz] ptr l = "mac#malloc" end

(* -- Allocate / free -- *)

$UNSAFE begin extern fun _calloc (n: int, size: size_t): [l:agz] ptr l = "mac#calloc" end

(* n zeroed elements of a. calloc does the multiplication, so the
   template needs no arithmetic instance from the caller's prelude. *)
fn{a:t@ype} _alloc_zeroed {n:pos} (n: int n): [l:agz] ptr l =
  _calloc(n, sizeof<a>)

implement alloc<byte>(n) = _alloc_zeroed<byte>(n)
implement alloc<char>(n) = _alloc_zeroed<char>(n)
implement alloc<bool>(n) = _alloc_zeroed<bool>(n)
implement alloc<int>(n) = _alloc_zeroed<int>(n)
implement alloc<uint>(n) = _alloc_zeroed<uint>(n)
implement alloc<Int>(n) = _alloc_zeroed<Int>(n)

$UNSAFE begin extern fun _calloc_maybe (n: int, size: size_t): [l:addr] ptr l = "mac#calloc" end

(* calloc answers NULL when the memory cannot be had: that is alloc_none. *)
fn{a:t@ype} _alloc_checked_zeroed {n:pos} (n: int n): alloc_made(a, n) = let
  val p = _calloc_maybe(n, sizeof<a>)
in
  if ptr_isnot_null(p) then alloc_some(p)
  else alloc_none()
end

implement alloc_checked<byte>(n) = _alloc_checked_zeroed<byte>(n)
implement alloc_checked<char>(n) = _alloc_checked_zeroed<char>(n)
implement alloc_checked<bool>(n) = _alloc_checked_zeroed<bool>(n)
implement alloc_checked<int>(n) = _alloc_checked_zeroed<int>(n)
implement alloc_checked<uint>(n) = _alloc_checked_zeroed<uint>(n)
implement alloc_checked<Int>(n) = _alloc_checked_zeroed<Int>(n)

implement{a}
free{l}{n}(arr) =
  $UNSAFE begin $extfcall(void, "free", arr) end

(* -- Byte arrays that know their contents -- *)

implement barr_alloc {n} (n) =
  $UNSAFE begin
    $UNSAFE.castvwtp0{[l:agz][cs:cells] (CLEN(cs, n) | barr(l, n, cs))}(_calloc(n, sizeof<byte>))
  end

implement barr_free {l}{n}{cs} (a) =
  $UNSAFE begin $extfcall(void, "free", a) end

implement{} barr_get_inline {l}{n,i}{cs} (a, i) =
  $UNSAFE begin
    $UNSAFE.cast{[v:int | 0 <= v; v < 256] (NTH(cs, i, v) | int v)}(byte2int0($UNSAFE.ptr0_get<byte>(ptr_add<byte>(a, i))))
  end

implement barr_get {l}{n,i}{cs} (a, i) = barr_get_inline{l}{n,i}{cs}(a, i)

(* Not trusted: four barr_get *)
implement{} barr_get_be32_inline {l}{n,i}{cs} (a, i) = let
  val (p0 | b0) = barr_get_inline{l}{n,i}{cs}(a, i)
  val (p1 | b1) = barr_get_inline{l}{n,i+1}{cs}(a, i + 1)
  val (p2 | b2) = barr_get_inline{l}{n,i+2}{cs}(a, i + 2)
  val (p3 | b3) = barr_get_inline{l}{n,i+3}{cs}(a, i + 3)
in (p0, p1, p2, p3 | @(b0, b1, b2, b3)) end

implement barr_get_be32 {l}{n,i}{cs} (a, i) = barr_get_be32_inline{l}{n,i}{cs}(a, i)

implement{} barr_set_inline {l}{n,i}{cs}{v} (a, i, v) = let
  val () = $UNSAFE begin $UNSAFE.ptr0_set<byte>(ptr_add<byte>(a, i), $UNSAFE.cast{byte}(v)) end
in
  $UNSAFE begin $UNSAFE.castvwtp0{[cs2:cells] (SETC(cs, i, v, cs2) | barr(l, n, cs2))}(a) end
end

implement barr_set {l}{n,i}{cs}{v} (a, i, v) = barr_set_inline{l}{n,i}{cs}{v}(a, i, v)

implement barr_of_arr {l}{n} (a) =
  $UNSAFE begin $UNSAFE.castvwtp0{[cs:cells] (CLEN(cs, n) | barr(l, n, cs))}(a) end

implement barr_to_arr {l}{n}{cs} (a) =
  $UNSAFE begin $UNSAFE.castvwtp0{arr(byte, l, n)}(a) end

implement barr_of_arrx {l}{n}{o} (a) =
  $UNSAFE begin $UNSAFE.castvwtp0{[cs:cells] (CLEN(cs, n), arrx_lent(l, n, o) | barr(l, n, cs))}(a) end

implement barr_to_arrx {l}{n}{o}{cs} (pf | a) = let
  prval unit_v() = pf
in
  $UNSAFE begin $UNSAFE.castvwtp0{arrx(byte, l, n, o)}(a) end
end

implement barr_copy {l}{n}{cs} (a, n) = let
  val copy = $UNSAFE begin _calloc(n, sizeof<byte>) end
  fun go {i:nat | i <= n} .<n - i>. (i: int i): void =
    if i >= n then ()
    else let
      val () = $UNSAFE begin
        $UNSAFE.ptr0_set<byte>(ptr_add<byte>(copy, i), $UNSAFE.ptr0_get<byte>(ptr_add<byte>(a, i)))
      end
    in go(i + 1) end
  val () = go(0)
in
  $UNSAFE begin $UNSAFE.castvwtp0{[m:agz] barr(m, n, cs)}(copy) end
end

implement barr_freeze {l}{n}{cs} (a) = @(a, a)

implement barr_thaw {l}{n}{cs} (f) = f

implement cborrow_dup {l}{n}{cs}{k} (f, b) = b

implement cborrow_drop {l}{n}{cs}{k} (f, b) = ()

implement cborrow_view {l}{n}{cs}{k} (f, b) = b

implement cborrow_view_drop {l}{n}{cs}{k} (f, b) = ()

implement cborrow_get {l}{n,i}{cs} (b, i) =
  $UNSAFE begin
    $UNSAFE.cast{[v:int | 0 <= v; v < 256] (NTH(cs, i, v) | int v)}(byte2int0($UNSAFE.ptr0_get<byte>(ptr_add<byte>(b, i))))
  end

(* -- Int arrays that know their contents -- *)

implement iarr_alloc {n} (n) =
  $UNSAFE begin
    $UNSAFE.castvwtp0{[l:agz][cs:cells] (CLEN(cs, n), ZEROS(cs, n) | iarr(l, n, cs))}(_calloc(n, sizeof<int>))
  end

implement iarr_free {l}{n}{cs} (a) =
  $UNSAFE begin $extfcall(void, "free", a) end

implement iarr_get {l}{n,i}{cs} (a, i) =
  $UNSAFE begin
    $UNSAFE.cast{[v:int | ~2147483648 <= v; v <= 2147483647] (NTH(cs, i, v) | int v)}($UNSAFE.ptr0_get<int>(ptr_add<int>(a, i)))
  end

implement iarr_set {l}{n,i}{cs}{v} (a, i, v) = let
  val () = $UNSAFE begin $UNSAFE.ptr0_set<int>(ptr_add<int>(a, i), v) end
in
  $UNSAFE begin $UNSAFE.castvwtp0{[cs2:cells] (SETC(cs, i, v, cs2) | iarr(l, n, cs2))}(a) end
end

(* Not trusted: iarr_get with the bound the proof gives *)
implement iarr_get_in {l}{n,i}{cs}{lo,hi} (pf | a, i) = let
  val (p | v) = iarr_get{l}{n,i}{cs}(a, i)
  prval () = allin_nth(pf, p)
in v end

(* Not trusted: iarr_set with the proof kept *)
implement iarr_set_in {l}{n,i}{cs}{lo,hi}{v} (pf | a, i, v) = let
  val (s | a2) = iarr_set{l}{n,i}{cs}{v}(a, i, v)
  prval pf2 = allin_setc(pf, s)
in (pf2 | a2) end

(* -- Element access -- *)

implement{a}
get{l}{o}{n,i}(arr, i) =
  $UNSAFE begin $UNSAFE.ptr0_get<a>(ptr_add<a>(arr, i)) end

implement{a}
set{l}{o}{n,i}(arr, i, v) =
  $UNSAFE begin $UNSAFE.ptr0_set<a>(ptr_add<a>(arr, i), v) end

(* -- Freeze / thaw -- *)

implement{a}
freeze{l}{o}{n}(arr) = @(arr, arr)

implement{a}
thaw{l}{o}{n}(f) = f

implement{a}
dup{l}{o}{n}{k}(f, b) = b

implement{a}
drop{l}{o}{n}{k}(f, b) = ()

(* -- Read from borrow -- *)

implement{a}
read{l}{n,i}(b, i) =
  $UNSAFE begin $UNSAFE.ptr0_get<a>(ptr_add<a>(b, i)) end

(* -- Borrow split / join -- *)

implement{a}
borrow_split{l}{o}{n,m}{k}(f, b, m) = let
  val tail = $UNSAFE begin $UNSAFE.cast{ptr(l+m)}(ptr_add<a>(b, m)) end
in
  @(b, tail)
end

implement{a}
borrow_join{l}{o}{n,m}{k}(f, left, right) = left

(* -- Borrow at -- *)

implement{a}
borrow_at{l}{o}{n}{i}{k}(f, b, i) =
  $UNSAFE begin $UNSAFE.cast{ptr(l+i)}(ptr_add<a>(b, i)) end

implement{a}
drop_borrow_at{l}{o}{n}{i}{k}(f, b) = ()

(* -- Text -- *)

implement
text_build{n}(n) = _malloc_bytes(n)

implement
text_putc{c}{n}{i}(b, i, c) = let
  val () = $UNSAFE begin $UNSAFE.ptr0_set<byte>(ptr_add<byte>(b, i), _proven_int2byte(c)) end
in b end

implement
text_done{n}(b) = b

implement
text_lit{n}(s) =
  $UNSAFE begin $UNSAFE.cast{text(n)}(string2ptr(s)) end

implement
text_get{n,i}(t, i) =
  $UNSAFE begin $UNSAFE.ptr0_get<byte>(ptr_add<byte>(t, i)) end

implement
text_from_bytes{lb}{n}(src, len) = let
  fun loop {i:nat | i <= n} .<n - i>.
    (src: ptr, i: int i, len: int n): bool =
    if i >= len then true
    else let
      val b = byte2int0($UNSAFE begin $UNSAFE.ptr0_get<byte>(ptr_add<byte>(src, i)) end)
    in
      if (b >= 97 andalso b <= 122)
         orelse (b >= 65 andalso b <= 90)
         orelse (b >= 48 andalso b <= 57)
         orelse b = 45
      then loop(src, i + 1, len)
      else false
    end
  val all_safe = loop(src, 0, len)
in
  if all_safe then let
    val p = _malloc_bytes(len)
    val () = $UNSAFE begin $extfcall(void, "memcpy", p, src, len) end
    val t = $UNSAFE begin $UNSAFE.cast{text(n)}(p) end
  in text_ok(t) end
  else text_fail()
end

implement
int2byte{i}(i) = _proven_int2byte(i)

(* -- Write operations -- *)

implement
write_byte{l}{o}{n}{i}{v}(arr, i, v) =
  $UNSAFE begin $extfcall(void, "_arr_set_byte", arr, i, v) end

implement
write_i32{l}{o}{n}{i}(arr, i, v) =
  $UNSAFE begin $extfcall(void, "_arr_set_i32", arr, i, v) end

implement
write_borrow{ld}{o}{ls}{m}{n}{off}(dst, off_val, src, len) =
  $UNSAFE begin $extfcall(void, "_arr_copy_at", dst, off_val, src, len) end

implement
write_text{l}{o}{m}{n}{off}(dst, off_val, src, len) =
  $UNSAFE begin $extfcall(void, "_arr_copy_at", dst, off_val, src, len) end

implement
write_u16le{l}{o}{n}{i}{v}(arr, i, v) = let
  val v0 : int = v
  val () = $UNSAFE begin $extfcall(void, "_arr_set_byte", arr, i, v0) end
  val () = $UNSAFE begin $extfcall(void, "_arr_set_byte", arr, i + 1, v0 / 256) end
in () end

(* -- Arena -- *)

$UNSAFE begin
extern fun _arena_create_impl
  (max: int, sz: int): [l:addr] ptr l = "mac#_arr_arena_create"
extern fun _arena_alloc_impl
  (arena: ptr, n: int): [l:agz] ptr l = "mac#_arr_arena_alloc"
extern fun _arena_destroy_impl
  (arena: ptr): void = "mac#_arr_arena_destroy"
end

(* Every class is positive and at most ARENA_MOST; private, used only by
   arena_create_class below (proof, no run-time content). *)
prfn _arena_class_bounds {max:int} (class: ARENA_CLASS(max)): [0 < max; max <= ARENA_MOST] void =
  case+ class of
  | Arena64KiB() => ()
  | Arena256KiB() => ()
  | Arena1MiB() => ()
  | Arena4MiB() => ()
  | Arena16MiB() => ()

(* The same for ARENA_CLASS_LARGE and ARENA_MOST_LARGE (arena-large) *)
prfn _arena_class_large_bounds {max:int} (class: ARENA_CLASS_LARGE(max)): [0 < max; max <= ARENA_MOST_LARGE] void =
  case+ class of
  | ArenaLarge64KiB() => ()
  | ArenaLarge256KiB() => ()
  | ArenaLarge1MiB() => ()
  | ArenaLarge4MiB() => ()
  | ArenaLarge16MiB() => ()
  | ArenaLarge64MiB() => ()
  | ArenaLarge256MiB() => ()

implement arena_class_of (n) =
  if n <= 65536 then arena_fits(Arena64KiB() | 65536)
  else if n <= 262144 then arena_fits(Arena256KiB() | 262144)
  else if n <= 1048576 then arena_fits(Arena1MiB() | 1048576)
  else if n <= 4194304 then arena_fits(Arena4MiB() | 4194304)
  else if n <= 16777216 then arena_fits(Arena16MiB() | 16777216)
  else arena_too_large()

implement arena_class_of_large (n) =
  if n <= 65536 then arena_fits_large(ArenaLarge64KiB() | 65536)
  else if n <= 262144 then arena_fits_large(ArenaLarge256KiB() | 262144)
  else if n <= 1048576 then arena_fits_large(ArenaLarge1MiB() | 1048576)
  else if n <= 4194304 then arena_fits_large(ArenaLarge4MiB() | 4194304)
  else if n <= 16777216 then arena_fits_large(ArenaLarge16MiB() | 16777216)
  else if n <= 67108864 then arena_fits_large(ArenaLarge64MiB() | 67108864)
  else if n <= 268435456 then arena_fits_large(ArenaLarge256MiB() | 268435456)
  else arena_too_large_large()

fn{a:t@ype} _arena_create_zeroed {max:pos} (max: int max): arena_made(a, max) = let
  val p = _arena_create_impl(max, sz2i(sizeof<a>))
in
  if ptr_isnot_null(p) then arena_some(p)
  else arena_none()
end

implement arena_create_class<byte>(class | max) = let
  prval () = _arena_class_bounds(class) in _arena_create_zeroed<byte>(max) end
implement arena_create_class<char>(class | max) = let
  prval () = _arena_class_bounds(class) in _arena_create_zeroed<char>(max) end
implement arena_create_class<bool>(class | max) = let
  prval () = _arena_class_bounds(class) in _arena_create_zeroed<bool>(max) end
implement arena_create_class<int>(class | max) = let
  prval () = _arena_class_bounds(class) in _arena_create_zeroed<int>(max) end
implement arena_create_class<uint>(class | max) = let
  prval () = _arena_class_bounds(class) in _arena_create_zeroed<uint>(max) end
implement arena_create_class<Int>(class | max) = let
  prval () = _arena_class_bounds(class) in _arena_create_zeroed<Int>(max) end

implement arena_create_class_large<byte>(class | max) = let
  prval () = _arena_class_large_bounds(class) in _arena_create_zeroed<byte>(max) end
implement arena_create_class_large<char>(class | max) = let
  prval () = _arena_class_large_bounds(class) in _arena_create_zeroed<char>(max) end
implement arena_create_class_large<bool>(class | max) = let
  prval () = _arena_class_large_bounds(class) in _arena_create_zeroed<bool>(max) end
implement arena_create_class_large<int>(class | max) = let
  prval () = _arena_class_large_bounds(class) in _arena_create_zeroed<int>(max) end
implement arena_create_class_large<uint>(class | max) = let
  prval () = _arena_class_large_bounds(class) in _arena_create_zeroed<uint>(max) end
implement arena_create_class_large<Int>(class | max) = let
  prval () = _arena_class_large_bounds(class) in _arena_create_zeroed<Int>(max) end

(* Deprecated form (arena class, array#67) *)
implement arena_create<byte>(max) = _arena_create_zeroed<byte>(max)
implement arena_create<char>(max) = _arena_create_zeroed<char>(max)
implement arena_create<bool>(max) = _arena_create_zeroed<bool>(max)
implement arena_create<int>(max) = _arena_create_zeroed<int>(max)
implement arena_create<uint>(max) = _arena_create_zeroed<uint>(max)
implement arena_create<Int>(max) = _arena_create_zeroed<Int>(max)

implement{a}
arena_alloc{la}{max,used,k}{n}(ar, n) = _arena_alloc_impl(ar, n)

implement{a}
arena_return{la}{max,used}{k}{l}{n}(ar, p) = ()

implement{a}
arena_destroy{la}{max,used}(ar) = _arena_destroy_impl(ar)

end (* local -- main implementation block *)

(* ============================================================
   Content text -- separate local block
   ============================================================ *)

local

$UNSAFE begin
  assume content_text(l, n) = arr(byte, l, n)
  assume content_text_builder(l, n, i) = arr(byte, l, n)
end

in

implement
content_text_build{n}(n) = alloc<byte>(n)

implement
content_text_putc{c}{l}{n}{i}(b, i, c) = let
  val () = set<byte>(b, i, int2byte(c))
in b end

implement
content_text_done{l}{n}(b) = b

implement
content_text_get{l}{n,i}(t, i) =
  get<byte>(t, i)

implement
content_text_free{l}{n}(t) =
  free<byte>(t)

implement
text_to_content{n}(t, len) = let
  val ar = alloc<byte>(len)
  val () = write_text(ar, 0, t, len)
in ar end

implement
write_content_text{ld}{o}{ls}{m}{n}{off}(dst, off_val, src, len) = let
  fun loop{i:nat | i <= n} .<n - i>.
    (dst: !arrx(byte, ld, m, o), src: !content_text(ls, n),
     off_val: int off, i: int i, len: int n): void =
    if i < len then let
      val b = content_text_get(src, i)
      val () = set<byte>(dst, off_val + i, b)
    in loop(dst, src, off_val, i + 1, len) end
in loop(dst, src, off_val, 0, len) end

end (* local -- content text *)
