import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# UB/control pairs: what the environment does, judged against the live activations

An external call is an environment frame (docs: calls, "External calls are environment frames");
what it does while a defined function is active counts for that function, its callees included
(docs: attributes and operand bundles, "Environment steps judged by live activations"). The pairs
pin the rules of `checkEnvStep` (`IR/Sem/Callback.lean`):
* **its writes go through every pointer it may hold** (`St.envHeld`), not only the call's arguments:
  a rooted pointer that reached it earlier, through memory or an earlier call, is judged by
  `readonly`, the `argmem` right, `captures`;
* **its reads are judged demonically**, since they are not seen: by `readnone`, the exact `noalias`
  check and the `memory(...)` rights; a read only a right `none` forbids is `unsupported` (LangRef
  gives it no consequence), after every rule the step breaks has been judged UB;
* **the location kinds no block holds** (`inaccessiblemem`, `errnomem`) and **`nosync`** are judged
  on the external call's attributes, demonically too: UB for a write a right excludes,
  `unsupported` for a read only `none` excludes, and for a write only `errnomem: write` allows.

Callbacks the external's attributes may not allow, and the allocators' results, are pinned at the
end. A pair's UB side (`X.ub.ll`) may pin an `unsupported` boundary where the rule became one.

llubi rejects an unknown external function, so only these pairs pin the rules. The write pairs judge
the write through the leaked pointer, which is none of the call's arguments, so they need an
environment that writes: `envOrc` scripts its answers (one per byte of each havoc candidate, in
block order, then one per heap block, then the action, `0` for a return), `wr v` is the answer that
writes the byte `v`.
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.Env

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-- An environment whose answers are `l`, then `0`. -/
def envOrc (l : List Nat) : Orc := { Orc.zero with env := fun i => l.getD i 0 }

/-- The run is `unsupported`, and its message contains `needle`. -/
def unsupportedWith (needle src : String) (cfg : SemCfg := {}) (o : Orc := Orc.zero) : Bool :=
  match verdict src cfg o with
  | .unsupported what => hasSub what needle
  | _ => false

/-- The byte answer that writes the data byte `v` (`Byte.ofEnv`). -/
def wr (v : Nat) : Nat := 2 * v + 1

/-! ## Writes through a pointer that reached the environment earlier -/

/-- `@G` (8 bytes) then `%a` (4 bytes) are the havoc candidates of `@ext`'s step; it writes `7` into
`%a`'s first byte. -/
def writeA : Orc := envOrc ([0, 0, 0, 0, 0, 0, 0, 0] ++ [wr 7, 0, 0, 0] ++ [0])

/-- A `readonly` parameter stored in `@G`, then an external call that writes its block; the control
stores an alias not based on it. -/
def readonlyLeak : Pair :=
  ⟨include_str "env_readonly_leak.ub.ll", include_str "env_readonly_leak.ok.ll"⟩
#guard ubWith "readonly: a store through the parameter" readonlyLeak.ub (o := writeA)
#guard verdict readonlyLeak.ok (o := writeA) == .ret 7
-- An environment that writes nothing breaks nothing.
#guard verdict readonlyLeak.ub == .ret 1

/-- The same pointer handed to an earlier external call that keeps it (`@cap`), not stored. -/
def readonlyCap : String := "
declare void @cap(ptr)
declare void @ext()
define void @f(ptr readonly %p) {
  call void @cap(ptr %p)
  call void @ext()
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}"
-- `@cap`'s step: `%a` (4 bytes), the action; `@ext`'s step: `%a`, the action. `@cap` may write
-- `inaccessiblemem`, so it may keep the pointer in its own memory, and `@ext`, which may read it,
-- may write through it (`St.envKept`, `heldExact`): the write breaks `readonly`, UB. Stored in
-- `@G`, it is UB too (`readonlyLeak`, above).
#guard ubWith "readonly: a store through the parameter" readonlyCap
  (o := envOrc [0, 0, 0, 0, 0, wr 7, 0, 0, 0, 0])
-- A keeper that may not write `inaccessiblemem` could store the pointer only where the module may
-- overwrite it, or nowhere `@ext` can load it: `unsupported`. So is a later step that may not read
-- `inaccessiblemem`.
#guard unsupportedWith "only through a pointer the environment may or may not hold"
  (readonlyCap.replace "declare void @cap(ptr)"
    "declare void @cap(ptr) memory(readwrite, inaccessiblemem: none)")
  (o := envOrc [0, 0, 0, 0, 0, wr 7, 0, 0, 0, 0])
#guard unsupportedWith "only through a pointer the environment may or may not hold"
  (readonlyCap.replace "declare void @ext()"
    "declare void @ext() memory(readwrite, inaccessiblemem: none)")
  (o := envOrc [0, 0, 0, 0, 0, wr 7, 0, 0, 0, 0])
-- A `write` right does not read: "reading the location prior to writing it results in a poison
-- value" (`LangRef c46feed:2339-2340`), so `@ext` cannot load the kept pointer back either. Under
-- `read`, it can: UB.
#guard unsupportedWith "only through a pointer the environment may or may not hold"
  (readonlyCap.replace "declare void @ext()"
    "declare void @ext() memory(readwrite, inaccessiblemem: write)")
  (o := envOrc [0, 0, 0, 0, 0, wr 7, 0, 0, 0, 0])
#guard ubWith "readonly: a store through the parameter"
  (readonlyCap.replace "declare void @ext()"
    "declare void @ext() memory(readwrite, inaccessiblemem: read)")
  (o := envOrc [0, 0, 0, 0, 0, wr 7, 0, 0, 0, 0])
-- Without the attribute, the write is the environment's right.
#guard verdict (without readonlyCap "readonly ") (o := envOrc [0, 0, 0, 0, 0, wr 7, 0, 0, 0, 0]) ==
  .ret 7
-- `@ext` also gets a second `readonly` block as its argument and writes it in the same step, after
-- `%a`: the write through the kept pointer is UB first; without it, the argument's write is.
-- `@ext`'s step: `%a`, `%b` (4 bytes each), the action.
def readonlyCapArg (writeB : Bool) : Orc :=
  envOrc ([0, 0, 0, 0, 0, wr 7, 0, 0, 0] ++ (if writeB then [wr 7] else [0]) ++ [0, 0, 0, 0])
def readonlyCap2 : String :=
  (readonlyCap.replace "declare void @ext()" "declare void @ext(ptr)").replace
    "define void @f(ptr readonly %p) {" "define void @f(ptr readonly %p, ptr readonly %q) {" |>.replace
    "  call void @ext()" "  call void @ext(ptr %q)" |>.replace
    "  %a = alloca i32" "  %a = alloca i32\n  %b = alloca i32" |>.replace
    "call void @f(ptr %a)" "call void @f(ptr %a, ptr %b)"
#guard ubWith "readonly: a store through the parameter" readonlyCap2 (o := readonlyCapArg true)
#guard ubWith "readonly: a store through the parameter" readonlyCap2 (o := readonlyCapArg false)

/-- A keeper that may not read where the pointer is: `@k` (`memory(inaccessiblemem: readwrite)`)
may not read `@G` (`LangRef c46feed:2350-2351, 2363-2366`), so it never got `%p` to keep
(`StG.envMayLoad`), and `@ext` finds `@G` null. LLVM reads the declaration the same way:
`opt -passes=dse` deletes the store to `@G` before the `nounwind` `@k`. Each step's candidates:
`@G` (8 bytes), `%a` (4 bytes), then the action; `@ext` writes `7` into `%a`. -/
def keepUnread : String := "
@G = global ptr null
declare void @k() nounwind memory(inaccessiblemem: readwrite)
declare void @ext()
define void @f(ptr readonly %p) {
  store ptr %p, ptr @G
  call void @k()
  store ptr null, ptr @G
  call void @ext()
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}"
def keepUnreadOrc : Orc := envOrc (List.replicate 13 0 ++ List.replicate 8 0 ++ [wr 7, 0, 0, 0, 0])
#guard unsupportedWith "only through a pointer the environment may or may not hold" keepUnread
  (o := keepUnreadOrc)
-- A keeper that may read `@G` gets `%p` and keeps it: UB.
#guard ubWith "readonly: a store through the parameter"
  (keepUnread.replace "memory(inaccessiblemem: readwrite)" "memory(read, inaccessiblemem: readwrite)")
  (o := keepUnreadOrc)
-- Nor does a step that may not read `@G` surely hold the pointer stored there (`heldExact`): under
-- `memory(write)` a read before a write gives poison. `readonlyLeak` is its control (UB).
#guard unsupportedWith "only through a pointer the environment may or may not hold"
  (readonlyLeak.ub.replace "declare void @ext()" "declare void @ext() memory(write)") (o := writeA)

/-- `@f` stores its `readonly` parameter in a slot of its own and hands the slot to `@ext`, declared
by `decl`. `@ext` may get `%p` only by reading the slot through its argument (`argmem`): the slot
has not escaped before the call, so `other` does not reach it (`StG.envMayLoad`). Each step's
candidates: `%a` (4 bytes), the slot (8 bytes), then the action; `slotA` writes `7` into `%a`. -/
def slotPass (decl : String) : String := s!"
{decl}
define void @f(ptr readonly %p) \{
  %slot = alloca ptr
  store ptr %p, ptr %slot
  call void @ext(ptr %slot)
  ret void
}
define i32 @main() \{
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}"
def slotA : Orc := envOrc ([wr 7, 0, 0, 0] ++ List.replicate 8 0 ++ [0])
-- A `writeonly` parameter does not read (`LangRef c46feed:1833-1841`), nor does a `readnone` one
-- (`:1820-1823`), nor `argmem: none`: `@ext` never got `%p`, `unsupported`. `opt -passes=dse`
-- deletes the store to the slot in all three, and keeps it for a plain parameter.
#guard unsupportedWith "only through a pointer the environment may or may not hold"
  (slotPass "declare void @ext(ptr writeonly) memory(write, argmem: readwrite)") (o := slotA)
#guard unsupportedWith "only through a pointer the environment may or may not hold"
  (slotPass "declare void @ext(ptr readnone)") (o := slotA)
#guard unsupportedWith "only through a pointer the environment may or may not hold"
  (slotPass "declare void @ext(ptr) memory(readwrite, argmem: none)") (o := slotA)
-- A parameter that lets it read: `@ext` got `%p`, and the write breaks `readonly`: UB.
#guard ubWith "readonly: a store through the parameter"
  (slotPass "declare void @ext(ptr) memory(write, argmem: readwrite)") (o := slotA)
#guard ubWith "readonly: a store through the parameter" (slotPass "declare void @ext(ptr)")
  (o := slotA)
-- A `writeonly` parameter under the default `memory(...)`: the same, and nothing is judged at the
-- zero oracle.
#guard unsupportedWith "only through a pointer the environment may or may not hold"
  (slotPass "declare void @ext(ptr writeonly)") (o := slotA)
#guard verdict (slotPass "declare void @ext(ptr writeonly)") == .ret 1
-- With `@f`'s parameter `readnone`, the environment's reads are judged at every run: one through
-- `%p` breaks `readnone`. A step that may read the slot surely got `%p`, so some legal environment
-- reads through it: UB. One that may not read the slot may or may not hold `%p` (the escape reached
-- `%a`): `unsupported`, where until 0.3.0 the read was judged a sure one, UB on every run.
#guard unsupportedWith "only through a pointer the environment may or may not hold"
  ((slotPass "declare void @ext(ptr writeonly) memory(write, argmem: readwrite)").replace
    "ptr readonly %p" "ptr readnone %p")
#guard unsupportedWith "only through a pointer the environment may or may not hold"
  ((slotPass "declare void @ext(ptr readnone)").replace "ptr readonly %p" "ptr readnone %p")
#guard ubWith "readnone: an access through the parameter"
  ((slotPass "declare void @ext(ptr)").replace "ptr readonly %p" "ptr readnone %p")

/-- The `argmem` right (`read`) forbids a write based on `@f`'s argument, which `@cap`, an external
that may write, so may keep it, kept; the control hands the environment only a pointer not based
on it (through `@G`), which `@f`'s `other` right lets it write through. Both steps' candidates are
`@G` and `%a`; `@ext` writes. -/
def argmemLeak : Pair :=
  ⟨include_str "env_argmem_leak.ub.ll", include_str "env_argmem_leak.ok.ll"⟩
def capThenWrite : Orc := envOrc (List.replicate 13 0 ++ [0, 0, 0, 0, 0, 0, 0, 0, wr 7, 0, 0, 0, 0])
-- As for `readonlyCap`: kept in `@cap`'s own memory, so UB.
#guard ubWith "memory(...): the function writes memory it may not access" argmemLeak.ub
  (o := capThenWrite)
#guard verdict argmemLeak.ok (o := capThenWrite) == .ret 7

/-! ## Rights withdrawn after the call: `captures`

Storing a copy of a pointer whose provenance a parameter does not capture is well-defined in
isolation; the access through it after the call is the UB (`LangRef c46feed:3909-3917, 3922-3932`).
The environment is judged as legal LLVM code, so it never reads or writes through a copy whose
rights ended, held or handed back as an argument (`heldUsable`, `envCands`, `capturesRevoked`), as
for the copies it made itself (`escFrag`), and the escape does not follow it (`Ptr.revokedFor`). Until 0.3.0 such a copy was judged as soon as the
environment could load it, which made UB of modules every legal caller runs defined; LLVM's
optimiser folds the load of `%a` below across `@ext()` (`opt -O2`, `@f` kept out of line). A copy
handed back to an external as its argument is no different, and LLVM acts on it too: `opt -O2`
marks that call `tail` (`TailCallElimPass`: a pointer loaded back after a `nocapture` use is not the
`alloca`'s, `TailRecursionElimination.cpp:144-157` at `llvmorg-23.1.6`), so the callee accesses
nothing of the caller's frame (`LangRef c46feed:14193-14195`; `revokedArg` below). -/

/-- A `captures(none)` parameter stored in `@G`; after `@f` returned, an external call could load
the copy but may not use it: defined, `%a` keeps `1`. The control stores an alias not based on
it. -/
def capturesLeak : Pair :=
  ⟨include_str "env_captures_leak.ub.ll", include_str "env_captures_leak.ok.ll"⟩
#guard verdict capturesLeak.ub == .ret 1
#guard verdict capturesLeak.ok == .ret 1

/-! ## Reads, judged demonically -/

/-- A `readnone` parameter handed to an external function that may read through it; the control's
declaration says it does not (`readnone captures(none)`). -/
def readnoneArg : Pair :=
  ⟨include_str "env_readnone_arg.ub.ll", include_str "env_readnone_arg.ok.ll"⟩
#guard ubWith "readnone: an access through the parameter" readnoneArg.ub
#guard verdict readnoneArg.ok == .ret 1

/-- `memory(argmem: read)` on `@f` forbids reading `@G` (its `other` right is `none`), which the
external function `@f` calls may read; the control is `memory(read)`. LangRef gives a read under
`none` no consequence (`LangRef c46feed:2341-2344`), but LLVM 23.1.6 reads such a function as
reading nothing (docs: readings of LangRef, "Reads under a memory(...) right none"), so the read is
UB, as a write under `none` is (`read` makes one "immediate undefined behavior", `:2334-2335`). -/
def memoryRead : Pair :=
  ⟨include_str "env_memory_read.ub.ll", include_str "env_memory_read.ok.ll"⟩
#guard ubWith "memory(...): an external call may read block" memoryRead.ub
#guard verdict memoryRead.ok == .ret 0
-- The same external declared to write: its write of `@G`'s first byte (the first answer, before
-- the return) is UB under `@f`'s `none`; writing nothing, it is still a demonic read.
def memoryWrite : String :=
  memoryRead.ub.replace "memory(read, inaccessiblemem: none" "memory(readwrite, inaccessiblemem: none"
#guard ubWith "memory(...): the function writes memory it may not access" memoryWrite
  (o := envOrc [wr 1, 0, 0, 0, 0])
#guard ubWith "memory(...): an external call may read block" memoryWrite
-- A rule other than the right `none` stays UB for a read: `readnone` (above), or a `read` right
-- with a write (below, `inaccessible`).

/-- Under the exact `noalias` check (the default): the environment may read `%a` through `@G` while
`@f` runs, and `@f` modifies `%a` through its `noalias` parameter; in the control `%a` never
reaches the environment. At `SemCfg.relaxed` (the check off), the UB side is defined. -/
def noaliasRead : Pair :=
  ⟨include_str "env_noalias_read.ub.ll", include_str "env_noalias_read.ok.ll"⟩
#guard ubWith "noalias: a byte modified and accessed both through the parameter and not"
  noaliasRead.ub { noaliasExact := true }
#guard verdict noaliasRead.ok { noaliasExact := true } == .ret 2
#guard verdict noaliasRead.ub SemCfg.relaxed == .ret 2

/-! ## Location kinds no block holds, and `nosync` -/

/-- `@f` may access argument memory only; the external function it calls writes inaccessible
memory. The control lets `@f` write inaccessible memory too. -/
def inaccessible : Pair :=
  ⟨include_str "env_inaccessible.ub.ll", include_str "env_inaccessible.ok.ll"⟩
#guard ubWith "memory(...): an external call may access inaccessible memory" inaccessible.ub
#guard verdict inaccessible.ok == .ret 0
-- An external that may only read inaccessible memory, under `@f`'s `inaccessiblemem: none`: a read
-- under `none`, UB (LLVM's reading, docs: readings of LangRef, "Reads under a memory(...) right
-- none"); under `@f`'s `read`, defined.
#guard ubWith "memory(...): an external call may read inaccessible memory"
  (inaccessible.ub.replace "memory(inaccessiblemem: write)" "memory(inaccessiblemem: read)")
#guard verdict ((inaccessible.ub.replace "memory(inaccessiblemem: write)"
  "memory(inaccessiblemem: read)").replace "memory(argmem: readwrite)"
  "memory(argmem: readwrite, inaccessiblemem: read)") == .ret 0
-- Writing under `read`: UB.
#guard ubWith "memory(...): an external call may access inaccessible memory"
  (inaccessible.ub.replace "memory(argmem: readwrite)"
    "memory(argmem: readwrite, inaccessiblemem: read)")

/-- A `nosync` function calls an external function that is not `nosync`: within the fragment only
the environment can synchronize. The control's external function is `nosync`. -/
def nosync : Pair := ⟨include_str "env_nosync.ub.ll", include_str "env_nosync.ok.ll"⟩
#guard ubWith "nosync: an external call that may synchronize" nosync.ub
#guard verdict nosync.ok == .ret 0

/-! ## Built-in library functions under the live activations' `memory(...)`

A built-in's accesses to blocks are judged one by one (`checkEffect`); its accesses to the location
kinds no block holds are its `Fn.effects` (allocation state and I/O are `inaccessiblemem`), judged
against every live activation (`Libc.prelude`, `kindExcluded?`). -/

/-- `@f` (`memory(argmem: readwrite)`) calls `malloc`; the control also allows inaccessible memory,
as Clang infers for a caller of `malloc`. -/
def builtinInaccessible : Pair :=
  ⟨include_str "env_builtin_inaccessible.ub.ll", include_str "env_builtin_inaccessible.ok.ll"⟩
#guard ubWith "memory(...): @malloc accesses inaccessible memory" builtinInaccessible.ub
#guard verdict builtinInaccessible.ok == .ret 0

-- A `nosync` function calls `malloc`, `free` and `puts`, whose declarations are not `nosync`:
-- defined. A built-in runs in the program's one thread, with no other thread to synchronize with
-- (LangRef `nosync`: "If a `nosync` function does ever synchronize with another thread").
#guard verdict (include_str "env_builtin_nosync.ll") == .ret 0

/-! ## Pointers the environment produces (`Root.env`) -/

/-- The fragments `@ext` writes into `@G` (8 bytes, the first havoc candidate) are those of a
pointer to `%a` (block 7) at offset 0; `%a`'s 4 bytes are kept; `@ext` returns. -/
def fragOrc : Orc :=
  envOrc ((List.range 8).map (fun i => 2 * (8 * 7 * 2 ^ 64 + i) + 2) ++ [0, 0, 0, 0, 0])

/-- `@f(ptr readonly %p)` hands `%p` to `@ext`, which stores a pointer to `%a` in `@G`; `@f` writes
through it. The environment held only `%p`, so the pointer it wrote is based on `%p`. The control's
parameter is not `readonly`. The callback case is `KnownGaps.envPtrRoot`. -/
def fragRoot : Pair := ⟨include_str "env_frag_root.ub.ll", include_str "env_frag_root.ok.ll"⟩
#guard ubWith "readonly: a store through the parameter" fragRoot.ub (o := fragOrc)
#guard verdict fragRoot.ok (o := fragOrc) == .ret 7

/-- `@ext` holds `%p` for the call only (`captures(none)`) and stores a pointer to `%a` in `@G`, which
LangRef allows (`LangRef c46feed:3923-3932`); `@f` writes through it after the call, when the
copy's permissions have ended (`LangRef c46feed:3914-3917`). The environment may write a fragment
of a block a live frame holds (`StG.envFrags`). The control's `@ext` may capture `%p`. -/
def heldFrag : Pair := ⟨include_str "env_heldfrag.ub.ll", include_str "env_heldfrag.ok.ll"⟩
#guard ubWith "captures: an access through the argument after the call ended" heldFrag.ub
  (o := fragOrc)
#guard verdict heldFrag.ok (o := fragOrc) == .ret 7

/-- `@keep(ptr captures(none) %p)` stores `%p` (`%a`) in `@G` and returns; `@ext` runs next. The copy
in `@G` carries `@keep`'s root, ended (`LangRef c46feed:3914-3917`): the escape does not follow it
(`Ptr.revokedFor`), so `%a` is no havoc candidate, and the environment does not use it
(`heldUsable`): defined, `%a` keeps `7`. The answers keep `@G`'s 8 bytes, then `0` (return); were
`%a` a candidate, its bytes would come before that `0` and take `9` but in the first, as in the
control, which drops `captures(none)`: `%a` escapes for good. Until 0.3.0 both the escape and the
environment's reads through the revoked copy made the run UB. -/
def endedArg : String := include_str "env_endedarg.ll"
/-- The answers: `@G`'s 8 bytes kept, then `0, wr 9, wr 9, wr 9`, then `0`. -/
def endedOrc : Orc := envOrc (List.replicate 8 0 ++ [0, wr 9, wr 9, wr 9, 0])
#guard verdict endedArg (o := endedOrc) == .ret 7
#guard verdict endedArg == .ret 7
#guard verdict (endedArg.replace "captures(none) " "") (o := endedOrc) == .ret 0x09090907

/-- The 8 answers that write the fragments of a pointer to block `b` at offset 0 (`Byte.ofEnv`). -/
def fragsOf (b : Nat) : List Nat := (List.range 8).map fun i => 2 * (8 * b * 2 ^ 64 + i) + 2

/-- The copy the havoc stored is usable while the frame runs: `@ext` holds `%a` (block 7) for the
call only (`captures(none)`), stores a pointer to it in `@G` (its first 8 answers, as `fragOrc`),
keeps `%a`'s 4 bytes, and calls back `@cb` (`5`, function `0`), which writes 7 through the copy.
The call still runs, so the copy keeps its permissions and the write is defined (`LangRef
c46feed:3914-3932`); the same write after the return is UB (`heldFrag`). -/
def heldFragCb : String := include_str "env_heldfrag_cb.ll"
#guard verdict heldFragCb (o := envOrc (fragsOf 7 ++ [0, 0, 0, 0, 5, 0])) == .ret 7

/-- The same through a caught C++ exception's thrown value (`envExcEffects`), whose havoc may write
a fragment of a block a live frame holds, as the main havoc may (`Mem.envFrag`): in a catch
handler, `@E` points to the thrown value (a `ptr`); after the 8 bytes of the declared `@_ZTIPv`,
read at initialisation, `@ext`'s first step keeps `@E` and `%a` (12 answers), writes into the
thrown value (its 8 answers, next) a pointer to `%a` (block 15), and calls back `@cb`, which loads
it through `@E` and writes 7 through it while the call runs: defined (`LangRef
c46feed:3914-3932`). -/
def heldFragExc : String := include_str "env_heldfrag_exc.ll"
#guard verdict heldFragExc (o := envOrc (List.replicate (8 + 12) 0 ++ fragsOf 15 ++ [5, 0])) ==
  .ret 7

/-- `@take` holds `@A` (block 1) for the call only (`captures(none)`) and calls back `@put` (`5`, the
first exported function, `0`) with a pointer into it (`1`, block `1`, offset `0`), which `@put`
stores in `@G`; `@take`'s second step returns. The environment may not use that pointer once `@take`
has returned (`LangRef c46feed:3914-3917`), so the escape closure no longer follows it
(`Ptr.revokedFor`): `@A` does not escape, and `@poke`'s havoc does not reach it. `@poke` can load
the pointer from `@G` but does not use it (`heldUsable`, `capturesRevoked`): defined, `@A` keeps `1`.
Until 0.3.0 an access it might make through it was judged, and the run was `unsupported`. The
escape itself is pinned on `Mem` (`Tests/IR/Sem/Env.lean`, after `mF`). The control's `@take` may
capture `@A`, so `@poke` writes 7 into it. -/
def escFrag : Pair := ⟨include_str "env_escfrag.ub.ll", include_str "env_escfrag.ok.ll"⟩
/-- The answers: `@take`'s first step (12 havoc answers, `@A` then `@G`, and the callback), its
second step (12 havoc answers, and the return), then `@poke`'s step, whose first havoc answer
writes 7 into its first candidate (`@A` if it has escaped, `@G` otherwise). -/
def escFragOrc : Orc :=
  envOrc (List.replicate 12 0 ++ [5, 0, 1, 1, 0, 0, 0] ++ List.replicate 13 0 ++ [wr 7] ++
    List.replicate 12 0)
#guard verdict escFrag.ub (o := escFragOrc) == .ret 1
#guard verdict escFrag.ok (o := escFragOrc) == .ret 7

/-! ## Environment frees, through the pointers the environment holds -/

/-- `@ext` frees the `malloc` block (its 4 byte answers, then the free answer `1`). It holds only
`%p`, a `nofree` parameter: UB; in the control it holds only `%q`, an alias not based on it, which
LangRef lets free the object (`LangRef c46feed:1589-1590`): the verdict depends on the pointer the
environment holds, not on the block alone. -/
def freeNofree : Pair :=
  ⟨include_str "env_free_nofree.ub.ll", include_str "env_free_nofree.ok.ll"⟩
def freeOrc : Orc := envOrc [0, 0, 0, 0, 1, 0]
#guard ubWith "nofree: an external call frees block 7 through a pointer based on a nofree parameter"
  freeNofree.ub
  (o := freeOrc)
#guard verdict freeNofree.ok (o := freeOrc) == .ret 0

/-! ## What an external may keep, free, produce and call back

Each pair below separates the rule from a coarser one, under which the UB side would be defined or
the control UB. -/

/-- What an external may keep. `@h` may write, so it may keep the pointer `@f2`'s `readonly`
parameter gives it, and `@w`'s write to `%a` (answer 8, after `@h`'s 4 bytes and return, `%a`'s
first byte at `@w`'s step) may be through it. The control's `@h` is `memory(read)` (C's `pure`):
it cannot store the pointer, so keeps nothing (`MemEffects.mayKeep`). -/
def pureArg : Pair := ⟨include_str "env_pure_arg.ub.ll", include_str "env_pure_arg.ok.ll"⟩
def writeAtW : Orc := envOrc (List.replicate 7 0 ++ [wr 7])
-- Kept in `@h`'s own memory, which `@w` may read: UB, as `readonlyCap`.
#guard ubWith "readonly: a store through the parameter" pureArg.ub (o := writeAtW)
#guard verdict pureArg.ok (o := writeAtW) == .ret 7
-- `opt -passes=function-attrs` output: a `captures(address)` parameter passed to a `memory(read)`
-- external, then an unrelated external call: defined (a revoked copy is not held).
#guard verdict (include_str "env_pure_captures.ll") == .ret 1

/-- A free through a held pointer. `@keep` keeps `@f`'s `nofree` parameter; `@rel` frees the
block (its free answer, after the block's 4 byte answers at both steps). The free is judged before
the block's entries are pruned. The control, without `nofree`, is defined. -/
def freeHeld : Pair := ⟨include_str "env_free_held.ub.ll", include_str "env_free_held.ok.ll"⟩
def freeAtRel : Orc := envOrc (List.replicate 10 0 ++ [1])
-- Kept in `@keep`'s own memory, which `@rel` may read: the free breaks the parameter's `nofree`
-- through a pointer the environment surely may use, UB (`St.envKept`).
#guard ubWith "nofree: an external call frees block" freeHeld.ub (o := freeAtRel)
#guard verdict (without freeHeld.ub "nofree ") (o := freeAtRel) == .ret 0
-- The control proper: the environment holds `%m` through `@G` only, not through `%p` (`@G` adds 8
-- answers per step): it may free through that alias.
#guard verdict freeHeld.ok (o := envOrc (List.replicate 26 0 ++ [1])) == .ret 0
-- Holding both `%p` (kept in its own memory) and the alias (loaded from `@G`), the environment may
-- free through either: through the kept one, UB.
#guard ubWith "nofree: an external call frees block"
  (freeHeld.ok.replace "declare void @keep(ptr captures(none))" "declare void @keep(ptr)")
  (o := envOrc (List.replicate 26 0 ++ [1]))

/-- `@ext` writes into `@G` the fragments of a pointer to `%a` (block 8) at offset 0. -/
def fragOrc8 (rest : List Nat) : Orc :=
  envOrc ((List.range 8).map (fun i => 2 * (8 * 8 * 2 ^ 64 + i) + 2) ++ [0, 0, 0, 0, 0] ++ rest)

/-- A pointer the environment produced (`Root.env`), handed back to an `argmem`-only external
as its argument: the write through it is judged through the roots the environment holds
(`rootSetsIn` in `envCands`). The control's parameter is not `readonly`. -/
def putArg : Pair := ⟨include_str "env_put_arg.ub.ll", include_str "env_put_arg.ok.ll"⟩
def putWrites : Orc := fragOrc8 (List.replicate 8 0 ++ [wr 7, 0, 0, 0, 0])
-- The pointer the environment produced stands for each pointer it holds to the block, at the
-- access (`rootSetsIn`): it may or may not be the `readonly` one, so `unsupported`.
#guard unsupportedWith "only through a pointer the environment may or may not hold" putArg.ub (o := putWrites)
#guard verdict putArg.ok (o := putWrites) == .ret 7

/-- Reads: the same pointer, after `@f` returned, handed to `@peek` (`memory(argmem: read)`): a
revoked `captures(none)` copy, through which no legal `@peek` reads. The control's parameter keeps
its rights. -/
def capturesArg : Pair :=
  ⟨include_str "env_captures_arg.ub.ll", include_str "env_captures_arg.ok.ll"⟩
-- The pointer the environment produced stands for the one copy it holds, revoked: defined (until
-- 0.3.0 `unsupported`, as for `putArg`).
#guard verdict capturesArg.ub (o := fragOrc8 []) == .ret 1
#guard verdict capturesArg.ok (o := fragOrc8 []) == .ret 1

/-- A revoked `captures(none)` copy as the current argument of an external whose own parameter
is `captures(none)` (`StG.envSets` in the fast path and the read gate). Passing it is defined; only
an access through it is UB (`LangRef c46feed:3909-3917`), which no legal `@ext` makes: defined at
the zero oracle (until 0.3.0, UB: the reads were judged through it). LLVM agrees: `opt -O2`, with
`@f` kept out of line, marks the call `tail` (`TailCallElimPass`), so that `@ext` accesses nothing
of `main`'s frame (`LangRef c46feed:14193-14195`); the control's call stays plain. -/
def revokedArg : Pair :=
  ⟨include_str "env_revoked_arg.ub.ll", include_str "env_revoked_arg.ok.ll"⟩
#guard verdict revokedArg.ub == .ret 1
#guard verdict revokedArg.ok == .ret 1
-- An environment that writes `%a` (its only candidate, 4 bytes, then the action) could reach it
-- only through the revoked copy, so no legal `@ext` does: `unsupported` (`revokedWriteWhy`). Until
-- 0.3.0 such a write was judged through a pointer without a root (`envWriteCandsExact`'s `[[]]`):
-- defined here, and UB under a caller's `memory(argmem: ...)` or `noalias` (below).
#guard unsupportedWith "a write only a revoked copy allows" revokedArg.ub
  (o := envOrc [wr 7, 0, 0, 0, 0])
#guard verdict revokedArg.ok (o := envOrc [wr 7, 0, 0, 0, 0]) == .ret 7

/-- `revokedArg` one call down: `@g` hands its own parameter, with the attributes `pattr`, to
`@f`, then the revoked copy to `@ext` (`memory(argmem: readwrite)`), under `@g`'s attributes
`gattr`. -/
def revokedArgIn (gattr pattr : String) : String := s!"
declare void @ext(ptr captures(none)) memory(argmem: readwrite)
define void @f(ptr captures(none) %p, ptr %slot) noinline \{
  store ptr %p, ptr %slot
  ret void
}
define i32 @g(ptr {pattr}%pa) noinline {gattr}\{
  %slot = alloca ptr
  call void @f(ptr %pa, ptr %slot)
  %q = load ptr, ptr %slot
  call void @ext(ptr %q)
  %v = load i32, ptr %pa
  ret i32 %v
}
define i32 @main() \{
  %a = alloca i32
  store i32 1, ptr %a
  %v = call i32 @g(ptr %a)
  ret i32 %v
}"
-- The write no legal `@ext` makes is refused before `@g`'s `memory(argmem: readwrite)` or its
-- `noalias` judges it (as a write through a pointer without a root, until 0.3.0: UB).
#guard unsupportedWith "a write only a revoked copy allows"
  (revokedArgIn "memory(argmem: readwrite) " "") (o := envOrc [wr 7, 0, 0, 0, 0])
#guard unsupportedWith "a write only a revoked copy allows" (revokedArgIn "" "noalias ")
  (o := envOrc [wr 7, 0, 0, 0, 0])
#guard verdict (revokedArgIn "memory(argmem: readwrite) " "") == .ret 1

/-- A heap block handed to `@g`, which stores it through `@f`'s `captures(none)` parameter and hands
the revoked copy to `@ext`, under `@g`'s attributes `gattr`. `@ext`'s step: the block (4 bytes),
then one answer per heap block (`1` frees it), then the action. -/
def revokedFree (gattr : String) : String := s!"
declare ptr @malloc(i64)
declare void @ext(ptr captures(none))
define void @f(ptr captures(none) %p, ptr %slot) noinline \{
  store ptr %p, ptr %slot
  ret void
}
define i32 @g(ptr %m) noinline {gattr}\{
  %slot = alloca ptr
  call void @f(ptr %m, ptr %slot)
  %q = load ptr, ptr %slot
  call void @ext(ptr %q)
  ret i32 0
}
define i32 @main() \{
  %m = call ptr @malloc(i64 4)
  store i32 1, ptr %m
  %v = call i32 @g(ptr %m)
  ret i32 %v
}"
def freeM : Orc := envOrc [0, 0, 0, 0, 1, 0]
-- A free no legal `@ext` makes, `unsupported` (`revokedFreeWhy`), even under `@g`'s `nofree`
-- (until 0.3.0: a free through an unknown pointer, defined, and UB under `nofree`).
#guard unsupportedWith "a free only a revoked copy allows" (revokedFree "") (o := freeM)
#guard unsupportedWith "a free only a revoked copy allows" (revokedFree "nofree ") (o := freeM)
-- The controls: `@f` keeps the copy's rights, so `@ext` may free the block: defined, and UB under
-- `nofree`.
#guard verdict ((revokedFree "").replace "ptr captures(none) %p, ptr %slot" "ptr %p, ptr %slot")
  (o := freeM) == .ret 0
#guard ubWith "nofree: an external call frees block"
  ((revokedFree "nofree ").replace "ptr captures(none) %p, ptr %slot" "ptr %p, ptr %slot")
  (o := freeM)

-- A `memory(none)` external cannot synchronize (`FnAttrs.maySync`); `opt` output where `@f`
-- is `nosync` because of it: defined. A non-`nosync` external that may access memory is UB under a
-- `nosync` caller (`nosync` above).
#guard verdict (include_str "env_memnone_nosync.ll") == .ret 0

-- An `errnomem: write` external reads no block: defined under `@f`'s `other: none`.
#guard verdict (include_str "env_errno_write.ll") == .ret 0

/-- `@g` is `memory(none)`, so a callback into `@cb`, which writes `@G`, may break `@g`'s
attributes (`callbackFits`): the callback answer (`5`, after `@G`'s 4 byte answers; the target
answer `0`, `@cb`) is `unsupported`. The callback is made: falling back to a return would remove
every callback into a function declared with more than it does. Without `@g`'s `memory(none)`, `@g` itself breaks `@f`'s. -/
def callbackMemnone : String := include_str "env_callback_memnone.ll"
#guard unsupportedWith "callback into @cb, whose declared attributes may exceed those of @g"
  callbackMemnone (o := envOrc [0, 0, 0, 0, 5])
-- A return answer: defined.
#guard verdict callbackMemnone (o := envOrc [0, 0, 0, 0, 0]) == .ret 0
#guard ubWith "memory(...): an external call may access inaccessible memory"
  (callbackMemnone.replace "declare i32 @g(i32) memory(none)" "declare i32 @g(i32)")
  (o := envOrc [0, 0, 0, 0, 5])

/-! ## An `allockind("alloc,zeroed")` allocator's result -/

/-- `@zalloc` is declared `allockind("alloc,zeroed")` and `allocsize(0)`, without `noalias`: it
"returns a new block of memory or null" whose memory "will be zeroed" (`LangRef c46feed:2134,
2145-2147`), so its result is null or a new zeroed block, never a block that exists already, and
never poison. `@G` (4 bytes) is the havoc candidate of the step: 4 byte answers, then the action
(`0`: return), then the result's answers `c x y a p`. -/
def zalloc : String := "
@G = global i32 7
declare ptr @zalloc(i64) allockind(\"alloc,zeroed\") allocsize(0)
define i32 @main() {
  %p = call ptr @zalloc(i64 4)
  %c = icmp eq ptr %p, null
  br i1 %c, label %null, label %ok
null:
  ret i32 -1
ok:
  %v = load i32, ptr %p, align 1
  ret i32 %v
}"
/-- The result answers `c x y a p` after the elision answer (`0`: not elided, `EnvFrame.elide`),
`@G`'s byte answers and the return. The load is `align 1`: the new block is aligned only as the
return's `align` asks. -/
def zallocOrc (c x : Nat) (y p : Nat := 0) : Orc := envOrc [0, 0, 0, 0, 0, 0, c, x, y, 0, p]
/-- The same answers for a declaration that reads no elision answer (no `allockind("alloc")`). -/
def plainOrc (c x : Nat) (y p : Nat := 0) : Orc := envOrc [0, 0, 0, 0, 0, c, x, y, 0, p]
-- Null (`c % 3 = 0`), or a new zeroed block whatever the other answers: before, `c % 3 = 1`
-- pointed into an existing escaped block (`@G`, which holds 7) and `c % 3 = 2` into a fresh block
-- of poison.
#guard verdict zalloc == .ret (-1)
#guard (List.range 12).all fun x => verdict zalloc (o := zallocOrc 1 x) == .ret 0
#guard (List.range 12).all fun x => verdict zalloc (o := zallocOrc 2 x) == .ret 0
-- Never poison, without `noundef` too: an odd poison answer is read and ignored (it made `%p`
-- poison, and the branch on it UB).
#guard verdict zalloc (o := zallocOrc 1 0 0 1) == .ret 0
#guard verdict (without zalloc "allockind(\"alloc,zeroed\") ") (o := plainOrc 1 0 0 1) matches
  .ub _
-- Under `noalias` too, at offset 0 of a new zeroed block.
#guard (List.range 4).all fun x =>
  verdict (zalloc.replace "declare ptr" "declare noalias ptr") (o := zallocOrc 2 x) == .ret 0
-- Without `allocsize`, the new block is `x` bytes at offset 0 (before: offset `y`, so the load at
-- offset 2 of a 4-byte block was out of bounds, UB).
#guard verdict ((zalloc.replace " allocsize(0)" "").replace "(i64 4)" "(i64 0)")
  (o := zallocOrc 2 4 2) == .ret 0
-- Without the attribute the result is any environment pointer of at least 4 bytes: a fresh
-- block's contents are poison, and an escaped block may be `@G`.
#guard verdict (without zalloc "allockind(\"alloc,zeroed\") ") (o := plainOrc 2 0) == .other
#guard (List.range 12).any fun x =>
  verdict (without zalloc "allockind(\"alloc,zeroed\") ") (o := plainOrc 1 x) == .ret 7

/-- Without `noalias` the new block escapes: a later external call (`@w`, whose havoc candidates
are `@G` and then the block) may write it. Under `noalias` it is the caller's until the module
passes it on, so `@w` cannot. -/
def zallocThenW : String :=
  (zalloc.replace "declare ptr @zalloc" "declare void @w()\ndeclare ptr @zalloc").replace
    "  %v = load i32, ptr %p, align 1" "  call void @w()\n  %v = load i32, ptr %p, align 1"
#guard verdict zallocThenW (o := envOrc ([0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] ++
  [0, 0, 0, 0, wr 9, 0, 0, 0, 0])) == .ret 9
-- Under `noalias` `@w`'s only candidate is `@G` (4 answers, then the return): whatever it writes,
-- the block keeps its zeros.
#guard [0, 1, wr 9].all fun k => verdict (zallocThenW.replace "declare ptr" "declare noalias ptr")
  (o := envOrc ([0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] ++ [k, k, k, k, 0])) == .ret 0

/-! ## A `realloc` kind's result (`reallocRefused?`) -/

/-- A `realloc` kind's non-null result keeps the contents of its `allocptr` argument
(`LangRef c46feed:2135-2139`), which is not modelled: `unsupported` until the semantics models it;
a null result is defined. A fresh block (of zero bytes with `zeroed`, of poison without) would drop
the kept contents. -/
def reallocSrc : String :=
  zalloc.replace "declare ptr @zalloc(i64) allockind(\"alloc,zeroed\") allocsize(0)"
    "declare noalias ptr @zalloc(i64) allockind(\"realloc,zeroed\") allocsize(0)"
#guard unsupportedWith "allockind(\"realloc\")" reallocSrc (o := plainOrc 2 0)
#guard unsupportedWith "allockind(\"realloc\")" (reallocSrc.replace "declare noalias" "declare")
  (o := plainOrc 2 0)
#guard verdict reallocSrc == .ret (-1)

/-! ## An `allockind("alloc")` allocator's result, not zeroed -/

/-- `@zalloc` of `zalloc` declared `allockind("alloc,uninitialized")`: "the function returns a new
block of memory or null" (`LangRef c46feed:2134`), whose memory is uninitialised (`:2142-2144`,
poison here). So the result is null or a new block of poison bytes, never `@G` (which holds 7) and
never a poison pointer. With the kinds dropped and without `noalias`, the result would be any
environment pointer: `c % 3 = 1` would point into `@G` for some `x`, and an odd poison answer would
make the branch on `%p` UB. -/
def xalloc : String :=
  zalloc.replace "allockind(\"alloc,zeroed\")" "allockind(\"alloc,uninitialized\")"
#guard verdict xalloc == .ret (-1)
#guard (List.range 12).all fun x =>
  verdict xalloc (o := zallocOrc 1 x) == .other && verdict xalloc (o := zallocOrc 2 x) == .other
#guard verdict xalloc (o := zallocOrc 1 0 0 1) == .other
#guard verdict (without xalloc "allockind(\"alloc,uninitialized\") ") (o := plainOrc 1 0 0 1)
  matches .ub _
#guard (List.range 12).any fun x =>
  verdict (without xalloc "allockind(\"alloc,uninitialized\") ") (o := plainOrc 1 x) == .ret 7

/-- A `noalias` allocator of the `malloc` family without `allocsize`, whose
result the module frees. The new block's start is the result, so the `free` is defined whatever
the offset answer `y` (here `3`). Without `allockind` the result points at offset `y` of a fresh
block, and the `free` is UB ("not the start of its block"). -/
def xallocFree : String := "
@G = global i32 7
declare noalias ptr @xalloc(i64) allockind(\"alloc,uninitialized\") \"alloc-family\"=\"malloc\"
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @xalloc(i64 4)
  call void @free(ptr %p)
  ret i32 0
}"
#guard [1, 2, 4, 5].all fun c => verdict xallocFree (o := zallocOrc c 8 3) == .ret 0
#guard verdict (without xallocFree "allockind(\"alloc,uninitialized\") ") (o := plainOrc 2 8 3)
  matches .ub _

/-! ## A `free` kind's return (`freeKindRefused?`) -/

/-- `@release` is declared `allockind("free")`: it "frees the block of memory specified by
`allocptr`" (`LangRef c46feed:2140-2141`), which the environment frame does not do. Its return
with a non-null pointer argument is `unsupported` (before: defined, `@G` kept live, so a later use
of the freed block ran as defined); with a null one nothing is freed. -/
def freeKind (arg : String) : String := "
@G = global i32 7
declare void @release(ptr) allockind(\"free\")
define i32 @main() {
  call void @release(ptr " ++ arg ++ ")
  %v = load i32, ptr @G
  ret i32 %v
}"
#guard unsupportedWith "allockind(\"free\")" (freeKind "@G")
#guard verdict (freeKind "null") == .ret 7
#guard verdict (without (freeKind "@G") "allockind(\"free\")") == .ret 7
-- Decided UB first: the `free` kind's havoc writes `@G` under `@f`'s `memory(argmem: readwrite)`
-- (`@G` is not `@f`'s argument; every byte answer writes, whichever block comes first): UB, not
-- the return's `unsupported`.
#guard ubWith "memory(...)" "
@G = global i32 7
declare void @release(ptr) allockind(\"free\")
define void @f() memory(argmem: readwrite) {
  %a = alloca i32
  call void @release(ptr %a)
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}" (o := envOrc (List.replicate 8 (wr 1) ++ [0, 0, 0, 0, 0]))

/-! ## Writes only `errnomem: write` allows (`errnoOnlyBlocks`) -/

/-- `@seterr` may write `errno` only (`LangRef c46feed:2324-2325`). `@G` (4 bytes) is the havoc
candidate of its step: `errno` has no block of its own, so the havoc may write any escaped block in
its place; which one, if any, holds `errno` is not modelled, so an environment that writes `@G` is
`unsupported` (it was a write of `@G`, judged against the live activations). Writing nothing, it is
defined. -/
def errnoOnly : String := "
@G = global i32 7
declare void @seterr() memory(errnomem: write)
define i32 @main() {
  call void @seterr()
  %v = load i32, ptr @G
  ret i32 %v
}"
def writeG : Orc := envOrc [wr 1, 0, 0, 0, 0]
#guard verdict errnoOnly == .ret 7
#guard unsupportedWith "may write only errno (errnomem: write) writes block" errnoOnly (o := writeG)
-- Under `other: write` the write is the external's right.
#guard verdict (errnoOnly.replace "memory(errnomem: write)" "memory(write)") (o := writeG) == .ret 1
-- An argument block it may write under `argmem: write` stays its right.
#guard verdict "
declare void @w(ptr) memory(argmem: write, errnomem: write)
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @w(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}" (o := envOrc [wr 7, 0, 0, 0, 0]) == .ret 7
/-- A free only `errnomem: write` allows: `@P` (8 bytes) and the escaped `malloc` block (4 bytes)
are the havoc candidates, then the block's free answer. -/
def errnoFree : String := "
@P = global ptr null
declare ptr @malloc(i64)
declare void @seterr() memory(errnomem: write)
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @P
  call void @seterr()
  ret i32 0
}"
#guard unsupportedWith "may write only errno" errnoFree (o := envOrc (List.replicate 12 0 ++ [1]))
#guard verdict errnoFree == .ret 0
-- Decided UB comes first: the same external under a `nosync` caller, writing `@G`.
#guard ubWith "nosync: an external call that may synchronize" ((errnoOnly.replace
  "define i32 @main() {\n  call void @seterr()" "define void @f() nosync {\n  call void @seterr()\n  ret void\n}\ndefine i32 @main() {\n  call void @f()")) (o := writeG)

/-! ## Decided UB before `unsupported` (`checkEnvStep`)

A read only a right `none` forbids was `unsupported`, raised once every rule the step breaks had
been judged. It is UB now (LLVM's reading, docs: readings of LangRef, "Reads under a memory(...)
right none"): a read of a kind no block holds under `none` is judged with the step's other UB
(`envStepForbids`), before its block reads and writes, so these runs stay UB, each named by the
first rule it breaks. -/

/-- The run is UB, whatever rule names it. -/
def ubAny (src : String) (o : Orc := Orc.zero) : Bool :=
  match verdict src (o := o) with
  | .ub _ => true
  | _ => false

-- `@f`'s `readnone` parameter, read by the external through its argument, next to its read of
-- inaccessible memory under `@f`'s `inaccessiblemem: none`: UB.
#guard ubAny
  ((include_str "env_readnone_arg.ub.ll").replace "declare void @ext(ptr)"
    "declare void @ext(ptr) memory(read)" |>.replace "define void @f(ptr readnone %p) {"
    "define void @f(ptr readnone %p) memory(readwrite, inaccessiblemem: none) {")
-- A block read only `none` forbids (`@G`, under `@f`'s `other: none`) next to the `readnone` read:
-- UB.
#guard ubAny "
@G = global i32 5
declare void @ext(ptr) memory(read)
define void @f(ptr readnone %p) memory(argmem: readwrite) {
  call void @ext(ptr %p)
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  ret i32 0
}"
-- A write of `@G` under `@f`'s `argmem: read`, by an external that may also read inaccessible
-- memory `@f` excludes: UB.
#guard ubAny
  ((include_str "env_memory_read.ub.ll").replace
    "declare void @ext() memory(read, inaccessiblemem: none, errnomem: none)"
    "declare void @ext() memory(readwrite, inaccessiblemem: read, errnomem: none)")
  (o := envOrc [wr 1, 0, 0, 0, 0])
-- An external with no allowed action (`noreturn willreturn nounwind nocallback`) is UB whatever
-- it answers, before its read of `@G` under `@f`'s `other: none`.
#guard ubWith "noreturn, willreturn and nounwind" "
@G = global i32 5
declare void @g() noreturn willreturn nounwind nocallback memory(read)
define void @f() memory(argmem: readwrite) {
  call void @g()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}"
-- The same without `nocallback`: a callback is possible, but
-- the call is still UB whatever the environment answers (`willreturn`: a callback that never
-- comes back, or that ends the program, is UB too), so the UB comes before the read's
-- `unsupported`, at every answer: the zero oracle and one choosing a callback.
#guard ubWith "noreturn, willreturn and nounwind" "
@G = global i32 5
declare void @g() noreturn willreturn nounwind memory(read)
define void @f() memory(argmem: readwrite) {
  call void @g()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}"
#guard ubWith "noreturn, willreturn and nounwind" (o := envOrc [5, 0, 0, 0, 0]) "
@G = global i32 5
declare void @g() noreturn willreturn nounwind memory(read)
define void @f() memory(argmem: readwrite) {
  call void @g()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}"
-- A standard-library name without built-in semantics is `unsupported`, but only after the UB
-- the call decides whatever the environment does: `quick_exit` declared
-- `noreturn willreturn nounwind`; without `willreturn`, the refusal.
#guard ubWith "no action ends it" "
declare void @quick_exit(i32) noreturn willreturn nounwind
define i32 @main() {
  call void @quick_exit(i32 1)
  ret i32 0
}"
#guard unsupportedWith "standard-library function" "
declare void @quick_exit(i32) noreturn nounwind
define i32 @main() {
  call void @quick_exit(i32 1)
  ret i32 0
}"
-- A boundary check's UB too comes before that refusal: a poison argument to a `noundef` parameter.
#guard ubWith "noundef" "
declare void @_exit(i32 noundef) noreturn nounwind
define i32 @main() {
  call void @_exit(i32 poison)
  ret i32 0
}"
-- A built-in's broken `returned` is `unsupported`, after the UB its declaration's return
-- attributes decide: `putchar(321)` returns 65, outside `range(i32 0, 10)`, so poison, and
-- `noundef` makes it UB.
#guard ubWith "call result violates noundef" "
declare noundef range(i32 0, 10) i32 @putchar(i32 returned)
define i32 @main() {
  %r = call i32 @putchar(i32 321)
  ret i32 0
}"

/-! ## Callbacks the external's attributes may not allow (`callbackRefused?`)

`@cb` is function `0`, `@main` function `1`; every defined function is exported. With no havoc
candidate, the answers are the action (`5`: callback), the target (`0`: `@cb`), then, after the
callback, the action `0` (return). In `cbObs` the callee writes `@R` (4 bytes, a havoc candidate
of both steps), which `@main` returns, so a callback that runs shows. -/

def cbSrc (ext cb : String) : String := s!"
declare void @ext() {ext}
define void @cb() {cb} \{
  ret void
}
define i32 @main() \{
  call void @ext()
  ret i32 0
}"
def callCb : Orc := envOrc [5, 0]
def cbObs (ext cb : String) : String := s!"
@R = global i32 0
declare void @ext() {ext}
define void @cb() {cb} \{
  store i32 5, ptr @R
  ret void
}
define i32 @main() \{
  call void @ext()
  %v = load i32, ptr @R
  ret i32 %v
}"
def callObs : Orc := envOrc [0, 0, 0, 0, 5, 0]

/-- **A callback's claims about its result** (`returned`), which LangRef gives no consequence
(`LangRef c46feed:1629-1630`): its caller is the environment, not compiled against the definition,
so a broken claim is `unsupported` when the callback returns (`Act.cbLate`, `EnvFrame.resume`); a
kept one is defined; the callee's own UB comes first. `callCb` calls `@cb` back, its argument drawn
from the zero oracle. -/
def cbRetd (ret attrs : String) : String := s!"
declare void @ext()
define {attrs} i32 @cb(i32 returned %x) \{
  ret i32 {ret}
}
define i32 @main() \{
  call void @ext()
  ret i32 0
}"
#guard unsupportedWith "returned: the result is not the argument" (cbRetd "5" "") (o := callCb)
#guard verdict (cbRetd "%x" "") (o := callCb) == .ret 0
#guard verdict ((cbRetd "5" "").replace "i32 returned %x" "i32 %x") (o := callCb) == .ret 0
#guard match verdict (cbRetd "5" "noundef range(i32 0, 2)") (o := callCb) with
  | .ub w => hasSub w "return value of @cb"
  | _ => false
-- Without attributes, the callback runs.
#guard verdict (cbObs "" "") (o := callObs) == .ret 5
-- `@cb`'s declared accesses (`argmem: read`) may each be either of `@ext`'s kinds (the environment
-- chooses `@cb`'s arguments): `@ext`'s `other: none` may not cover them. Joining the two rights and
-- running the callback, its accesses judged as the module's, would hide that.
#guard unsupportedWith "callback into @cb, whose declared attributes may exceed those of @ext"
  (cbSrc "memory(argmem: readwrite)" "memory(argmem: read)") (o := callCb)
-- Nor may `@ext`'s `argmem: none` cover a reading callee.
#guard unsupportedWith "may exceed those of @ext" (cbSrc "memory(read, argmem: none)" "memory(read)")
  (o := callCb)
#guard verdict (cbObs "memory(write)" "memory(write)") (o := callObs) == .ret 5
-- `inaccessiblemem` and `errnomem` are judged kind by kind.
#guard unsupportedWith "may exceed those of @ext"
  (cbObs "memory(readwrite, inaccessiblemem: none)" "") (o := callObs)
#guard verdict (cbObs "memory(readwrite, inaccessiblemem: none)"
  "memory(readwrite, inaccessiblemem: none)") (o := callObs) == .ret 5
#guard unsupportedWith "may exceed those of @ext" (cbObs "memory(readwrite, errnomem: none)" "")
  (o := callObs)
#guard verdict (cbObs "memory(readwrite, errnomem: none)" "memory(readwrite, errnomem: none)")
  (o := callObs) == .ret 5
-- A `willreturn` external calls back only a callee with the attribute: LangRef makes its violation
-- UB of the function that breaks it (`LangRef c46feed:2539-2540`), so the callee's own attribute
-- makes it the callee's; an endless callback of a `willreturn` external cannot be cut at a step. A
-- `nosync` external's callee needs no `nosync`: a callback's step that may synchronise is cut
-- (`syncCb` below), and this callback's plain store runs.
#guard verdict (cbObs "nosync" "") (o := callObs) == .ret 5
#guard verdict (cbObs "nosync" "nosync") (o := callObs) == .ret 5
#guard unsupportedWith "may exceed those of @ext" (cbObs "willreturn" "") (o := callObs)
#guard verdict (cbObs "willreturn" "willreturn") (o := callObs) == .ret 5
-- A `nofree` external calls back any callee: its limits judge the callback's frees (the callback
-- cut below, `freeCb`), so a callee without `nofree` is not `unsupported` for that alone.
#guard verdict (cbObs "nofree" "") (o := callObs) == .ret 5
#guard verdict (cbObs "nofree" "nofree") (o := callObs) == .ret 5
-- A `norecurse` external: the active functions are not callback targets (`extTargetCut`), so the
-- callback answer reaches `@cb` alone.
#guard verdict (cbObs "norecurse" "") (o := callObs) == .ret 5

/-- A callback during a call whose pointer argument's parameter restricts its object (`noalias`,
`readonly`, `readnone`, `nofree`, `nofreeobj`): the callback's accesses are part of the call, and
are not judged against the rule (`LangRef c46feed:1511-1517`). `%a` (4 bytes, an argument block)
and `@R` are the havoc candidates. -/
def noaliasCb (attr : String) : String := s!"
@R = global i32 0
declare void @ext(ptr {attr})
define void @cb() \{
  store i32 5, ptr @R
  ret void
}
define i32 @main() \{
  %a = alloca i32
  call void @ext(ptr %a)
  %v = load i32, ptr @R
  ret i32 %v
}"
def restrictOrc : Orc := envOrc [0, 0, 0, 0, 0, 0, 0, 0, 5, 0]
#guard ["noalias", "readonly", "readnone", "nofree"].all fun attr =>
  unsupportedWith "whose pointer parameter restricts its object" (noaliasCb attr) (o := restrictOrc)
#guard verdict (noaliasCb "") (o := restrictOrc) == .ret 5
-- A `nofreeobj` parameter is judged at the callback's frees (`objCb` below): this callback frees
-- nothing, and runs.
#guard verdict (noaliasCb "nofreeobj") (o := restrictOrc) == .ret 5
#guard verdict (noaliasCb "noalias") == .ret 0
-- A null argument restricts nothing (`@R` the only candidate): the callback runs.
#guard verdict ((noaliasCb "noalias").replace "call void @ext(ptr %a)" "call void @ext(ptr null)")
  (o := callObs) == .ret 5
-- Nor does a callee that may access no memory.
#guard verdict ((noaliasCb "noalias").replace "define void @cb() {\n  store i32 5, ptr @R"
  "define void @cb() memory(none) {") (o := restrictOrc) == .ret 0

/-- **The C++ `main` cut** (`cxxMainCut`, the named assumption `cxx-main-not-called`): an active
`norecurse` `main` (Clang marks a C++ `main` so) is not a callback target, since C++ forbids calling
it; without the cut such a callback would close a `norecurse` cycle, which LangRef gives no
consequence and LLVM's reading makes UB (`callbackNorecWhy`). Here `main` is the only function: no
target is left, and the callback answer `5`
falls back to a return. Without `norecurse`, `main` is a target and runs again (a second call to
`@ext`, which then returns). `@N` (4 bytes) is the havoc candidate: four answers come first. -/
def mainCb : String := "
@N = global i32 0
declare void @ext()
define i32 @main() norecurse {
  %n = load i32, ptr @N
  %n1 = add i32 %n, 1
  store i32 %n1, ptr @N
  call void @ext()
  %r = load i32, ptr @N
  ret i32 %r
}"
#guard verdict mainCb (o := callObs) == .ret 1
#guard verdict (without mainCb "norecurse ") (o := callObs) == .ret 2
/-- The `norecurse` function in the middle of the cycle: `@main` calls `@f` (`norecurse`), which
calls `@ext`, which calls back the active `@main` (function `1`; `@cb` is `0`). -/
def midCb (fAttr cbAttr : String) : String := s!"
@R = global i32 0
declare void @ext()
define void @cb() {cbAttr} \{
  store i32 5, ptr @R
  ret void
}
define void @f() {fAttr} \{
  call void @ext()
  ret void
}
define i32 @main() \{
  call void @f()
  %v = load i32, ptr @R
  ret i32 %v
}"
-- Target answer 2 is `@main`, 0 is `@cb` (three exported functions).
-- UB, as a call in the module (`callbackNorecWhy`, LLVM's reading, it was `unsupported`; docs:
-- readings of LangRef, "norecurse cycles on the call stack").
#guard ubWith "closes a cycle of the call graph through a norecurse"
  (midCb "norecurse" "") (o := envOrc [0, 0, 0, 0, 5, 2])
-- Without `norecurse`, the callback into the active `@main` is not UB.
#guard !(verdict (midCb "" "") (o := envOrc [0, 0, 0, 0, 5, 2]) matches .ub _)
-- A callback into a `norecurse` function that is not active runs.
#guard verdict (midCb "norecurse" "norecurse") (o := envOrc [0, 0, 0, 0, 5, 0]) == .ret 5

/-! ## The callback cut (`Outcome.cut`, the named assumption `callbacks-within-attributes`)

A `norecurse` external's limits act as an activation while its callbacks run (`Act.pushExt`): a
callback that calls it again closes a cycle through it, and the run is cut, being none the
environment makes. With no havoc candidate, the answers are the action (`5`: callback) and the
target (`0`: `@cb`, the only one: `@main` is active), then the action `0` (return). -/

/-- The run is cut, and its reason contains `needle`. -/
def cutWith (needle src : String) (o : Orc := Orc.zero) : Bool :=
  match verdict src (o := o) with
  | .outcome (.cut why) => hasSub why needle && hasSub why "callbacks-within-attributes"
  | _ => false

/-- `@cb` calls `@ext` (declared `ext`) again: under `norecurse`, a cycle through it. -/
def reentryCut (ext : String) : String := s!"
declare void @ext() {ext}
define void @cb() \{
  call void @ext()
  ret void
}
define i32 @main() \{
  call void @ext()
  ret i32 0
}"
#guard cutWith "norecurse external" (reentryCut "norecurse") (o := callCb)
-- Without `norecurse`, `@main` is a target too (answer `0` still picks `@cb`), and the second call
-- returns.
#guard verdict (reentryCut "") (o := callCb) == .ret 0
-- Another external called from the callback is not a cycle through `@ext`.
#guard verdict ((reentryCut "norecurse").replace "define void @cb() {\n  call void @ext()"
  "declare void @other()\ndefine void @cb() {\n  call void @other()") (o := callCb) == .ret 0

/-- **A `nofree` external's callback frees** (`StG.extFreeCut?`): `@main` makes a block, keeps it in
`@P` (internal: no havoc candidate), and calls `@ext`, whose callback `@cb` runs `body`. Freeing the
block that existed when the call began breaks `@ext`'s `nofree` (LangRef: the function "does not
free any memory allocation which existed before the call", `c46feed:2435-2437`), of which the
callback is part: the run is cut, after the free's own checks. -/
def freeCb (ext body : String) : String := s!"
@F = internal global i32 0
@P = internal global ptr null
declare ptr @malloc(i64)
declare void @free(ptr)
declare void @ext() {ext}
define void @cb() \{
{body}
  store i32 7, ptr @F
  ret void
}
define i32 @main() \{
  %p = call ptr @malloc(i64 4)
  store ptr %p, ptr @P
  call void @ext()
  %r = load i32, ptr @F
  ret i32 %r
}"
/-- The callback frees the block `@P` holds, made before the call. -/
def freeOld : String := "  %q = load ptr, ptr @P\n  call void @free(ptr %q)"
#guard cutWith "frees memory that existed when the nofree external was called"
  (freeCb "nofree" freeOld) (o := callCb)
-- Controls: without `nofree` the free is the module's, and the run returns; a block the callback
-- makes is new to the call, and its free breaks nothing.
#guard verdict (freeCb "" freeOld) (o := callCb) == .ret 7
#guard verdict (freeCb "nofree" "  %q = call ptr @malloc(i64 4)\n  call void @free(ptr %q)")
  (o := callCb) == .ret 7
-- The free's own UB comes first: a pointer inside the block (C17 7.22.3.3p2).
#guard match verdict (freeCb "nofree"
    "  %q = load ptr, ptr @P\n  %r = getelementptr i8, ptr %q, i64 1\n  call void @free(ptr %r)")
    (o := callCb) with
  | .ub _ => true
  | _ => false
-- A `nocallback` external has no callbacks: the answer `5` falls back to a return.
#guard verdict (freeCb "nofree nocallback" freeOld) (o := callCb) == .ret 0

/-- **A callback frees the object of a `nofreeobj` argument** (`ExtLimits.objs`,
`StG.extFreeCut?`): "the underlying object of the argument cannot be freed during the execution of
the function" (`LangRef c46feed:1595-1596`), whatever the pointer; the callback is part of the call.
`@main` passes its block `%p` to `@ext` and keeps it in `@P`; the block escapes with the argument
(four havoc answers, one for the heap block, then the callback `5`, `@cb`). -/
def objCb (attr body : String) : String := s!"
@F = internal global i32 0
@P = internal global ptr null
declare ptr @malloc(i64)
declare void @free(ptr)
declare void @ext(ptr {attr})
define void @cb() \{
{body}
  store i32 7, ptr @F
  ret void
}
define i32 @main() \{
  %p = call ptr @malloc(i64 4)
  store ptr %p, ptr @P
  call void @ext(ptr %p)
  %r = load i32, ptr @F
  ret i32 %r
}"
def objOrc : Orc := envOrc [0, 0, 0, 0, 0, 5, 0]
#guard cutWith "frees the object of a nofreeobj argument" (objCb "nofreeobj" freeOld) (o := objOrc)
-- Controls: without the attribute; a null argument (no havoc candidate); another block.
#guard verdict (objCb "" freeOld) (o := objOrc) == .ret 7
#guard verdict ((objCb "nofreeobj" freeOld).replace "call void @ext(ptr %p)" "call void @ext(ptr null)")
  (o := callCb) == .ret 7
#guard verdict (objCb "nofreeobj" "  %q = call ptr @malloc(i64 4)\n  call void @free(ptr %q)")
  (o := objOrc) == .ret 7

/-- **A `nosync` external's callback that may synchronise** (`StG.extSyncCut?`): LangRef's `nosync`,
"synchronization is considered possible in the presence of `atomic` accesses that enforce an order"
(`c46feed:2552-2554`). The cut is called by the `nosync` judgement at the end of the instruction's
step (`nosyncLate`). `@G` is internal: no havoc candidate. -/
def syncCb (ext body : String) : String := s!"
@F = internal global i32 0
@G = internal global i32 0
declare void @ext() {ext}
declare ptr @malloc(i64)
define void @cb() \{
{body}
  store i32 7, ptr @F
  ret void
}
define i32 @main() \{
  call void @ext()
  %r = load i32, ptr @F
  ret i32 %r
}"
-- This module declares an external run as an environment frame, so it may run another thread
-- (`Module.mayRunThreads`): the fence is cut.
#guard cutWith "may synchronise" (syncCb "nosync" "  fence seq_cst") (o := callCb)
-- Controls: without `nosync` the callback runs and returns.
#guard verdict (syncCb "" "  fence seq_cst") (o := callCb) == .ret 7
#guard verdict (syncCb "" "  %p = call ptr @malloc(i64 4)") (o := callCb) == .ret 7

/-- A state in a callback of a `nosync` external call (`Act.pushExt` on a new activation). -/
def inNosyncExt : St :=
  { mem := Mem.empty, acts := Act.pushExt [] false { attrs := { nosync := true } } }
-- The cut's condition: in a module that may run another thread, a cut; in one that cannot, none
-- (no step communicates with another thread), and the run goes on; none outside a callback.
#guard (inNosyncExt.extSyncCut? true).isSome
#guard (inNosyncExt.extSyncCut? false).isNone
#guard (({ mem := Mem.empty } : St).extSyncCut? true).isNone
-- The external's limits make its activation `nosync`, as a judgement that reads the activations
-- (`Libc.pending`, the module's `nosync`) sees it.
#guard inNosyncExt.acts.any (·.nosync)

/-- **An external call in a callback is part of the enclosing call** (`FnAttrs.underExt`): `@f`
(`nosync`) calls `@ext`, whose callback `@cb` (`nosync`) calls `@other`. Under a `nosync` `@ext`,
`@other` is `nosync` too: the environment does not synchronise during it. Without it, `@other` may
synchronise while `@f` and `@cb` are live: UB (`checkEnvStep`). Target `0` is `@cb`. The module may
run another thread (its externals run as environment frames). -/
def nestedSync (ext : String) : String := s!"
declare void @ext() {ext}
declare void @other()
define void @cb() nosync \{
  call void @other()
  ret void
}
define void @f() nosync \{
  call void @ext()
  ret void
}
define i32 @main() \{
  call void @f()
  ret i32 0
}"
#guard verdict (nestedSync "nosync") (o := callCb) == .ret 0
#guard match verdict (nestedSync "") (o := callCb) with
  | .ub why => hasSub why "nosync"
  | _ => false

/-! ## Allocation elision (`EnvFrame.elide`, `LangRef c46feed:2155-2165`) -/

/-- An `allockind("alloc")` external's block, written, then a call to `@ext`, then read. The call's
first step reads the elision answer first (`1`: elided), then the action (`0`: return), then the
result's answers (`c = 1`: a block). Not elided, the block has escaped (`allockind` without
`noalias`), so `@ext` may write it (`wr 3`); elided, it is the virtual allocator's, which the
environment does not know: no havoc candidate, and `@ext` returns at once. -/
def elideSrc : String := "
declare ptr @myalloc(i64) allockind(\"alloc,uninitialized\") allocsize(0) \"alloc-family\"=\"my\"
declare void @ext()
define i32 @main() {
  %p = call ptr @myalloc(i64 1)
  %z = icmp eq ptr %p, null
  br i1 %z, label %n, label %y
y:
  store i8 7, ptr %p
  call void @ext()
  %v = load i8, ptr %p
  %w = zext i8 %v to i32
  ret i32 %w
n:
  ret i32 9
}"
#guard verdict elideSrc (o := envOrc [0, 0, 1, 0, 0, 0, 0, wr 3, 0]) == .ret 3
#guard verdict elideSrc (o := envOrc [1, 0, 1, 0, 0, 0, 0, 0]) == .ret 7
-- Without `allockind`, no elision answer is read: the first answer is the action.
#guard verdict (elideSrc.replace "allockind(\"alloc,uninitialized\") " "")
  (o := envOrc [1, 0, 1, 0, 0, 0, 0]) |> fun v => v != .ret 7

/-! ## `captures(…, ret: …)` on a declaration (`capturesRetRefused?`) -/

/-- `@g`'s parameter is captured through its return only (`captures(ret: address, provenance)`):
the front end joins the two channels, so a return with a pointer argument is `unsupported`. -/
def capRetSrc (attr : String) (arg : String := "ptr %a") : String := s!"
declare ptr @g(ptr {attr})
define i32 @main() \{
  %a = alloca i32
  %r = call ptr @g({arg})
  ret i32 0
}"
#guard unsupportedWith "captures(…, ret: …)" (capRetSrc "captures(ret: address, provenance)")
#guard verdict (capRetSrc "captures(ret: address, provenance)" "ptr null") == .ret 0
#guard verdict (capRetSrc "captures(none)") == .ret 0
-- The same provenance in both channels is not joined.
#guard verdict (capRetSrc "captures(address, provenance, ret: address, provenance)") == .ret 0

/-! ## `nocreateundeforpoison` on a declaration (`noCreatePoisonRefused?`) -/

/-- `@g` is `nocreateundeforpoison`: from an argument without poison its result is not poison
(`LangRef c46feed:3003-3007`). With no havoc candidate the answers are the action (`0`: return),
then the result's bits and its poison answer: an odd one is a behaviour the declaration excludes,
`unsupported`; an even one gives the value. Dropping the attribute would return the poison result,
which could reach UB. -/
def ncpSrc : String := "
declare i32 @g(i32) nocreateundeforpoison
define i32 @main() {
  %r = call i32 @g(i32 1)
  ret i32 %r
}"
#guard unsupportedWith "nocreateundeforpoison" ncpSrc (o := envOrc [0, 7, 1])
#guard verdict ncpSrc (o := envOrc [0, 7, 0]) == .ret 7
#guard verdict (without ncpSrc " nocreateundeforpoison") (o := envOrc [0, 7, 1]) == .other
-- A poison argument lifts the guarantee.
#guard verdict (ncpSrc.replace "i32 1)" "i32 poison)") (o := envOrc [0, 7, 1]) == .other

/-! ## Library calls LLVM does not recognise run as the built-in

A call that is `nobuiltin` (without a `builtin` call site), or made by a `"no-builtins"` or
`"no-builtin-<name>"` function, is not one LLVM recognises; that adds no UB, and the call reaches
the function linked under the name, which the semantics runs as the C library's (the named
assumption `library-linked`, docs: library functions, "Functions linked under a C library name"). So
the built-in runs: `memset` writes its zeros (an environment frame would answer `unsupported`, a
standard-library name without built-in semantics), and `memcpy`'s C17 UB holds. -/

def libRun (decl site caller : String) : String := s!"
declare ptr @memset(ptr, i32, i64){decl}
define i32 @main(){caller} \{
  %a = alloca i32
  store i32 7, ptr %a
  %r = call ptr @memset(ptr %a, i32 0, i64 4){site}
  %v = load i32, ptr %a
  ret i32 %v
}"
#guard [("", "", ""), (" nobuiltin", "", ""), ("", " nobuiltin", ""), (" nobuiltin", " builtin", ""),
    ("", "", " \"no-builtins\""), ("", " builtin", " \"no-builtins\""),
    ("", "", " \"no-builtin-memset\""), ("", "", " \"no-builtin-memcpy\"")].all
  fun (d, s, c) => verdict (libRun d s c) == .ret 0

/-- `memcpy` of overlapping ranges (C17 7.24.2.1p2): UB through the built-in, also when the call is
not one LLVM recognises. -/
def libOverlap (decl caller : String) : String := s!"
declare ptr @memcpy(ptr, ptr, i64){decl}
define i32 @main(){caller} \{
  %a = alloca [8 x i8]
  %b = getelementptr i8, ptr %a, i64 2
  %r = call ptr @memcpy(ptr %a, ptr %b, i64 4)
  ret i32 0
}"
#guard ["", " nobuiltin"].all fun d => ubWith "overlap" (libOverlap d "")
#guard ubWith "overlap" (libOverlap "" " \"no-builtins\"")

/-! ## Linkage and the held set

A symbol of `internal` or `private` linkage that nothing outside the module names is static
(`LangRef c46feed:224-227`): the environment cannot name it, so its block escapes only through its
address (`Addrs.named`, `Module.namedBlocks`, `Module.localGlobals`, `Module.localFns`). An argument
an external call does not capture is held while the call runs (`envHold`; `LangRef
c46feed:3914-3917`): the environment hands it to callbacks, writes it from the external calls they
make, and calls it back if it is a function; a pointer it derived from it is revoked when the call
returns. -/

/-- `@w`'s havoc candidates are the escaped writable blocks, in block order: `@S` (first) only when
the environment can name it, then `@G`. `extra` adds globals after them. -/
def linkSrc (linkage : String) (extra : String := "") : String := s!"
@S = {linkage} global i32 5
@G = global i32 7
{extra}
declare void @w()
define i32 @main() \{
  call void @w()
  %v = load i32, ptr @S
  ret i32 %v
}"
/-- The first byte answer writes 9, the others keep (then the return): it lands on `@S` exactly
when `@S` is a candidate. -/
def writeFirst : Orc := envOrc ([wr 9] ++ List.replicate 15 0)
-- `internal` and `private`: `@G` is the first candidate, so `@S` keeps 5; with every module block
-- escaping, `@S` would come first and hold 9.
#guard ["internal", "private"].all fun l => verdict (linkSrc l) (o := writeFirst) == .ret 5
#guard ["internal", "private"].all fun l => [0, 1, wr 9].all fun k =>
  verdict (linkSrc l) (o := envOrc [k, k, k, k, 0]) == .ret 5
-- External linkage: `@S` is the first candidate.
#guard verdict (linkSrc "") (o := writeFirst) == .ret 9
-- What names an `internal` `@S` anyway: its address stored in an external global (it escapes with
-- `@P`), a `weak` alias, an alias of a `getelementptr` of it, a chain of aliases written in either
-- order, `@llvm.used` and `@llvm.compiler.used`.
#guard ["@P = global ptr @S", "@A = weak alias i32, ptr @S",
    "@A = alias i8, getelementptr (i8, ptr @S, i64 0)",
    "@B = alias i32, ptr @A\n@A = internal alias i32, ptr @S",
    "@A = internal alias i32, ptr @S\n@B = alias i32, ptr @A",
    "@llvm.used = appending global [1 x ptr] [ptr @S], section \"llvm.metadata\"",
    "@llvm.compiler.used = appending global [1 x ptr] [ptr @S], section \"llvm.metadata\""].all
  fun x => verdict (linkSrc "internal" x) (o := writeFirst) == .ret 9
-- An `internal` alias names nothing.
#guard verdict (linkSrc "internal" "@A = internal alias i32, ptr @S") (o := writeFirst) == .ret 5

-- The blocks `Module.namedBlocks` gives: the null block, the globals and definitions not in the
-- linkage table, the declarations.
#guard Module.namedBlocks { localGlobals := [0], localFns := [1] }
    #[{ Ptr.null with blk := 5 }, { Ptr.null with blk := 6 }]
    #[{ Ptr.null with blk := 7 }, { Ptr.null with blk := 8 }] #[{ Ptr.null with blk := 9 }]
  == [0, 6, 7, 9]

/-- A function passed to an external call is a callback target during the call, whatever the
parameter's `captures`: an argument it does not capture is held (`envHold`), one it captures
escapes. The targets are in function order, `@cb` (function `0`) first: the answers are `@R`'s
4 bytes, a callback (`5`), the first target (`0`). `later` adds code after the call. -/
def cbArg (attr : String) (later : String := "") : String := s!"
@R = global i32 0
declare void @ext(ptr {attr})
declare void @w()
define internal void @cb() \{
  store i32 5, ptr @R
  ret void
}
define i32 @main() \{
  call void @ext(ptr @cb){later}
  %v = load i32, ptr @R
  ret i32 %v
}"
#guard ["captures(none)", "captures(address)", "captures(address_is_null)", ""].all fun a =>
  verdict (cbArg a) (o := envOrc [0, 0, 0, 0, 5, 0]) == .ret 5
-- At a later call (`@w`, no argument) `@cb` is a target only if the environment kept it: under
-- `captures(none)` and `captures(address_is_null)` the only target is `@main` (re-entered, its
-- calls return at once), so `@R` stays 0; under `captures(address)` the environment keeps its
-- address and may call it (`addrFnBlocks`); without the attribute it escaped.
def wLater : String := "\n  call void @w()"
def laterCall : Orc := envOrc [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0]
#guard ["captures(none)", "captures(address_is_null)"].all fun a =>
  verdict (cbArg a wLater) (o := laterCall) == .ret 0
#guard ["captures(address)", ""].all fun a => verdict (cbArg a wLater) (o := laterCall) == .ret 5

/-- An `internal` callee whose address no call passes is not a callback target: the only target is
`@main` (re-entered: its `@ext` returns at once), so `@R` stays 0. Once `@P`, an external global,
holds its address, it escapes and is the first target. -/
def cbInternal (extra : String) : String := s!"
@R = global i32 0
{extra}
declare void @ext()
define internal void @cb() \{
  store i32 5, ptr @R
  ret void
}
define i32 @main() \{
  call void @ext()
  %v = load i32, ptr @R
  ret i32 %v
}"
#guard verdict (cbInternal "") (o := callObs) == .ret 0
#guard verdict ((cbInternal "").replace "define internal" "define") (o := callObs) == .ret 5
#guard verdict (cbInternal "@P = global ptr @cb")
  (o := envOrc (List.replicate 12 0 ++ [5, 0])) == .ret 5

/-- **A static the call holds is handed to a callback**: `@S` (block 1)
is `@sort`'s argument. The answers: `@S`'s 4 bytes, a callback (`5`) into the first target
`@cb` (`0`), whose pointer argument is into block 1 (`1`, `1`) at offset 0 (`0`, `0`), not poison
(`0`); then `@S`'s 4 bytes and a return. `@cb` stores 9 there, whatever `@sort`'s `captures`. -/
def heldCb (attr : String) (after : String := "") : String := s!"
@S = internal global i32 5
@P = internal global ptr null
declare void @sort(ptr {attr}, ptr)
define void @cb(ptr %p) \{
  store i32 9, ptr %p
  store ptr %p, ptr @P
  ret void
}
define i32 @main() \{
  call void @sort(ptr @S, ptr @cb){after}
  %v = load i32, ptr @S
  ret i32 %v
}"
def heldCbOrc : Orc := envOrc [0, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0]
#guard ["captures(none)", "captures(address)", "captures(address_is_null)", ""].all fun a =>
  verdict (heldCb a) (o := heldCbOrc) == .ret 9
/-- The same with a stack block: `%a` (block 6) is held, so the callback gets a pointer into it;
before the held set, the same answers gave the callback a null pointer under the three forms
that do not capture. -/
def heldStack (attr : String) : String := s!"
declare void @sort(ptr {attr}, ptr)
define void @cb(ptr %p) \{
  store i32 9, ptr %p
  ret void
}
define i32 @main() \{
  %a = alloca i32
  store i32 5, ptr %a
  call void @sort(ptr %a, ptr @cb)
  %v = load i32, ptr %a
  ret i32 %v
}"
#guard ["captures(none)", "captures(address)", "captures(address_is_null)", ""].all fun a =>
  verdict (heldStack a) (o := envOrc [0, 0, 0, 0, 5, 0, 1, 6, 0, 0, 0]) == .ret 9
/-- **A pointer the environment derived from a held argument is revoked when the call returns**
(`LangRef c46feed:3909-3917`: "all access permissions are removed once the function returns"):
`@cb` stored it in `@P`; a store through it after `@sort` returns is UB. Without the attribute the
environment captured `@S`, so the pointer is fine. -/
def storeAfter : String := "\n  %q = load ptr, ptr @P\n  store i32 3, ptr %q"
#guard ["captures(none)", "captures(address)", "captures(address_is_null)"].all fun a =>
  ubWith "captures" (heldCb a storeAfter) (o := heldCbOrc)
#guard verdict (heldCb "" storeAfter) (o := heldCbOrc) == .ret 3
-- Without the call holding it (an `internal` `@S` passed to nothing), the pointer is null and the
-- callback's store is UB: the environment cannot name `@S`.
-- (`@S` is then no havoc candidate: the first answer is the action.)
#guard ubWith "null pointer dereference"
  ((heldCb "captures(none)").replace "call void @sort(ptr @S, ptr @cb)"
    "call void @sort(ptr null, ptr @cb)") (o := envOrc [5, 0, 1, 1, 0, 0, 0])

/-- **The external calls a callback makes see the outer call's arguments**: during `@inner`, called by `@cb` during `@outer`, `@S`, which `@outer` holds, is a havoc
candidate and is written through `other` (`wr 9` on its first byte). The answers: `@outer`'s
`@S` bytes, a callback into `@cb` (`5`, `0`); `@inner`'s `@S` bytes (`wr 9`, …) and a return;
`@outer`'s `@S` bytes and a return. -/
def nested (attr : String) (inner : String := "") : String := s!"
@S = internal global i32 5
declare void @outer(ptr {attr}, ptr)
declare void @inner(){inner}
define void @cb() \{
  call void @inner()
  ret void
}
define i32 @main() \{
  call void @outer(ptr @S, ptr @cb)
  %v = load i32, ptr @S
  ret i32 %v
}"
def nestedOrc : Orc := envOrc [0, 0, 0, 0, 5, 0, wr 9, 0, 0, 0, 0]
#guard ["captures(none)", ""].all fun a => verdict (nested a) (o := nestedOrc) == .ret 9
-- `@inner` may write only argument memory: `@S` is not its argument, so it keeps 5.
#guard verdict (nested "captures(none)" " memory(argmem: readwrite)") (o := nestedOrc) == .ret 5
-- After `@outer` returns, `@S` is no longer held: a call of `@inner` from `@main` cannot write it.
-- `@outer`'s candidates are `@S` and `@G`, `@inner`'s `@G` only, which the first answer writes.
def innerAfter : String := "
@S = internal global i32 5
@G = global i32 7
declare void @outer(ptr captures(none))
declare void @inner()
define i32 @main() {
  call void @outer(ptr @S)
  call void @inner()
  %v = load i32, ptr @S
  ret i32 %v
}"
#guard verdict innerAfter (o := envOrc [0, 0, 0, 0, 0, 0, 0, 0, 0, wr 9, 0, 0, 0, 0]) == .ret 5
#guard verdict innerAfter (o := envOrc [wr 9, 0, 0, 0, 0, 0, 0, 0, 0]) == .ret 9

/-- **A function an outer call holds is a callback target in the inner one**: during
`@inner`, called by `@cb2` during `@outer`, `@cb1`, `@outer`'s argument under `captures(none)`, is a
target. The targets are `@cb1`, `@cb2`, `@main`; the answers: `@R`'s bytes, a callback into `@cb2`
(`5`, `1`); `@inner`'s `@R` bytes, a callback into `@cb1` (`5`, `0`); then returns. -/
def nestedCb : String := "
@R = global i32 0
declare void @outer(ptr captures(none), ptr)
declare void @inner()
define internal void @cb1() {
  store i32 1, ptr @R
  ret void
}
define void @cb2() {
  call void @inner()
  ret void
}
define i32 @main() {
  call void @outer(ptr @cb1, ptr @cb2)
  %v = load i32, ptr @R
  ret i32 %v
}"
#guard verdict nestedCb (o := envOrc [0, 0, 0, 0, 5, 1, 0, 0, 0, 0, 5, 0]) == .ret 1

-- **A `readonly` holder does not let the environment write**: the blocks live frames hold for
-- writing (`envHeldBlocks … true`) leave out an entry whose frame root is `read` (`readonly`) or
-- `none` (`readnone`), and the frame's own arguments, which it writes through `argmem`; the root
-- sets it may use (`heldUsable`) likewise. A callback during a call with a `readonly` pointer
-- argument is refused when its callee may access memory (`callbackRefused?`), so in one thread no
-- external call runs while such a holder is live; another thread's may.
#guard envHeldBlocks [3] [(5, [.arg 3 0 .read]), (6, [.arg 3 1 .all]), (7, [.arg 3 2 .none])] true
  == [6]
#guard envHeldBlocks [3] [(5, [.arg 3 0 .read]), (6, [.arg 3 1 .all]), (7, [.arg 3 2 .none])]
  == [5, 6, 7]
#guard envHeldBlocks [3] [(6, [.arg 3 1 .all])] true (some 3) == []
-- An entry of an ended activation is not held.
#guard envHeldBlocks [] [(6, [.arg 3 1 .all])] == []
#guard heldArgs [{ captures := .none, readonly := true }, {}]
    [.ptr (.val ⟨5, 0, []⟩), .ptr (.val ⟨6, 0, []⟩)] == [(0, ⟨5, 0, []⟩, .read)]
#guard [true, false].all fun w => !heldUsable [3] none [{ id := 3 }] w [.arg 3 0 .none] &&
  heldUsable [3] none [{ id := 3 }] w [.arg 3 0 .all] &&
  !heldUsable [3] (some 3) [{ id := 3 }] w [.arg 3 0 .all] &&
  heldUsable [] none [{ id := 3 }] w [.arg 3 0 .none]
#guard heldUsable [3] none [{ id := 3 }] false [.arg 3 0 .read] &&
  !heldUsable [3] none [{ id := 3 }] true [.arg 3 0 .read]
-- A set whose `captures` right ended is no pointer the environment may use (`capturesRevoked`):
-- none after `captures(none)`, no store after `captures(read_provenance)`.
#guard [true, false].all fun w => !heldUsable [] none [] w [.arg 3 0 .none]
#guard heldUsable [] none [] false [.arg 3 0 .read] && !heldUsable [] none [] true [.arg 3 0 .read]

/-! ## The root sets the environment surely holds, and `initializes` (`envCandsExact`)

An environment access is judged UB only through the root sets of the pointers it surely may use:
the call's pointer arguments, the arguments live external calls hold, the rootless pointers of an
escaped block, and the pointers it loads at the step. One that breaks a rule, or changes a live
call's shadows, only through a pointer it may or may not hold (one it kept from an earlier step or
call, or produced from one of several) is `unsupported` (`envApproxWhy?`), after the step's
decided UB. An environment write through pointers all based on an `initializes` parameter marks
its bytes (LangRef `c46feed:1879-1880`); through pointers some based and some not, it is
`unsupported`. -/

/-- `@f`'s `initializes((0, 4))` parameter reaches `@ext`, which writes `%a`'s four bytes through
it; `%a` is not written otherwise, so its bytes not marked are poison after `@f`'s return.
`second` is `@f`'s and `@ext`'s second parameter, `%a` again. -/
def initEnvSrc (second : Bool) : String :=
  let q := if second then ", ptr %q" else ""
  let qt := if second then ", ptr" else ""
  let a := if second then ", ptr %a" else ""
  s!"
declare void @ext(ptr{qt})
define void @f(ptr initializes((0, 4)) %p{q}) \{
  call void @ext(ptr %p{q})
  ret void
}
define i32 @main() \{
  %a = alloca i32
  call void @f(ptr %a{a})
  %x = load i32, ptr %a
  ret i32 %x
}"

/-- `@ext` writes `7, 0, 0, 0` into `%a` (its four byte answers, then a return). -/
def writeInit : Orc := envOrc [wr 7, wr 0, wr 0, wr 0, 0]

-- Through `@f`'s parameter only, the environment's write marks the bytes: `@f`'s return keeps
-- them, rather than the return writing them poison. Without the write, poison.
#guard verdict (initEnvSrc false) (o := writeInit) == .ret 7
#guard verdict (initEnvSrc false) == .other
-- Through `%p` and an alias not based on it, the write marks the bytes or not by the pointer the
-- environment used: `unsupported`. Without the write, the bytes are poison either way.
#guard unsupportedWith "initializes: an external call writes block" (initEnvSrc true)
  (o := writeInit)
#guard verdict (initEnvSrc true) == .other

/-! ## `initializes` on an external call's argument: poison at its normal return

The bytes of the range that no store based on the argument marked are written poison when the
call returns (`envRelease`, `poisonInitializes`; LangRef `c46feed:1885-1886`); while it runs they
keep what was stored in them. `@cb` is called back from `@ext`: `@g` and `@R` (4 bytes each) are
the havoc candidates of each step (answers `0`), then `5` calls back and `0` picks `@cb`; the
second step returns. -/

/-- `@main` hands `@g` (holding `7`) to `@ext`, its parameter `initializes((0, 4))` under `attr`;
the callback runs `cb`, then `@main` returns `ret`. -/
def initCbSrc (attr cb ret : String) : String := s!"
@g = global i32 7
@R = global i32 0
declare void @ext(ptr{attr})
define void @cb() \{
{cb}
  ret void
}
define i32 @main() \{
  call void @ext(ptr @g)
  %v = load i32, ptr {ret}
  ret i32 %v
}"
def initCbOrc : Orc := envOrc [0, 0, 0, 0, 0, 0, 0, 0, 5, 0]
def initAttr : String := " initializes((0, 4))"
/-- The callback copies `@g` into `@R`. -/
def readG : String := "  %x = load i32, ptr @g\n  store i32 %x, ptr @R"

-- During the call `@g` keeps its `7`: the callback reads it, through a pointer not based on the
-- argument: the call does not poison the range at its first step.
#guard verdict (initCbSrc initAttr readG "@R") (o := initCbOrc) == .ret 7
#guard verdict (initCbSrc "" readG "@R") (o := initCbOrc) == .ret 7
-- At the return the unmarked bytes are poison; without the attribute `@g` keeps its `7`.
#guard verdict (initCbSrc initAttr readG "@g") (o := initCbOrc) == .other
#guard verdict (initCbSrc "" readG "@g") (o := initCbOrc) == .ret 7
-- The callback's store through `@g`, not based on the argument, marks nothing: the return writes
-- the bytes poison after the store, which does not keep its `5`. The control keeps it.
#guard verdict (initCbSrc initAttr "  store i32 5, ptr @g" "@g") (o := initCbOrc) == .other
#guard verdict (initCbSrc "" "  store i32 5, ptr @g" "@g") (o := initCbOrc) == .ret 5

/-- `@main` hands a fresh `%a` (holding `1`) to `@ext`, whose parameter is `initializes((0, 4))`
under `attr`; `%a` is the only havoc candidate. -/
def initFreshSrc (attr : String) : String := s!"
declare void @ext(ptr{attr})
define i32 @main() \{
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @ext(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}"

-- The environment's write through its argument (and the copy of it it captured) marks the bytes it
-- changes: the return keeps them (`1, 1, 1, 7`, little-endian). Changing only the first byte leaves
-- three bytes unmarked, poison at the return: its writes are seen by what changed (docs: attributes
-- and operand bundles, "The initializes attribute"), so rewriting `1, 0, 0, 0`'s zeros with zeros
-- marks nothing either.
#guard verdict (initFreshSrc initAttr) (o := envOrc [wr 7, wr 1, wr 1, wr 1, 0]) == .ret 0x01010107
#guard verdict (initFreshSrc initAttr) (o := envOrc [wr 7, 0, 0, 0, 0]) == .other
#guard verdict (initFreshSrc initAttr) (o := writeInit) == .other
#guard verdict (initFreshSrc "") (o := writeInit) == .ret 7
#guard verdict (initFreshSrc initAttr) == .other
#guard verdict (initFreshSrc "") == .ret 1
-- Into `@g`, a block the environment could name before the call, its write may go through a
-- pointer not based on the argument: whether the bytes are marked is not decided, `unsupported`.
#guard unsupportedWith "initializes: an external call writes block"
  (initCbSrc initAttr "" "@g") (o := envOrc [wr 9, wr 1, wr 1, wr 1])
#guard verdict (initCbSrc "" "" "@g") (o := envOrc [wr 9, wr 1, wr 1, wr 1]) == .ret 0x01010109

/-- `@f(ptr noalias %p, ptr %q)` stores through `%p`, then hands `arg` (`%q`, not based on `%p`, or
`%p`) to `@ext`, with the function attributes `mem` (`memory(none)` by default: it touches nothing
during the call; `memory(argmem: write)`: it may write its argument only), its parameter
`initializes((0, 4))` under `attr`; `@main` passes `%a` twice. -/
def initNoaliasSrc (attr arg : String) (mem : String := " memory(none)") : String := s!"
declare void @ext(ptr{attr}){mem}
define void @f(ptr noalias %p, ptr %q) \{
  store i32 1, ptr %p, align 4
  call void @ext(ptr {arg})
  ret void
}
define i32 @main() \{
  %a = alloca i32, align 4
  call void @f(ptr %a, ptr %a)
  ret i32 0
}"

-- The external's own `memory(none)` forbids writing the argument: LLVM's passes read the exit write
-- two ways (`StG.exitAt`), `unsupported`.
-- Under `memory(argmem: write)` the return's poison is a store through the argument
-- (`checkFinalize`): through `%q`, not based on `%p`, to the bytes `@f` modified through `%p`, UB
-- (`LangRef c46feed:1511-1514`); through `%p`, defined; without the attribute nothing is written.
#guard unsupportedWith "initializes: an exit write that a limit forbids" (initNoaliasSrc initAttr "%q")
#guard unsupportedWith "initializes: an exit write that a limit forbids" (initNoaliasSrc initAttr "%p")
#guard ubWith "noalias: a byte modified" (initNoaliasSrc initAttr "%q" " memory(argmem: write)")
#guard verdict (initNoaliasSrc initAttr "%p" " memory(argmem: write)") == .ret 0
#guard verdict (initNoaliasSrc "" "%q") == .ret 0

/-! ## `inrange` through the environment (`Root.envKeeps`) -/

/-- `@keep` captures a pointer into `@A` with the window `[0, 4)` (`inrange`, `win`); `@give`
returns a pointer into `@A` (answers `c = 1`, `x` the block, `y = 0`), through which `@main` stores
at offset 6, outside the window. The environment derived the pointer from the one it holds, so it
is derived from the `getelementptr` (`LangRef c46feed:13020-13023`). `@A` (8 bytes) is the havoc
candidate of both calls. -/
def inrEnv (win : String) : String := s!"
@A = internal global [8 x i8] zeroinitializer
declare void @keep(ptr)
declare ptr @give()
define i32 @main() \{
  call void @keep(ptr getelementptr inbounds {win}(i8, ptr @A, i64 0))
  %q = call ptr @give()
  %r = getelementptr i8, ptr %q, i64 6
  store i8 1, ptr %r
  ret i32 0
}"
/-- The answers: `@keep`'s havoc and return, `@give`'s havoc and return, its result into block `x`. -/
def inrOrc (x : Nat) : Orc := envOrc (List.replicate 9 0 ++ List.replicate 9 0 ++ [1, x, 0, 0, 0])
-- Some block answer reaches `@A`: the store is UB, outside the window it kept.
#guard (List.range 12).any fun x =>
  ubWith "inrange" (inrEnv "inrange(0, 4) ") (o := inrOrc x)
-- Without the window, no answer makes it UB: block `1` (`@A`) returns.
#guard (List.range 12).all fun x => !ubWith "inrange" (inrEnv "") (o := inrOrc x)
#guard ubWith "inrange" (inrEnv "inrange(0, 4) ") (o := inrOrc 1)
#guard verdict (inrEnv "") (o := inrOrc 1) == .ret 0

/-! ## Controls that must stay defined -/

/-- The C++ by-value return (NRVO): an `sret noalias` slot handed to a constructor that keeps it
and writes it. Only pointers based on the parameter reach the environment, so even the exact
`noalias` check finds nothing. -/
def nrvo : String := include_str "env_nrvo.ll"
#guard verdict nrvo { noaliasExact := true } (envOrc [wr 7, wr 0, wr 0, wr 0, 0]) == .ret 7
#guard verdict nrvo {} (envOrc [wr 7, wr 0, wr 0, wr 0, 0]) == .ret 7

/-! ## The bookkeeping on concrete inputs -/

/-- A live activation `1`, and a pointer into block `5` carrying its parameter `0`'s root. -/
def act1 : List Act := [{ id := 1 }]
def rooted : Ptr := ⟨5, 0, [Root.arg 1 0]⟩
-- A rooted pointer gives its block an entry; a pointer without a root into it then adds `[]`.
#guard heldAdd [] act1 Mem.empty.meta? [] 5 rooted.tags == [(5, [Root.arg 1 0])]
#guard heldAdd [] act1 Mem.empty.meta? [(5, [Root.arg 1 0])] 5 [] == [(5, []), (5, [Root.arg 1 0])]
-- A pointer without a root into a block without entries changes nothing (`StG.heldOf`).
#guard heldAdd [] act1 Mem.empty.meta? [(5, [Root.arg 1 0])] 6 [] == [(5, [Root.arg 1 0])]
-- The root of an ended activation is dropped unless its `captures` withdrew a right.
#guard heldAdd [] [] Mem.empty.meta? [] 5 rooted.tags == []
#guard heldAdd [] [] Mem.empty.meta? [] 5 [Root.arg 1 0 .none] == [(5, [Root.arg 1 0 .none])]
-- An `inrange` window is kept (`Root.envKeeps`): a pointer derived from the one the environment
-- holds is still derived from the `getelementptr`.
#guard heldAdd [] act1 Mem.empty.meta? [] 5 [Root.inr 0 8] == [(5, [Root.inr 0 8])]
-- A block the environment can name (`Addrs.named`) gets `[]` with its first entry: the pointers
-- without a root it holds through the name. A static block it cannot name gets none, whatever its
-- kind (block 0, the null block, is a constant): no rootless entry beside the rooted one, which
-- made a `noalias` access through the rooted pointer UB (`checkEnvAccess` is demonic).
#guard heldAdd [0] act1 Mem.empty.meta? [] 0 rooted.tags == [(0, [Root.arg 1 0]), (0, [])]
#guard heldAdd [] act1 Mem.empty.meta? [] 0 rooted.tags == [(0, [Root.arg 1 0])]
-- A pointer the environment produced (`Root.env`) stands for the root sets it holds for the
-- block, with its own other roots (`rootSetsIn`); with none held, for its own roots only.
#guard rootSetsIn [(5, [Root.arg 1 0]), (5, [])] Mem.empty.meta? ⟨5, 0, [Root.env]⟩ ==
  [[Root.arg 1 0], []]
#guard rootSetsIn [(5, [Root.arg 1 0])] Mem.empty.meta? ⟨5, 0, [Root.arg 2 0, Root.env]⟩ ==
  [[Root.arg 2 0, Root.arg 1 0]]
#guard rootSetsIn [] Mem.empty.meta? ⟨5, 0, [Root.env]⟩ == [[]]
-- The rights on the location kinds no block holds: `none` excludes any access, `read` a write;
-- under `write` a read is allowed (it reads poison).
#guard Access.excludes .none .read && Access.excludes .read .write &&
  Access.excludes .read .readwrite
#guard !Access.excludes .write .read && !Access.excludes .read .read &&
  !Access.excludes .none .none

end LLVM2Lean.Tests.IR.Sem.Pairs.Env
