import LLVM2Lean.IR.Sem.HeapClass

/-!
# Resolving a pointer without provenance at its use

(provenance through integers; docs: pointers, "Resolving a pointer made from an integer")

An `inttoptr` result `noprov a res sole` is resolved at its use (an access, a `free` or `realloc`,
a memory intrinsic) by _exposure_, LLVM's reading where LangRef's two readings name different
blocks (ledger row R36; docs: readings of LangRef, "No provenance from integers"): a pointer made
from an integer may carry the provenance of a block whose address was exposed, by a `ptrtoint`
(`exposeR`; a `ptrtoaddr` exposes nothing, `LangRef c46feed:13563`) or by reaching the
environment, which may expose it (`BlockMeta.escaped`), and of no other block. LLVM's interpreter
runs a stricter form of it (`tools/llubi/lib/Interpreter.cpp:2665-2693`, `Context.cpp:1036-1120` at
`llvmorg-23.1.6`): an exposure counts only if made before the cast, and a cast binds to the one
block its first access reaches (below). BasicAA reads an `inttoptr` as an escape source, so that
InstCombine and GVN forward a store across one into a block whose address was never exposed
(`lib/Analysis/AliasAnalysis.cpp:956-957`; corpus case `c91`), where the data flow of "based on"
(`LangRef c46feed:3869-3871`) would make the store reach it.

1. the UB the address alone decides comes first, as for every such pointer (`Mem.noprovAccess`:
   address 0, an alignment the address does not satisfy, a range that wraps); the use's own code
   raises it, since the pointer then stays unresolved;
2. then, among the blocks whose range `[base, base + size)` holds the address (`StG.blocksAt`), the
   one that holds it (`StG.holds`: alive, or dead by `lifetime.end` in a frame of the running
   thread, not freed and not of an ended frame) and whose address was exposed before the cast
   resolves the use, at offset `a - base`, with the normal checks, an access's alignment being the
   address's (step 1), not the block's rule: the pointer is not based on the block's alignment, and
   `std::align`'s rounding is defined on every layout.
   Four cases stay `unsupported`: a stack or heap block in a module with a definition that is not
   `optnone` (`StG.exposureStands`: the passes move the casts, below), a block that does not also
   hold the cast's address
   (`StG.holdsCast`, `I2PStamp.addr`: llubi binds each cast to the one block its first access reaches, and every
   pointer derived from it must stay in that block, `Context.cpp:1080-1094`, which the stamp does
   not follow; case `c96`), a live activation's parameter shadow on the block (any provenance
   exposed for a parameter's block could be the one used, and the parameter's rules would then
   judge the access), and a data-flow contributor `res` into the block that carries a root (`q.tags
   ≠ []`: an `inrange` window or an anchor the exposed provenance does not have);
3. a block that holds the address but was not exposed before the cast, or only freed blocks and
   blocks of ended frames, make the use UB (`PPtr.unexposedIn`; llubi's "nullary provenance");
4. an address no block of the module holds stays `unsupported`: memory the environment may have
   mapped (`LangRef c46feed:3853-3855`), which llubi, having no environment, cannot see.

An exposure counts only if made before the cast, which records the blocks exposed by then
(`I2PStamp`, `PPtr.stampR`). BasicAA reads an `inttoptr` as an escape source and asks whether the
block was captured before it (`lib/Analysis/BasicAliasAnalysis.cpp:1691-1698` at `llvmorg-23.1.6`),
so GVN forwards a value stored before a store through the pointer to a load after it when the block
was exposed only after the cast (case `c95`); llubi stamps each wildcard provenance with the
exposures made by then (`Context.cpp:1074-1079`, `:1123-1130`). A pointer read back from memory
keeps no stamp, its bytes being data: its use is UB where no block that holds the address is
exposed now, and `unsupported` where one is, its cast's exposures being unknown.

LLVM's passes read `inttoptr` and `ptrtoint` as pure (ledger R36; cases
`corpus/llvm-readings/c104-int-provenance-cast-pure.ll` and `c108-int-provenance-moved.ll`, at
`llvmorg-23.1.6`): EarlyCSE merges a cast with an equal earlier one
(`lib/Transforms/Scalar/EarlyCSE.cpp:141-146`) and GVN numbers casts like any pure expression
(`lib/Transforms/Scalar/GVN.cpp:695-697`), so a cast made after an exposure becomes one made
before it; LICM hoists a cast above an exposure in its loop and sinks out of the loop a
`ptrtoint` the loop does not use (`lib/Transforms/Scalar/LICM.cpp:606-610`, `:927-932`); GVN's
equality propagation gives a cast an older equal integer (`GVN.cpp:3100-3200`); InstCombine
deletes a `ptrtoint` whose result is unused; and inlining carries each of these across functions.
BasicAA then reads the cast as not reaching a block captured only after it
(`lib/Analysis/BasicAliasAnalysis.cpp:1691-1698`), and the optimised module returns what the
exposure the source made would forbid. So exposure's answer into a stack or heap block is
`unsupported` unless every definition of the module is `optnone` (`StG.exposureStands`,
`Addrs.allOptnone`), a module LLVM's function passes never touch, such as Clang's `-O0` output,
which marks every definition `noinline optnone`: no function pass runs on such a definition
(`lib/Passes/StandardInstrumentations.cpp:1039-1046`), nothing is inlined into it
(`lib/Analysis/InlineCost.cpp:3234`) or out of it (it is `noinline`, `LangRef c46feed:2600-2612`).
One `optnone` function is not enough: the exposure the answer relies on may sit in another one,
whose dead `ptrtoint` InstCombine deletes (`c108`'s `xfn_optnone`). A global's, a constant's or a
function's block keeps the answer: BasicAA orders captures only for an `alloca`, a `noalias`
call's result and a `noalias` or `byval` argument (`lib/Analysis/AliasAnalysis.cpp:921-923`,
`BasicAliasAnalysis.cpp:225-228`), so moving a cast around such a block's exposure changes no
answer. The refusal's excess: a run whose cast and exposure no pass would move (an integer
through memory, a call, a `phi`; a function without loops or equality tests) is refused too.
UB by exposure (step 3) is unchanged.

Blocks of the module do not overlap while alive (`Layout.Admissible`), and llubi never places one's
one-past address at the next one's start (`Context.cpp:1001-1003`): a use resolves by its own
address, so that corner never meets here. `getelementptr inbounds` off such a pointer is still judged
by data flow (`gep`): against the resolved contributor's block when it is the only one (`sole`;
`inboundsNoprov`), and `unsupported` where no contributor is known (an integer read from memory),
where several contribute, and on that block's boundary, even where exposure names one block (llubi
judges it against the object exposure picks, `Context.cpp:825-848`; an open item). A call resolves
its callee by address (`Callee.resolve`); with `call`, a use keeps the data-flow resolution of 0.2.0
(`resolveOff`).

Only the state is read: the block records as the access policy reads them (`HeapReg.recsList`,
`HeapReg.recsOf`) and the live activations (`HeapReg.liveActs`), and a use the address alone makes
UB reads nothing (`PPtr.resolveR_of_ub`). A heap whose state does not see every thread's `free` and
end of a block (`HeapReg.recsAll`), or that does not list its records, resolves nothing and makes
nothing UB (`StG.blocksAt`): the guessing heap's thread part in a module that spawns, whose records
hold the running thread's own actions and which reads another thread's `free` from the log; the
poisoning heap; a launch's heap. On the whole memory, alone or under the registry (`WithReg`), it
is exact.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-- **Some live activation may have a parameter shadow on block `b`** (`ParamShadow.blk`), in this
thread or another (`HeapReg.liveActs`); any block may when the state does not hold every thread's
live activations (`HeapReg.actsAll`). -/
def StG.shadowsBlk {H : Type} [HeapReg H] (s : StG H) (b : BlockId) : Bool :=
  !HeapReg.actsAll s.mem || (HeapReg.liveActs s.mem s.acts).any fun a => a.params.any (·.blk == b)

/-- **Block `b`'s record, where the state sees every thread's `free` and end of a block**
(`HeapReg.recsOf`, `HeapReg.recsAll`): `none` where it does not. -/
def StG.recFor {H : Type} [HeapReg H] (s : StG H) (b : BlockId) : Option BlockMeta :=
  if HeapReg.recsAll s.mem then HeapReg.recsOf s.mem b else none

/-- **The blocks whose range holds the address `a`** (`[base, base + size)`, so never a block of
size 0: a function's, a declaration's, a label's), with their records, where the state sees every
thread's `free` and end of a block (`HeapReg.recsAll`) and the heap lists its records
(`HeapReg.recsList`); `none` otherwise. Blocks do not overlap (`Layout.Disjoint`), so there is at
most one, live or not. -/
def StG.blocksAt {H : Type} [HeapReg H] (s : StG H) (a : BitVec 64) :
    Option (List (BlockId × BlockMeta)) :=
  if HeapReg.recsAll s.mem then
    (HeapReg.recsList s.mem).map fun rs =>
      rs.filter fun (_, k) => decide (k.addr.toNat ≤ a.toNat) && decide (a.toNat < k.addr.toNat + k.size)
  else none

/-- **The offset into `q.blk` at which a call through the address `a` resolves by data flow**, the
resolution of 0.2.0 kept for a use with `call` (module docstring), from `q.blk`'s record `k?` (`HeapReg.recsOf`), `sh` whether a live parameter
shadow sits on it, `call` for a call (the address must be the block's base): `none` when it does not
resolve. The address-only UB is tested before (`PPtr.resolveR`). -/
def resolveOff (a : BitVec 64) (q : Ptr) (k? : Option BlockMeta) (sh call : Bool) :
    Option (BitVec 64) :=
  match k? with
  | some k =>
    if q.tags.isEmpty && q.blk != 0 && !sh && k.live == .alive &&
        (if call then a == k.addr
         else decide (k.addr.toNat ≤ a.toNat) && decide (a.toNat < k.addr.toNat + k.size)) then
      some (a - k.addr)
    else none
  | none => none

/-- **The pointers to code at address `a`**: those of the functions, declarations and label
addresses (`Addrs.codeList`) whose block's base address is `a`, from the state's records
(`HeapReg.recsOf`), where the state sees every block (`HeapReg.recsAll`); `none` otherwise. LLVM's
interpreter resolves a callee and an `indirectbr` target so, by the address alone
(`tools/llubi/lib/Context.cpp:1133-1150` at `llvmorg-23.1.6`): a pointer without provenance at
that address designates the code at it (`Addrs.codeAt` of the pointer found; docs: calls,
"Function pointers and code blocks"). Blocks of size 0 overlap nothing (`Layout.Disjoint`), so two
may share an address: the list then has both. -/
def StG.codePtrsAt {H : Type} [HeapReg H] (s : StG H) (a : BitVec 64) : Option (List Ptr) :=
  if HeapReg.recsAll s.mem then
    some (s.addrs.codeList.filterMap fun (_, p) =>
      if ((HeapReg.recsOf s.mem p.blk).map (·.addr + p.off)) == some a then some p else none)
  else none

/-- **Block `b`, of record `k`, holds its address for a pointer made from an integer** (module
docstring, step 2): while it is allocated, alive or dead by `lifetime.end` in a frame of the
running thread (`HeapView.ownStack`; a load from it reads poison, `LangRef c46feed:3830-3832`, and
llubi keeps the object: corpus `prv_lifetime_load`, `ret 0`); not once freed, nor once its frame
ended (`Mem.endAll`: llubi reports the round trip of a returned frame's address as nullary
provenance in a run). `none` where the heap cannot tell: a dead `alloca` off the
running thread's frames in a heap other threads' stacks share (`HeapReg.oneStack`), another
thread's outside its lifetime or one its frame's end left dead. -/
def StG.holds {H : Type} [HeapReg H] (s : StG H) (b : BlockId) (k : BlockMeta) : Option Bool :=
  match k.live with
  | .alive => some true
  | .dead =>
    if HeapView.ownStack s.mem b then some true
    else if HeapReg.oneStack s.mem then some false
    else none
  | .freed => some false

/-- **The block among `bs` that holds the address** (`StG.holds`), if exactly one does and every
other is known not to: live blocks do not overlap (`Layout.Admissible`), but a dead one's range
may meet another's. -/
def StG.holder {H : Type} [HeapReg H] (s : StG H) (bs : List (BlockId × BlockMeta)) :
    Option (BlockId × BlockMeta) :=
  if bs.any fun (b, k) => s.holds b k == none then none else
  match bs.filter fun (b, k) => s.holds b k == some true with
  | [x] => some x
  | _ => none

/-- **What an `inttoptr` at address `a` records on the state `s`** (`I2PStamp`; module docstring):
the blocks whose address was exposed by then (`BlockMeta.escaped`), and `a`. `none` at address 0,
which decides every use alone (`Mem.noprovAccess`; `free` and `realloc` read it as null), and where
the state does not list every block's record (`HeapReg.recsAll`, `HeapReg.recsList`): such a heap
resolves nothing (`StG.blocksAt`). -/
def StG.i2pStamp {H : Type} [HeapReg H] (s : StG H) (a : BitVec 64) : Option I2PStamp :=
  if a == 0 || !HeapReg.recsAll s.mem then none
  else (HeapReg.recsList s.mem).map fun rs => ⟨(rs.filter (·.2.escaped)).map (·.1), a⟩

/-- **An `inttoptr` result with what its cast saw** (`StG.i2pStamp`): a pointer without provenance
takes the state's stamp; any other pointer is unchanged. -/
def PPtr.stampIn {H : Type} [HeapReg H] (s : StG H) : PPtr → PPtr
  | .noprov a r sl _ => .noprov a r sl (s.i2pStamp a)
  | p => p

/-- **Block `b` (record `k`) holds the cast's address `c`** (`I2PStamp.addr`; module docstring,
step 2): `c` is in its range `[base, base + size)`, or is its end and no other block's closed range
holds `c` (at one block's end and the next one's start, `c` could be either's). -/
def StG.holdsCast {H : Type} [HeapReg H] (s : StG H) (b : BlockId) (k : BlockMeta) (c : BitVec 64) :
    Bool :=
  (decide (k.addr.toNat ≤ c.toNat) && decide (c.toNat < k.addr.toNat + k.size)) ||
    (decide (c.toNat = k.addr.toNat + k.size) &&
      (HeapReg.recsList s.mem).all fun rs => rs.all fun (b', k') => b' == b ||
        !(decide (k'.addr.toNat ≤ c.toNat) && decide (c.toNat ≤ k'.addr.toNat + k'.size)))

/-- **Exposure may answer for block `k`** (module docstring, step 2) on the state `s`: always for a
global's, a constant's or a function's block, whose capture BasicAA never orders
(`lib/Analysis/BasicAliasAnalysis.cpp:225-228` at `llvmorg-23.1.6`); for a stack or heap block
only where every definition of the module is `optnone` (`Addrs.allOptnone`), since elsewhere the
passes read the casts as pure and move them across the exposure (ledger R36, case `c108`). -/
def StG.exposureStands {H : Type} (s : StG H) (k : BlockMeta) : Bool :=
  match k.kind with
  | .stack | .heap _ => s.addrs.allOptnone
  | .global | .const | .func => true

/-- **Exposure's answer for a use through the address `a`** (module docstring, step 2) on the state
`s`: the pointer into the block that holds `a` (`StG.holder`) and was exposed when its cast stamped
`st` (`I2PStamp`; never for a pointer without a stamp) and also holds the cast's address, at
offset `a - base`, unless a live parameter shadow sits on it, the data-flow contributor `r` into
it carries a root, or the passes may have moved the cast (`StG.exposureStands`). -/
def StG.exposedRes {H : Type} [HeapReg H] (s : StG H) (a : BitVec 64) (r : Option Ptr)
    (st : Option I2PStamp) : Option Ptr :=
  match (s.blocksAt a).bind s.holder with
  | some (b, k) =>
    if k.escaped && s.exposureStands k && !s.shadowsBlk b &&
        (r.all fun q => q.blk != b || q.tags.isEmpty) &&
        st.any (fun t => t.exposed.contains b && s.holdsCast b k t.addr) then
      some ⟨b, a - k.addr, []⟩
    else none
  | none => none

/-- **The use through the address `a` is UB by exposure** (module docstring, step 3): blocks of the
module have `a` in their range, each known to hold it or not (`StG.holds`), and none that holds it
had its address exposed when the cast stamped `st` (now, for a pointer without a stamp). -/
def StG.unexposedAt {H : Type} [HeapReg H] (s : StG H) (a : BitVec 64) (st : Option I2PStamp) :
    Bool :=
  match s.blocksAt a with
  | some bs =>
    !bs.isEmpty && bs.all (fun (b, k) => s.holds b k != none) &&
      !bs.any fun (b, k) => s.holds b k == some true && k.escaped && st.all (·.exposed.contains b)
  | none => false

/-- **The use of `p` for `n` bytes at alignment `al` is UB by exposure** (`StG.unexposedAt`), after
the address-only UB, which comes first (`Mem.noprovAccess`); never for a call (`call`), nor for a
pointer with provenance. -/
def PPtr.unexposedIn {H : Type} [HeapReg H] (p : PPtr) (s : StG H) (n al : Nat)
    (call : Bool := false) : Bool :=
  match p with
  | .noprov a _ _ st =>
    !call && (Mem.noprovAccess a n al matches .unsupported _) && s.unexposedAt a st
  | _ => false

/-- **`PPtr.resolveR`'s answer on the state `s`** where the use is not UB by exposure
(`PPtr.unexposedIn`): the pointer and the alignment the use runs with (`Logic.resolveR_run` at the
whole memory). -/
def PPtr.resolveIn {H : Type} [HeapReg H] (p : PPtr) (s : StG H) (n al : Nat)
    (call : Bool := false) : PPtr × Nat :=
  match p with
  | .noprov a r sl st =>
    if Mem.noprovAccess a n al matches .unsupported _ then
      if call then
        match r with
        | some q =>
          match resolveOff a q (s.recFor q.blk) (s.shadowsBlk q.blk) true with
          | some off => (.val ⟨q.blk, off, []⟩, 1)
          | none => (.noprov a r sl st, al)
        | none => (.noprov a r sl st, al)
      else
        match s.exposedRes a r st with
        | some q => (.val q, 1)
        | none => (.noprov a r sl st, al)
    else (.noprov a r sl st, al)
  | .val q => (.val q, al)
  | .poison => (.poison, al)

/-- What a use through a pointer without provenance that exposure makes UB reports. -/
def nullaryMsg : String :=
  "a pointer without provenance used where no live block whose address was exposed holds its \
  address (nullary provenance)"

section
variable {H : Type} [LHeap H] [Who]

/-- **A pointer at its use** (module docstring): for a use of `n` bytes at alignment `al` (a call
when `call`), UB where exposure makes it so (`PPtr.unexposedIn`), else the pointer into the exposed
block and the alignment `1` its block check is left with (the address passed step 1), or the pointer
and the alignment unchanged (`PPtr.resolveIn`). Only a pointer without provenance at an address
that decides no UB alone (`Mem.noprovAccess`) reads anything: the state's block records and live
activations. -/
def PPtr.resolveR (p : PPtr) (n al : Nat) (call : Bool := false) : MG H (PPtr × Nat) :=
  match p with
  | .noprov a r sl ts =>
    if Mem.noprovAccess a n al matches .unsupported _ then do
      let st ← get
      if (PPtr.noprov a r sl ts).unexposedIn st n al call then ub nullaryMsg
      else pure ((PPtr.noprov a r sl ts).resolveIn st n al call)
    else pure (.noprov a r sl ts, al)
  | .val q => pure (.val q, al)
  | .poison => pure (.poison, al)

/-- `PPtr.resolveR`'s pointer alone, for a use whose alignment is 1 (memory intrinsics, `free`,
`realloc`, calls). -/
def PPtr.resolveP (p : PPtr) (n : Nat) (call : Bool := false) : MG H PPtr := do
  return (← p.resolveR n 1 call).1

/-- **`PPtr.stampIn` on the current state**: what an `inttoptr` runs at the cast. -/
def PPtr.stampR (p : PPtr) : MG H PPtr := do
  return p.stampIn (← get)

end

/-- **Exposure resolves to a pointer without a root.** -/
theorem StG.exposedRes_eq {H : Type} [HeapReg H] {s : StG H} {a : BitVec 64} {r : Option Ptr}
    {st : Option I2PStamp} {q : Ptr} (h : s.exposedRes a r st = some q) : q = ⟨q.blk, q.off, []⟩ := by
  unfold StG.exposedRes at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- **A resolved pointer is the pointer itself, or one into a block without a root.** -/
theorem PPtr.resolveIn_fst {H : Type} [HeapReg H] (p : PPtr) (s : StG H) (n al : Nat)
    (c : Bool) :
    (p.resolveIn s n al c).1 = p ∨
      ∃ b off, (p.resolveIn s n al c).1 = .val ⟨b, off, []⟩ := by
  cases p with
  | val q => exact .inl rfl
  | poison => exact .inl rfl
  | noprov a r sl st =>
    unfold PPtr.resolveIn
    cases hn : Mem.noprovAccess a n al <;> simp only [hn, ↓reduceIte] <;>
      first
      | exact .inl rfl
      | skip
    all_goals
      cases c with
      | true =>
        cases r with
        | none => exact .inl rfl
        | some q =>
          simp only [↓reduceIte]
          cases resolveOff a q (s.recFor q.blk) (s.shadowsBlk q.blk) true with
          | some off => exact .inr ⟨_, _, rfl⟩
          | none => exact .inl rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h : s.exposedRes a r st with
        | some q => exact .inr ⟨q.blk, q.off, congrArg PPtr.val (StG.exposedRes_eq h)⟩
        | none => exact .inl rfl

/-- **A resolved pointer carries no root**, unless it is the pointer itself. -/
theorem PPtr.resolveIn_untagged {H : Type} [HeapReg H] {p : PPtr} {s : StG H} {n al : Nat}
    {c : Bool} (hp : ∀ r, p = .val r → r.tags = []) :
    ∀ r, (p.resolveIn s n al c).1 = .val r → r.tags = [] := by
  intro r hr
  rcases p.resolveIn_fst s n al c with h | ⟨b, off, h⟩
  · rw [h] at hr; exact hp r hr
  · rw [h] at hr; cases hr; rfl

@[simp] theorem PPtr.resolveR_val {H : Type} [LHeap H] [Who] (q : Ptr) (n al : Nat) (c : Bool) :
    ((PPtr.val q).resolveR n al c : MG H (PPtr × Nat)) = pure (.val q, al) := rfl

/-- **A pointer resolved at its use runs to its answer on the state** (`PPtr.resolveIn`), which it
leaves unchanged, where exposure does not make the use UB (`PPtr.unexposedIn`). -/
theorem PPtr.resolveR_run {H : Type} [LHeap H] [Who] (p : PPtr) (n al : Nat) (c : Bool)
    (o : Orc) (s : StG H) (hx : p.unexposedIn s n al c = false) :
    (p.resolveR n al c : MG H (PPtr × Nat)).run o s = .ret [] (.ok (p.resolveIn s n al c), s) := by
  cases p with
  | val q => rfl
  | poison => rfl
  | noprov a r sl st =>
    unfold PPtr.resolveR PPtr.resolveIn
    cases hn : Mem.noprovAccess a n al <;> simp only [hn, ↓reduceIte] <;>
      first
      | rfl
      | (rw [SemM.run_bind]; show (T.ret [] (Except.ok s, s) >>= _) = _
         simp only [T.ret_bind] at *
         first | (simp [hx]; done) | (simp [hx]; rfl))

/-- **A use exposure makes UB fails with `nullaryMsg`**, the state unchanged. -/
theorem PPtr.resolveR_run_ub {H : Type} [LHeap H] [Who] (p : PPtr) (n al : Nat) (c : Bool)
    (o : Orc) (s : StG H) (hx : p.unexposedIn s n al c = true) :
    (p.resolveR n al c : MG H (PPtr × Nat)).run o s = .ret [] (.error (.ub nullaryMsg), s) := by
  cases p with
  | val q => cases hx
  | poison => cases hx
  | noprov a r sl st =>
    have hn : (Mem.noprovAccess a n al matches .unsupported _) = true := by
      simp only [PPtr.unexposedIn, Bool.and_eq_true] at hx; exact hx.1.2
    unfold PPtr.resolveR
    simp only [hn, ↓reduceIte]
    rw [SemM.run_bind]; show (T.ret [] (Except.ok s, s) >>= _) = _
    first | (simp [hx]; done) | (simp [hx]; rfl)

/-- **A pointer with provenance is its own resolution** (`PPtr.resolveP`). -/
@[simp] theorem PPtr.resolveP_val {H : Type} [LHeap H] [Who] (q : Ptr) (n : Nat) (c : Bool) :
    ((PPtr.val q).resolveP n c : MG H PPtr) = pure (.val q) := by
  simp [PPtr.resolveP]

@[simp] theorem PPtr.resolveR_poison {H : Type} [LHeap H] [Who] (n al : Nat) (c : Bool) :
    (PPtr.poison.resolveR n al c : MG H (PPtr × Nat)) = pure (.poison, al) := rfl

/-- **A use the address alone makes UB reads nothing**: the pointer and the alignment come back
unchanged (`Mem.noprovAccess` is then UB, not `unsupported`). -/
theorem PPtr.resolveR_of_ub {H : Type} [LHeap H] [Who] {p : PPtr} {n al : Nat} {c : Bool}
    (h : ∀ a r s st, p = .noprov a r s st → ∃ why, Mem.noprovAccess a n al = .ub why) :
    (p.resolveR n al c : MG H (PPtr × Nat)) = pure (p, al) := by
  cases p with
  | val q => rfl
  | poison => rfl
  | noprov a r s st =>
    obtain ⟨why, hw⟩ := h a r s st rfl
    simp only [PPtr.resolveR, hw]
    rfl

/-- `Mem.noprovAccess` of kind UB is UB. -/
theorem noprovAccess_ub {a : BitVec 64} {n al : Nat} (h : (Mem.noprovAccess a n al).kind = .ub) :
    ∃ why, Mem.noprovAccess a n al = .ub why := by
  revert h
  unfold Mem.noprovAccess
  split
  · exact fun _ => ⟨_, rfl⟩
  · split
    · exact fun _ => ⟨_, rfl⟩
    · split
      · exact fun _ => ⟨_, rfl⟩
      · intro h; cases h

/-- **An address without provenance whose load fails with UB fails by the address alone**
(`Mem.noprovAccess`): the space check's own failure is `unsupported`. -/
theorem Mem.noprov_ub_of_loadViaIn {rd : Mem.Rd} {m : Mem} {sp : AccSpace} {t : Ty}
    {a : BitVec 64} {r : Option Ptr} {s : Bool} {st : Option I2PStamp} {al : Nat} {e : Outcome}
    (hf : Mem.loadViaIn rd m sp t (.noprov a r s st) al = .error e) (he : e.kind = .ub) :
    ∃ why, Mem.noprovAccess a t.storeSize al = .ub why := by
  have hx : e = Mem.noprovAccess a t.storeSize al ∨ e.kind = .unsupported := by
    unfold Mem.loadViaIn at hf
    split at hf
    · left
      simp only [Mem.loadIn, Mem.deref, bind, Except.bind] at hf
      injection hf with hf; exact hf.symm
    · simp only [Mem.spaceCheckIn, bind, Except.bind] at hf
      split at hf
      · right
        rename_i err heq
        injection hf with hf
        rw [← hf]
        split at heq
        · injection heq with heq; rw [← heq]; rfl
        · cases heq
      · left
        simp only [Mem.loadIn, Mem.deref, bind, Except.bind] at hf
        injection hf with hf; exact hf.symm
  rcases hx with rfl | hk
  · exact noprovAccess_ub he
  · rw [hk] at he; cases he

/-- **The same for a read-modify-write's check** (`Mem.rmwCheckIn`). -/
theorem Mem.noprov_ub_of_rmwCheckIn {rd : Mem.Rd} {t : Ty} {a : BitVec 64} {r : Option Ptr}
    {s : Bool} {st : Option I2PStamp} {al : Nat} {e : Outcome}
    (hf : Mem.rmwCheckIn rd t (.noprov a r s st) al = .error e)
    (he : e.kind = .ub) : ∃ why, Mem.noprovAccess a t.storeSize al = .ub why := by
  simp only [Mem.rmwCheckIn, Mem.deref, bind, Except.bind] at hf
  injection hf with hf
  subst hf
  exact noprovAccess_ub he

end LLVM2Lean.IR
