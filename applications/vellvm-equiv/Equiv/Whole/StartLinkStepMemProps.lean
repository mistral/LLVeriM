import Equiv.Whole.StartLinkExtra
import Equiv.Whole.StartLinkLoadStorePair
import Equiv.Whole.StartLinkStepMemDefs

/-!
# The `.mem` arm's read-site and fast-path `Prop`s, outside `StartLinkStepKit`

`PairEB`, `accessFreeL_stmt` (with `accessFreeU_of_rel`, `accessFree_pair`), `byteReadReach_stmt`
and `RdLoad`, so that the `.env` arms (`puts`'s `RdCStr`) and their discharge import them with
`StartLinkRel` and `StartLinkLoadStorePair` only, not `StartLinkStepKit`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkStepMem
open Equiv.Whole.StartLinkRel
set_option autoImplicit false

/-- The pair predicate of `stepSim_stmt` with `ExtraBound` on the linked side. -/
def PairEB (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc)
    (xU xL : MCfg) : Prop :=
  ReachPair m lm f args o (withStart (startOf m lm file) o) xU xL ∧
    ExtraBound m lm xL

/-! ## The fast path (`accessFree`, the `load`/`store` arms' `checkInstEffect`) -/

/-- **`accessFreeL_stmt`** (internal; the `load`/`store` arms' premise that `sa` is inert):
every reached linked configuration of `stepSim_stmt`'s instance is on the fast path
(`StG.accessFree`, State.lean:1314: not tagged, every activation `memory(readwrite)`, and, since the
link may add the `errno` object, every activation's `errnomem` `readwrite`). The generic arm's
`checkInstEffect` (Step.lean:1017-1046) branches on it first.

Why it is a reach fact, not a static fact about `lm`: the start function's own activation `sa`
(`StRen.acts`) is pushed from `startFunc`'s default attributes (Start.lean:354-372, `{}`), so it is
`readwrite` when pushed (`FnAttrs.act_rw`, AccessFreeF4.lean:289); but steps rewrite activations
(`Act.accessAll` in `errnoStore`, `Act.unexit`, `Act.pushExt`, `Act.setCbLate`), so that it stays
so is an invariant of the linked run. It also gives the unlinked side (`accessFreeU_of_rel`: the
unlinked activations are the renamed prefix, `renAct` keeps `mem`, `tagged` is equal, and the
unlinked run has no `errno` object, `StRen.errnoU`), so the arms need no unlinked premise. Never a
premise of `startLink`/`e1okLinked`. A `Prop`; nothing assumes it. -/
def accessFreeL_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o →
  ∀ xL, ReachL lm (Start.startFn lm) (pure []) (oL m lm file o) xL → xL.2.accessFree = true

/-- **The unlinked state is on the fast path when the linked one is** (`StRen`). -/
theorem accessFreeU_of_rel {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)}
    {sf : FnId} {sU sL : St} (hS : StRen c k δ Z sf sU sL)
    (hL : sL.accessFree = true) : sU.accessFree = true := by
  obtain ⟨ht, hm, -⟩ := (Equiv.Ops.accessFree_iff sL).1 hL
  obtain ⟨sa, hsa⟩ := hS.acts
  refine (Equiv.Ops.accessFree_iff sU).2 ⟨by rw [← hS.tagged]; exact ht, fun a ha => ?_, .inl hS.errnoU⟩
  have := hm (renAct c.ren a) (by rw [hsa]; exact List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  simpa [renAct] using this

/-- **Both states of a reached pair are on the fast path**, from `accessFreeL_stmt`. -/
theorem accessFree_pair (hAF : accessFreeL_stmt) {p : Equiv.Fragment.Prog} {m lm : Module}
    {file : String} {f : FnId} {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o)
    {δ : Nat} {Z : List (BlockId × Nat)} {sf : FnFrame} {xU xL : MCfg}
    (hP : PairEB m lm file f args o xU xL)
    (hR : Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z (Start.startFn lm) sf xU xL) :
    xU.2.accessFree = true ∧ xL.2.accessFree = true :=
  have hL := hAF p m lm file f args o h xL hP.1.2
  ⟨accessFreeU_of_rel hR.st hL, hL⟩

/-! ## The byte reads (P2: one shared `Prop` for loads and C-string reads) -/

/-! `ByteReadOk` (X-free, option (4)) and the load/store memory cores are in
StartLinkLoadStorePair (`MemRen.loadViaUB_pair`, `MemRen.storeVia_pair`). -/

/-- **`byteReadReach_stmt Rd`** (internal): at a reached pair of
`stepSim_stmt`'s instance (option (4): `Rel` without `X`, unlinked oracle `o`), every read site `Rd`
selects (an unlinked pointer `q` and a byte count `n`) is renaming-safe (`ByteReadOk`). `Rd` names
the read: `RdLoad` (below) for the `load` arm, `readCStr`'s cells for `puts`.
`GlueF3.ArgcFileOk m file` is `startLink_stmt`'s premise (h), needed by the route lemmas
(`UBFreeF4.Setting`). Discharge: `offZ` from `StRen.zArgv` (the exception cells
are argv's terminator only, which no F4 read reaches: `argvUnusedD`); `frags` from `NoFragReach`
(F4 stores no pointers); `reuse` since a read block is never dead at a reached state;
`keys` is `MemRen.keys`, so `MemRen.byteReadOk` builds `ByteReadOk` from the other three.
Never a premise of `startLink`/`e1okLinked`. A `Prop`; nothing assumes it. -/
def byteReadReach_stmt (Rd : Module → Orc → MCfg → Ptr → Nat → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
  ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (xU xL : MCfg),
    PairEB m lm file f args o xU xL →
    Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z (Start.startFn lm) sf xU xL →
    ∀ q n, Rd m (oU m lm file o) xU q n →
      ByteReadOk (Cut.ofLink m lm).ren Z xU.2.mem xL.2.mem q n

/-- **The `load` read site**: a function frame at `load t …` whose pointer operand evaluates to
`.val q`, `t.storeSize` bytes. -/
def RdLoad (m : Module) (oU : Orc) (xU : MCfg) (q : Ptr) (n : Nat) : Prop :=
  ∃ fr st fn b t pq al vol md atm sp l s1, xU.1 = .exec (.fn fr) st ∧
    m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
    b.insts[fr.pc]? = some (.load t pq al vol md atm sp) ∧
    (haveI : Who := Who.main; pq.eval fr.env).run oU xU.2 = .ret l (.ok (.ptr (.val q)), s1) ∧
    n = t.storeSize

end Equiv.Whole.StartLinkStepMem
