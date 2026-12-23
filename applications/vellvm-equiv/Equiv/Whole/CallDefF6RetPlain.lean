import Equiv.Whole.CallDefF6Ret
import Equiv.Sim.HeapCallSim4

/-!
# `PlainVS s2 w` at the resume (CallDef6 (c), 4th conjunct)

`CallDefF6Ret.CallDef6Resume` concludes `CallF3.PlainVS s2 w`. That says LLVM2Lean's empty attribute
checks (`checkAttrsAll what [{}, {}] {} w pend`) return the call's result `w` unchanged and quietly at
the state `s2`, after the callee's return (`call_sim6`'s `kL` premise). With empty attributes and no
metadata, `checkAttrsAll` reduces to `({} : ValMd).applyPoison` applied twice (`plainVS_of_applyPoison`).
`applyPoison` is `applyLeaf` on the value, or on each lane of a vector. `applyLeaf` keeps every leaf
except a pointer with provenance whose block has no record (`addrOf = none`, which makes poison).
So it is enough that every such leaf has its block in `s2.mem` (`LeafMapped`). Aggregates are not
inspected (`applyLeaf` keeps `.agg`), whatever their leaves.

`plainVS_resume6` proves it from four of `CallDef6Resume`'s premises, by cases on `ValRel μ'.ι dt' v w`
(`leafMapped_of_valRel`):
* **a pointer with an allocation id** (`PtrRel.alloc`): `RetLive6` at the `ret` run gives
  `LiveValF6`. Its 2nd conjunct puts the id in a global/const, heap or logged stack block. Each
  disjunct gives `s2.mem.meta? b = some k` at `μ'.ι.blockOf aid = some (b, _)`
  (`blocks_of_liveValF6`). A stack block need not be alive: `applyLeaf` reads only the address;
* **the null block** (`nullBlock`, `nullBlockWild`): block 0 exists at `s` (`0 < s.mem.blocks.size`)
  and `FixedKept s.mem s2.mem` keeps its record (`meta0_of_fixedKept`);
* **a pointer without provenance and poison**: `applyLeaf` keeps them, so `RetValOk6` is not needed;
* **a vector**: lane by lane (`ptrMapped_elts`), with the same facts at each lane's allocation ids.

The F5 twin is `CallDefF5Aux.plainV_of_ret5`, where the result type has no pointer (`retTyL5`).
At F6 a result may be a pointer (`protoX 6`), so the check reads `s2`'s memory and the state matters.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap ValRel ValRelElts PtrRel)
open Equiv.Whole.RelF3 (dvAids)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.CallDefF6RetPlain

/-- A top-level pointer leaf with provenance has its block in `mem`. -/
def PtrMapped (mem : Mem) : Val → Prop
  | .ptr (.val q) => (mem.meta? q.blk).isSome = true
  | _ => True

/-- `applyPoison`'s leaves: the value itself, or each lane of a vector. -/
def LeafMapped (mem : Mem) : Val → Prop
  | .vec ws => ∀ l ∈ ws, PtrMapped mem l
  | w => PtrMapped mem w

theorem ptrMapped_fill_poison (mem : Mem) (t : Ty) :
    PtrMapped mem (Val.fill ⟨fun _ => .poison, .poison⟩ t) := by
  cases t <;> simp [Val.fill, PtrMapped]

variable {mem : Mem} {ι : PtrMap}

theorem ptrMapped_of_valRel {dt : dtyp} {v : dvalue} {w : Val} (hv : ValRel ι dt v w)
    (hb : ∀ aid ∈ dvAids v, ∀ b r, ι.blockOf aid = some (b, r) → (mem.meta? b).isSome = true)
    (h0 : (mem.meta? 0).isSome = true) : PtrMapped mem w := by
  cases hv with
  | ptr p q hq =>
    cases hq with
    | alloc a aid b base hab =>
      exact hb aid (by simp [dvAids, Equiv.Bridge.VPtr.aid?]) b base hab
    | nullBlock a => exact h0
    | nullBlockWild a => exact h0
    | noprovNil => trivial
    | noprovWild => trivial
  | poison dt t _ => exact ptrMapped_fill_poison mem t
  | int | float | double | none | struct | arr | vec => trivial

theorem ptrMapped_elts {dt : dtyp} : ∀ {vs : List dvalue} {ws : List Val}, ValRelElts ι dt vs ws →
    (∀ aid ∈ dvAids.dvAidsL vs, ∀ b r, ι.blockOf aid = some (b, r) → (mem.meta? b).isSome = true) →
    (mem.meta? 0).isSome = true → ∀ l ∈ ws, PtrMapped mem l
  | _, _, .nil _, _, _, l, hl => by simp at hl
  | _, _, .cons hv he, hb, h0, l, hl => by
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ptrMapped_of_valRel hv (fun aid ha => hb aid (by simp [dvAids.dvAidsL, ha])) h0
    · exact ptrMapped_elts he (fun aid ha => hb aid (by simp [dvAids.dvAidsL, ha])) h0 l hl

theorem leafMapped_of_valRel {dt : dtyp} {v : dvalue} {w : Val} (hv : ValRel ι dt v w)
    (hb : ∀ aid ∈ dvAids v, ∀ b r, ι.blockOf aid = some (b, r) → (mem.meta? b).isSome = true)
    (h0 : (mem.meta? 0).isSome = true) : LeafMapped mem w := by
  cases hv with
  | vec n dt t vs ws _ _ he =>
    exact ptrMapped_elts he (by simpa [dvAids] using hb) h0
  | poison dt t _ =>
    cases t with
    | vec n t =>
      intro l hl
      simp only [List.mem_replicate] at hl
      rw [hl.2]; exact ptrMapped_fill_poison mem t
    | _ => simp [LeafMapped, PtrMapped, Val.poisonOf, Val.fill]
  | ptr p q hq => exact ptrMapped_of_valRel (.ptr p q hq) hb h0
  | int | float | double | none | struct | arr => trivial

section Run
variable [Who] {o : Orc}

theorem run_applyLeaf_self {s : St} {w : Val} (hw : PtrMapped s.mem w) :
    (({} : ValMd).applyLeaf w : M Val).run o s = .ret [] (.ok w, s) := by
  match w, hw with
  | .ptr (.val q), hw =>
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hw
    exact Equiv.Sim.HeapCallSim4.run_applyLeaf_ptr (a := k.addr + q.off) (by simp [Mem.addrOf, hk])
  | .ptr (.noprov a r sl st), _ =>
    rw [ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem, T.ret_bind]; rfl
  | .ptr .poison, _ =>
    rw [ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem, T.ret_bind]; rfl
  | .int n (.val x), _ => rfl
  | .int n .poison, _ => rfl
  | .unit, _ => rfl
  | .byte _, _ => rfl
  | .vec _, _ => rfl
  | .agg _, _ => rfl

theorem run_mapM_applyLeaf_self {s : St} : ∀ {ws : List Val}, (∀ l ∈ ws, PtrMapped s.mem l) →
    ((ws.mapM ({} : ValMd).applyLeaf : M (List Val))).run o s = .ret [] (.ok ws, s)
  | [], _ => rfl
  | w :: ws, h => by
    rw [List.mapM_cons, run_bind_ret (run_applyLeaf_self (h w (by simp))),
      run_bind_ret (run_mapM_applyLeaf_self (fun l hl => h l (by simp [hl])))]
    rfl

theorem run_applyPoison_self {s : St} {w : Val} (hw : LeafMapped s.mem w) :
    (({} : ValMd).applyPoison w : M Val).run o s = .ret [] (.ok w, s) := by
  cases w with
  | vec ws =>
    simp only [ValMd.applyPoison]
    rw [run_bind_ret (run_mapM_applyLeaf_self hw)]; rfl
  | ptr p => exact run_applyLeaf_self hw
  | int _ _ | unit | byte _ | agg _ => simp only [ValMd.applyPoison]; exact run_applyLeaf_self trivial

theorem plainVS_of_applyPoison {s : St} {w : Val}
    (h : (({} : ValMd).applyPoison w : M Val).run o s = .ret [] (.ok w, s)) :
    Equiv.Sim.CallF3.PlainVS (o := o) s w := by
  intro what pend
  unfold checkAttrsAll
  simp [show ({} : ParamAttrs).unchecked = none from rfl, checkDeref,
    show ({} : ParamAttrs).derefBytes = 0 from rfl]
  rw [run_bind_ret h, run_bind_ret h]
  exact h
end Run

open Equiv.Whole.RunHypF3 (VPos FTab RunsTo)
open Vellvm.Syntax.CFG Vellvm.Semantics.Denotation

theorem blocks_of_liveValF6 {q : mcfg dtyp} {μ : Equiv.Bridge.MemMap} {y : VPos} {mem : Mem}
    {v : dvalue} {wild : Bool} (h : Equiv.Whole.GlueF6Step.LiveValF6 q μ y mem v wild) :
    ∀ aid ∈ dvAids v, ∀ b r, μ.ι.blockOf aid = some (b, r) → (mem.meta? b).isSome = true := by
  intro aid ha b r hb
  rcases h.2.1 aid ha with ⟨b', r', k, hb', hk, -⟩ | ⟨b', r', k, -, hb', hk, -⟩ | ⟨le, b', k, -, hb', hk, -⟩
  all_goals (rw [hb] at hb'; cases hb'; simp [hk])

theorem meta0_of_fixedKept {m m' : Mem} (hwf : 0 < m.blocks.size)
    (hfk : Equiv.Whole.GlueF3.FixedKept m m') : (m'.meta? 0).isSome = true := by
  obtain ⟨k', hk', -⟩ := hfk 0 m.blocks[0] (by simp [Mem.meta?, hwf])
  simp [hk']

theorem meta0_of_pos {m : Mem} (hb : 0 < m.blocks.size) : (m.meta? 0).isSome = true := by
  simp [Mem.meta?, hb]

/-- `PlainVS s2 w` from `LiveValF6` at `s2.mem` and block 0 in `s2.mem`: the form of
`CallDefF6Ret.plainVS_resume6`'s helper (D) in `CallDefF6RetProof`, which it closes. -/
theorem plainVS_of_liveValF6 {q : mcfg dtyp} {o : Orc} {μ' : Equiv.Bridge.MemMap} {y : VPos}
    {s2 : St} {dt' : dtyp} {v : dvalue} {w : Val} {wild : Bool}
    (hv : ValRel μ'.ι dt' v w) (hval : Equiv.Whole.GlueF6Step.LiveValF6 q μ' y s2.mem v wild)
    (hb : 0 < s2.mem.blocks.size) :
    (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s2 w) :=
  haveI : Who := Who.main
  plainVS_of_applyPoison (run_applyPoison_self
    (leafMapped_of_valRel hv (blocks_of_liveValF6 hval) (meta0_of_pos hb)))

theorem plainVS_resume6 {q : mcfg dtyp} {F : FTab} {o : Orc} {μ' : Equiv.Bridge.MemMap} {y : VPos}
    {s s2 : St} {dt' : dtyp} {v : dvalue} {w : Val} {st2}
    (hv : ValRel μ'.ι dt' v w)
    (hrun : RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2)
    (hRL : Equiv.Whole.GlueF6Step.RetLive6 q F μ' y s2.mem)
    (hwf : 0 < s.mem.blocks.size) (hfk : Equiv.Whole.GlueF3.FixedKept s.mem s2.mem) :
    (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s2 w) :=
  haveI : Who := Who.main
  plainVS_of_applyPoison (run_applyPoison_self
    (leafMapped_of_valRel hv (blocks_of_liveValF6 (hRL v st2 hrun)) (meta0_of_fixedKept hwf hfk)))
end Equiv.Whole.CallDefF6RetPlain
