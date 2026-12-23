import Equiv.Whole.WalkOkF6
import Equiv.Sim.AddrOpdF6
import Equiv.Sim.AddrOpdF6W
import Equiv.Sim.InstrF5
import Equiv.Whole.StepSideF6
import Equiv.Whole.CallDefF5Aux

/-!
# Operand facts for F6's aggregate operations

These helpers serve `OpSimF6.insert_sim6` (`insertvalue`) and can serve `extract_sim6`/`select_sim6`.
Each one is an F5 operand lemma restated at F6:

* `opd_leaf6` is `InstrF5.opd_leaf5` at `WalkOkF6.LocalsLive6`. A pointer leaf of an F5 atom's
  value is either an old local's leaf, which is `CodeLeaf6`'s first clause, or a global's block,
  which is its second. A `ptr` constant goes through `AddrOpdF6.addr_opd6` and then
  `InstrF4Mem.addr_leaf4`, exactly as `opd_leaf5` goes through `addr_opd4`. A pointer-free
  constant has no pointer leaf.
* `stepLeaf_of_atom5` is `StepSideF6.stepSide6_fresh`'s `hleaf` for an aid of an F5 atom's value:
  the atom mentions a local, or the aid is a global's, so it is in `globalLogE`.
  `WalkCallF5.ptrOrigin_atomVal5` splits the cases and `RelF4.aidOrig_global` handles a global.
* `globalOpd_of_atomD5`: an F5 atom names only globals of `lower p` (`TermF4Edge.globalOpd_of_mem`).

They live in their own file so that `OpSimF6` can import them; they read nothing of `OpSimF6`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM
open Equiv.Bridge (MemMap TyRel)
open Equiv.Corr (CorrWith FnWit)
open Equiv.Whole.WalkOkF6 (LocalsLive6)
open Equiv.Sim.InstrF3 (PtrIn NotArgv)
open Equiv.Sim.LocalsLive4 (GlobalsLive4)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.OpAggF6

section Leaf
variable [Who]

/-- **Where a pointer leaf of an F6 operand comes from** (`InstrF5.opd_leaf5` at F6, with no
`LocalsLive6` premise):
it is an old local's leaf, or it lies in a global's block (`CodeLeaf6`'s two clauses). -/
theorem opd_leaf6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : Vellvm.Semantics.Handlers.local_env}
    {ρ : Env} {s : St} {dt : dtyp} {e : exp dtyp} {oc : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty}
    (o : Orc) {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e oc)
    (ha : Equiv.Corr.tatomD5 gl (dt, e) = true) (hp : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (ht : TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ oc t = .ok ())
    {ex : Option local_id} (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : Equiv.Sim.InstrF4Mem.GlobalOpd m e)
    {dv : dvalue} (hav : Equiv.Sim.OpdF5.atomVal5 l genv (some dt) e = some dv)
    {addr : Z} {aid : N} (hpi : PtrIn (addr, some [aid]) dv) :
    (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
    (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
      m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
      μ.ι.blockOf aid = some (pl.blk, base)) := by
  have hO0 := hO
  cases hO with
  | loc hx =>
    rename_i x lvl
    refine .inl ⟨x, dv, addr, ?_, fun h => hxa x h rfl, hpi⟩
    simpa [Equiv.Sim.OpdF5.atomVal5, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2,
      atomVal] using hav
  | const hK =>
    simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with (hp | hp) | ⟨hpf, -⟩
    · obtain rfl : dt = .DTYPE_Base .DTYPE_Pointer := by
        unfold Equiv.Corr.ptrD at hp; split at hp <;> simp_all
      cases ht
      have ha4 : Equiv.Sim.LocalsLive4.atomD4 e = true := by
        cases hK <;> simp [Equiv.Sim.LocalsLive4.atomD4, Equiv.Sim.LocalsLive4.isGlobalD,
          Equiv.Corr.atomD3, Equiv.Corr.atomD]
      -- a constant names no local: `addr_opd6W`'s `hLe` and `hW` are vacuous (at any `wild`)
      obtain ⟨a, w, hav4, -, hac⟩ := Equiv.Sim.AddrOpdF6W.addr_opd6W o hE hO0 ha4
        (fun _ _ he => by subst he; cases hK) (fun _ _ he => by subst he; cases hK) hxa hG hgo hc
      have h45 := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hav4
      rw [hav] at h45; cases h45
      rcases hac with ⟨rfl, -⟩ | ⟨a', rfl, -⟩ | ⟨a', aid', b, base, rfl, -⟩
      · cases hpi
      · cases hpi
      · cases hpi
        exact Equiv.Sim.InstrF4Mem.addr_leaf4 hO0 hxa hG hgo hav4
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hp
    · obtain ⟨dv', w, h1, -, h3⟩ :=
        Equiv.Sim.OpdF5.opd_sim5_pf (H := LLVM2Lean.IR.Mem) (genv := genv) hE (.const hK) ha hpf ht hc
      rw [hav] at h1; cases h1
      exact absurd hpi ((Equiv.Sim.InstrF3.noPtr_of_valRel h3 ht
        (Equiv.Sim.InstrF3.tyNoPtr_of_ptrFree ht hpf)).1 _)

end Leaf

/-- **An aid of an F5 atom's value at the walk position** (`stepSide6_fresh`'s `hleaf`): the aid
of a local that the atom mentions (and that is not `ex`), or of a global's genv pointer
(`globalLogE`). -/
theorem stepLeaf_of_atom5 {q : mcfg dtyp} {x : Equiv.Whole.RunHypF3.VPos}
    (hgp : Equiv.Whole.RelF4.GlobPtrs q x) {ex : Option local_id}
    {t : Option dtyp} {e : exp dtyp} {dv : dvalue}
    (ha : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true)
    (hav : Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) t e = some dv)
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y e = false)
    {aid : N} (hai : aid ∈ Equiv.Whole.RelF3.dvAids dv) :
    (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧
        aid ∈ Equiv.Whole.RelF3.dvAids u) ∨
      (Equiv.Whole.GlueF4.globalLogE q x aid).isSome = true ∨ (x.log aid).isSome = true := by
  obtain ⟨a, hp⟩ := Equiv.Whole.RelF3.ptrIn_of_mem_dvAids hai
  have hpm := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp
  rcases Equiv.Whole.WalkCallF5.ptrOrigin_atomVal5 _ _ t e dv ha hav _ hpm with
    h | ⟨g, gv, hg, hl, hpg⟩ | ⟨y, v', hy, hl, hpy⟩
  · simp at h
  · rcases Equiv.Whole.RelF4.aidOrig_global hgp hg hl (fun _ => false)
      (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs rfl hpg) with ⟨_, _, _, h, _⟩ | h
    · cases h
    · exact .inr (.inl h)
  · refine .inl ⟨y, v', hl, fun h => ?_, Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs rfl hpy⟩
    rw [hxa y h] at hy; cases hy

/-- **An F5 atom names only globals of the program** (`TermF4Edge.globalOpd_of_mem`). -/
theorem globalOpd_of_atomD5 {ws : List FnWit} {q : mcfg dtyp} {m : Module} (hC : CorrWith ws q m)
    {e : exp dtyp} (ha : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true) :
    Equiv.Sim.InstrF4Mem.GlobalOpd m e := by
  cases e
  case EXP_Ident i =>
    cases i
    case ID_Global g =>
      exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using ha)
    all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h

end Equiv.Whole.OpAggF6
