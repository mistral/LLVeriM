import Equiv.Whole.WalkLibF6
import Equiv.Whole.FreeF4Lemmas
import Equiv.Sim.FreeRootF4
import Equiv.Whole.PutsStrF4

/-!
# The `@g` arm of F6's `free` site

`free(@g)`, where the operand is a global variable's name, is UB on both sides. In Vellvm, `Free`
finds no heap root at the global's address ("Attempt to
free non-heap allocated address"). In LLVM2Lean, `Mem.free .malloc` sees a `.global`/`.const`
block ("not allocated by this allocator family"). Under F6's run hypotheses the arm is unreachable:
it is `GlueF4.BadFree`, a disjunct of `Bad6`. The argument is a non-null pointer, and it is not the
start of a live heap block of its own allocation, because that allocation's block is a global or
constant block.

* `not_liveHeapStart_global`: from `MemInv`, an allocation that `μ` maps to a `.global`/`.const`
  block has no `LiveHeapStart` at any address. At the block's base, `FreeRootF4.heapRoot_of_live`
  would make the block a `.heap` block. Anywhere else, use
  `FreeF4Lemmas.not_liveHeapStart_interior`.
* `badFree_global`: a `free` head whose operand evaluates to a `GlobalPtr` at its block's base
  (`hbase`) is `BadFree`. The address is positive by `MemF6.vab`.
* `badFree_glob`: the same, starting from the module's global `gi`. `GlobalsLive4` gives the
  pointer and `GlobalPtr`. `GlobalsLog` (`GlueF4.GlobalsLogInv`'s first conjunct) places the pointer
  at its block's base. `CorrWith.globals` relates the two names.
* `headFree_of_free`, `bad6_freeGlob`: a `free` head with operand `@g` for the module's global `gi`
  is `Bad6`. `FreeSiteF6.freeGlob_sim6` (the skeleton's arm) refutes it under `¬ Bad6`, after
  ruling out the other operand forms (`OpdRel` at `ptr`, `ConstRel.func`/`.decl` by
  `TermF4Edge.globalOpd_of_mem`).

**Status:** proved. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Vellvm.Semantics.Handlers.Local (local_env)
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel VState VPtr)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Sim.LocalsLive4 (GlobalPtr GlobalsLive4)
open Equiv.Sim.VInstr

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.FreeGlobF6

/-- **No live heap start in a global's allocation**: under `MemInv`, an allocation that `μ` maps to
a `.global` or `.const` block is not `LiveHeapStart` at any address. -/
theorem not_liveHeapStart_global {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem}
    (hM : Equiv.Ops.MemInv μ σ m) {aid : N} {b : BlockId} {base : Z}
    (hι : μ.ι.blockOf aid = some (b, base)) {k : BlockMeta} (hk : m.meta? b = some k)
    (hkind : k.kind = .global ∨ k.kind = .const) :
    ∀ addr, ¬ GlueF4.LiveHeapStart σ addr aid := by
  intro addr hlh
  by_cases hne : addr = base
  · subst hne
    obtain ⟨-, k', fam, hk', hkf, -⟩ := Equiv.Sim.FreeRootF4.heapRoot_of_live hM hι hlh
    rw [hk] at hk'
    cases hk'
    rcases hkind with h | h <;> rw [h] at hkf <;> cases hkf
  · exact FreeF4Lemmas.not_liveHeapStart_interior hM.rel hM.vheap hι hne hlh

/-- **`free` of a global's pointer is `BadFree`**: at a `free` head whose operand `@g` holds a
`GlobalPtr` at its block's base, the argument is non-null (`VAddrBound`) and not a live heap
start of its allocation (`not_liveHeapStart_global`). -/
theorem badFree_global {F : FTab} {x : VPos} {μ : MemMap} {m : LLVM2Lean.IR.Mem} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hM : Equiv.Whole.RelF6.MemF6 μ x.st.1 m wild Ad) {t : dtyp} {g : raw_id}
    (hhf : GlueF4.headFree x = some (t, EXP_Ident (ID_Global g))) {pv : VPtr}
    (hlk : Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer pv)))
    (hGP : GlobalPtr μ m pv)
    (hbase : ∀ aid, VPtr.aid? pv = some aid → ∃ b, μ.ι.blockOf aid = some (b, pv.1)) :
    GlueF4.BadFree F x := by
  obtain ⟨addr, aid, b, base, k, rfl, hι, hk, hkind, -⟩ := hGP
  obtain ⟨b', hι'⟩ := hbase aid rfl
  rw [hι] at hι'
  cases hι'
  have hpos := (hM.vab.base aid b addr k hι hk).1
  refine ⟨t, _, _, addr, hhf, PutsStrF4.evalTo_global hlk, ⟨(addr, some [aid]), rfl, rfl⟩, by omega, ?_⟩
  rintro ⟨aid', hpo, hlh⟩
  simp only [Equiv.Whole.RunHypF3.ptrOf, VPtr.aid?, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, true_and] at hpo
  subst hpo
  exact not_liveHeapStart_global hM.inv hι hk hkind addr hlh

/-- **`free(@g)` for a global `gi` of the module is `BadFree`**: `GlobalsLive4` gives `@g`'s
pointer and its `GlobalPtr`. `GlobalsLog`, at the Vellvm global that `CorrWith.globals` relates to
`gi`, places it at its block's base. -/
theorem badFree_glob {ws : List FnWit} {q : mcfg dtyp} {m : Module} {μ : MemMap}
    {genv : rmap dvalue} {mem0 : LLVM2Lean.IR.Mem} {F : FTab} {x : VPos} {s : St}
    (hC : CorrWith ws q m) (hGLog : Equiv.Ops.MemInvInitF4.GlobalsLog μ q genv mem0)
    (hgv : globals x.st = genv) (hGL : GlobalsLive4 μ m genv s)
    {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} (hM : Equiv.Whole.RelF6.MemF6 μ x.st.1 s.mem wild Ad) {gi : Nat} {gl : LLVM2Lean.IR.Global}
    (hgi : m.globals[gi]? = some gl) {t : dtyp}
    (hhf : GlueF4.headFree x =
      some (t, EXP_Ident (ID_Global (raw_id.Name (string.ofString gl.name))))) :
    GlueF4.BadFree F x := by
  obtain ⟨pv, pl, hv, -, -, hGP⟩ := hGL gi gl hgi
  have hlen := Equiv.Ops.MemInvInitF4.Forall2_length hC.globals
  have hgl' : m.globals.toList[gi]? = some gl := by simpa using hgi
  have hlt : gi < q.m_globals.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.1 hgl').1
  obtain ⟨vg, hvg⟩ : ∃ vg, q.m_globals[gi]? = some vg := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hrel := Equiv.Ops.MemInvInitF4.forall2_getElem? hC.globals hvg hgl'
  have e : RM.find vg.g_ident genv = Maps.lookup (raw_id.Name (string.ofString gl.name)) genv := by
    rw [hrel.1]; rfl
  refine badFree_global hM hhf (by rw [hgv]; exact hv) hGP ?_
  intro aid ha
  obtain ⟨aid', b, k, ha', hι, -⟩ := hGLog vg (List.mem_of_getElem? hvg) pv (e ▸ hv)
  rw [ha] at ha'
  cases ha'
  exact ⟨b, hι⟩

/-- **The head of a `free(@g)` call**: `libIntr? = "free"` makes it `isFreeExp`, so `headFree`
reads its one argument. -/
theorem headFree_of_free {x : VPos} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {c : code dtyp} (hcode : x.top.code = ((id, ins), md) :: c)
    (hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    {dt : dtyp} {f : exp dtyp} {t : dtyp} {e : exp dtyp} {pa : List param_attr}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)}
    (hins : ins = INSTR_Call (dt, f) [((t, e), pa)] anns obs) :
    GlueF4.headFree x = some (t, e) := by
  subst hins
  have hfe : GlueF4.isFreeExp f = true := by
    simp only [GlueF4.libIntr?] at hli
    simp only [GlueF4.isFreeExp, hli, Equiv.Whole.RelF4.string_eqb_refl']
  simp only [GlueF4.headFree, hcode, hfe, ite_true]

/-- **The `@g` arm is `Bad6`**: a `free` head whose one argument is the name of the module's global
`gi` (`ConstRel.global`'s operand) is `BadFree`, a disjunct of `Bad6`. -/
theorem bad6_freeGlob {ws : List FnWit} {q : mcfg dtyp} {m : Module} {μ : MemMap}
    {genv : rmap dvalue} {mem0 : LLVM2Lean.IR.Mem} {F : FTab} {x : VPos} {s : St}
    (hC : CorrWith ws q m) (hGLog : Equiv.Ops.MemInvInitF4.GlobalsLog μ q genv mem0)
    (hgv : globals x.st = genv) (hGL : GlobalsLive4 μ m genv s)
    {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} (hM : Equiv.Whole.RelF6.MemF6 μ x.st.1 s.mem wild Ad)
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {c : code dtyp}
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    {dt : dtyp} {f : exp dtyp} {t : dtyp} {sg : string} {pa : List param_attr}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)}
    (hins : ins = INSTR_Call (dt, f) [((t, EXP_Ident (ID_Global (raw_id.Name sg))), pa)] anns obs)
    {gi : Nat} {gl : LLVM2Lean.IR.Global} (hgi : m.globals[gi]? = some gl)
    (hsg : string.ofString gl.name = sg) :
    Equiv.Whole.GlueF6Step.Bad6 q F x := by
  subst hsg
  exact .inl (.inr (.inr (.inr (.inr (.inr
    (badFree_glob hC hGLog hgv hGL hM hgi (headFree_of_free hcode hli hins)))))))

end Equiv.Whole.FreeGlobF6
