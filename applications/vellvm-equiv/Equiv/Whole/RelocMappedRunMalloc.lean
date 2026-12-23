import Equiv.Whole.WalkLibLocalsF6
import Equiv.Whole.CallPremState

/-!
# The log at a library-call step

`libCallStep_log_cases`: a library-call step (`GlueF4.LibCallStep`) from a reached position `x`
either keeps the log, or `x`'s head is a `malloc` and the step logs one entry at Vellvm's next
allocation id `next_provenance`, with base `RunHypF3.nextAddr x.st.1 8` (the address
`handle_malloc … 8` returns, `MemHeap.runMemE_malloc_bytes`) and alignment `GlueF4.mallocAlign`.
The `RelocMappedRun` induction uses it at the library disjunct of `VStep6`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Whole.RunHypF3 (VPos FTab LogE)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocMappedRun

/-- `handle_intrinsicM`'s `malloc` arm returns `handle_malloc … 8`'s pointer, at Vellvm's
`next_key_with_alignment … 8` and `next_provenance`. -/
theorem malloc_intr_ptr (dt : dtyp) (n : string) (args : List (dtyp × dvalue)) (va : Option ptr)
    (σ σ' : Equiv.Bridge.VState) (v : dvalue)
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (IntrinsicE.Intrinsic dt n args va)) σ =
      .raise_ret (σ', Sum.inr v)) :
    v = DVALUE_Base (DVALUE_Pointer
      (Vellvm.Semantics.Handlers.next_key_with_alignment
          σ.state_memory_stack.Memory_stack_memory 8,
        some [Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance])) := by
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift, hn] at h
  obtain ⟨⟨σ1, as⟩, h1, h2⟩ := Equiv.Whole.RelF4.eou_bind_retL h
  have hσ : σ1 = σ := by
    cases hm : Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base (List.map Prod.snd args) <;>
      rw [hm] at h1 <;> cases h1; rfl
  subst hσ
  obtain ⟨⟨σ2, p⟩, h3, h4⟩ := Equiv.Whole.RelF4.eou_bind_retL h2
  cases h4
  unfold handle_malloc at h3
  split at h3
  · rw [Equiv.Ops.runMemE_malloc_bytes] at h3; cases h3; rfl
  · rw [Equiv.Ops.runMemE_malloc_bytes] at h3; cases h3; rfl
  · cases h3

/-- **The log at a library-call step** (`hLib`): a `LibCallStep` from a reached
position either keeps the log, or `x`'s head is a `malloc` and the step logs, at Vellvm's next
allocation id, the entry `⟨next_key_with_alignment … 8, n, mallocAlign⟩`. That base is
`RunHypF3.nextAddr x.st.1 8` as an integer (`malloc_log_base`). -/
theorem libCallStep_log_cases {p : Equiv.Fragment.Prog} (hF6 : Equiv.Fragment.InF6 p) {F : FTab}
    {x y : VPos} (hx : Equiv.Whole.F6.Reach6 p F x) (h : GlueF4.LibCallStep F x y) :
    y.log = x.log ∨
      ((GlueF4.headMalloc x).isSome = true ∧ ∃ n : N,
        let a : N := Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance
        y.log = fun b => if b = a then
          some ⟨Vellvm.Semantics.Handlers.next_key_with_alignment
            x.st.1.state_memory_stack.Memory_stack_memory 8, n, GlueF4.mallocAlign⟩
        else x.log b) := by
  cases h with
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc =>
    exact .inl rfl
  | intr fr i c cs s s' log log' n hc hli hrun hlog =>
    obtain ⟨d, hd, b, hbk, hi⟩ :=
      Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hx) (x := ⟨fr, cs, s, log⟩) hc
    obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, -, -, hσ, rfl⟩ :=
      Equiv.Whole.WalkLibLocalsF6.libIntr_run_inv6 hF6 F _ fr.va s _ n hli ⟨d, b, hd, hbk, hi⟩ hrun
    unfold GlueF4.logAfterLib at hlog
    split at hlog
    · rename_i yid dt' f t e pa anns' obs heq
      simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
      obtain ⟨rfl, ⟨-, rfl⟩, rfl, -, -⟩ := heq
      split at hlog
      · rename_i hm
        obtain ⟨-, vb, w, base, aidN, -, -, hw, hp, rfl⟩ := hlog
        have hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc := by
          have hf : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
              (EXP_Ident (ID_Global (Name n)) : exp dtyp) = some n := by
            simpa [GlueF4.libIntr?] using hli
          simp only [GlueF4.isMallocExp, hf] at hm
          rw [Equiv.Whole.RelF4.string_eqb_true' hm]; exact Equiv.Sim.MallocSim4.lookup_malloc
        have hv := malloc_intr_ptr _ _ _ _ _ _ _ hn hσ
        subst hv
        simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw
        cases hw
        simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        refine .inr ⟨?_, _, rfl⟩
        simp [GlueF4.headMalloc, hc, hm]
      · exact .inl hlog
    · exact .inl hlog

/-- The `malloc` entry's base is `RunHypF3.nextAddr x.st.1 8` (`RelocTest`'s test address). -/
theorem malloc_log_base (σ : state) :
    (Vellvm.Semantics.Handlers.next_key_with_alignment
      σ.state_memory_stack.Memory_stack_memory 8).toInt = Equiv.Whole.RunHypF3.nextAddr σ 8 := rfl

end Equiv.Whole.RelocMappedRun
