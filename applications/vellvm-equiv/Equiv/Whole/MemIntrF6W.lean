import Equiv.Whole.MemIntrLib6
import Equiv.Whole.MemIntrRest6W
import Equiv.Whole.RelF6LiveW
import Equiv.Whole.GepFactsF6

/-!
# The memory-intrinsic class at full F6 (`wild`)

The memory-intrinsic class (`llvm.memcpy.*`, `llvm.memmove.*`, `llvm.memset.*`,
`memIntrName6`) at full F6, where the locals may hold `inttoptr` results with wildcard provenance and
the memory's lock will admit wildcard pointer bytes (`MemF6 … wild`). Each
statement is its F6a twin with a trailing `wild` (the F6a text is `wild := false`):

| here | F6a twin | what changes |
|---|---|---|
| `MemIntrSim6.memIntr_sim6EW` | `MemIntrSim6.memIntr_sim6E` | `EnvRel6 wild`, `LocalsLive6 … wild`, `MemF6 … wild`, `CodeSim6A … wild` |
| `MemIntrLib6.memIntr_libStep6W` | `MemIntrLib6.memIntr_libStep6` | `LibStep6 … wild`; no `hlive` premise |
| `MemIntrF6.memIntrStep6W` | `MemIntrF6.memIntrStep6` | `MemIntrStep6 … wild`, `MemPtrsCode6 p F wild`; no `hlive` |

`hlive : LivePtr4AccessMemF6` is gone because its full-F6 form is proved: an accessed local
pointer at a `¬ Bad6` head is live by `RelF6.livePtr4_accessW_memF6`, with `¬ F6.BadDangling` and
`¬ F6.BadWild`, both summands of `Bad6`. `memIntr_sim6EW`'s
`hLP` (liveness of the accessed local pointers) is unchanged: it is `LivePtr4`, which a wildcard
pointer never meets. Its `p.2 = some []` leaf is the one `memIntr_sim6E` refutes against
`PtrRel.noprovNil` with `LocalsLive6`'s `NoNoprov` half, which is `True` at `wild := true`
(`NoprovOk6 true`). At `true` the pairing clause of `hE : EnvRel6 wild` refutes it instead (the
`(a, some [])` local's partner `.noprov` breaks `WildPair`), through `AddrOpdF6E.addr_opd6E`; at
`false` `LocalsLive6`'s `NoNoprov` half still does. So no premise is added.

The memory premise is `hM : MemF6 μ σ s.mem wild` and the environment premise is
`hE : WildPairsF6.EnvRel6 wild …`, as `CodeStep6`/`LibStep6 … wild` supply them and `CodeOk6A … wild`
asks for them on output. At `false` both are F6a's texts
(`EnvRel6 false` is `EnvRel`). The copy
and fill builders `MemIntrF6Copy.MemF6.memcpy`/`memmove` and `MemIntrF6Set.MemF6.memset`/
`memset_poison` hold at every `wild`: a copied wildcard byte `(a, none)` faces the source's data
bits, which LLVM2Lean's copy moves with it (`PtrBytesFrag.copy_coreW`, file
`Ops/PtrBytesFragCopyW`), and a fill writes no pointer byte (`PtrBytesFrag.fill_noPtrW`). The new
local of a site (`ρ.push .unit`, a void call) keeps the pairing clause by `EnvRel6.push_none`.

The premise `hW : ∀ a ∈ intrOps ins, AddrOpdF6W.AidOpd ex l a.2` (each accessed local pointer has
one allocation id) is unnecessary: `EnvRel6 wild` gives it as above, and `AddrOpdF6E.addr_opd6E`
also admits the `nullBlock` pairing (`AddrCase4`'s `null` case) that `hW` excluded.

## Status

Proved, `sorry`-free (axioms `propext`, `Classical.choice`, `Quot.sound`). `memIntr_sim6EW` is
`memIntr_sim6E`'s proof with the sites of `MemIntrSim6` taken at `{wild}` (they read `LocalsLive6`
only through `LocalsLive6.push`/`of_metaSame`, which hold at either `wild`), and the pointer operands
read by `MemIntrRest6.ptr_arg6W`/`memIntr_rest6W` (`AddrOpdF6E.addr_opd6E` from `EnvRel6 wild`, file
`MemIntrRest6W`). `memIntr_libStep6W` is `memIntr_libStep6`'s proof with `localsLive6_of_liveF6W`
for `hL0` and `RelF6.livePtr4_accessW` for `hLP` (from `¬ BadWild` and `¬ BadDangling`, summands of
`Bad6`); its excused branch is `MemIntrBad6.memIntrExcusedI_bad6`, which reads only `wild`-free parts of `InvF6 … wild`. `memIntrStep6W` is
`WalkLibF6.memIntrStep6_of_lib` over `{wild}`, applied to `memIntr_libStep6W`. The sites of
`MemIntrSim6` take `MemF6 … wild` and `EnvRel6 wild`; their
memory proofs are the copy/fill builders above.

## Rule 6

The new parameter is `wild` in `LocalsLive6`; its instance and mutation are
`WalkOkF6.WildExamples.localsLive6_wild` (`wild_inside.ll`'s wildcard `%p` meets `memIntr_sim6EW`'s
`hL0` at `true`) and `not_localsLive6_wild` (it fails at `false`), and for the memory
`PtrBytesFrag`'s wild-arm examples. The class: `memIntrClass_memcpy` (a
`memcpy` head is in it) and `not_memIntrClass_callF` (a call of a defined `@f` is not).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.LocalsLive4 (GlobalsLive4 LivePtr4)
open Equiv.Sim.InstrF4Mem (GlobalOpd)
open Equiv.Sim.BlockSane4 (BlockSane4)
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (InstRel instrMentionsD)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkOkF6 (CodeSim6A LocalsLive6)
open Equiv.Whole.MemIntrRest6 (intrOps)
open Equiv.Sim.CodeSim4 (IntrAccessX)
open Equiv.Sim.MemIntrSim4 (volArg int_arg4 tyRel_ptr_inv tyRel_int_inv atomVal4_int)
open Equiv.Sim.MemIntrSite (FillV BadV)
open Equiv.Sim.MemIntrSiteNull (BadL CopyFam addrCase4_opdV addrCase4_ptrL addrCase4_badL)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.MemIntrSim6

section Block
variable [Who]

/-- **An `llvm.memcpy`/`memmove`/`memset` call site at any `wild`** (`memIntr_sim6E` with
`EnvRel6 wild`, `LocalsLive6 … wild`, `MemF6 … wild` and the step `CodeSim6A … wild`). At
`wild := true` `LocalsLive6`'s `NoNoprov` half is gone; an accessed `(a, some [])` local facing
`PtrRel.noprovNil` is refuted by `EnvRel6`'s pairing clause instead (`AddrOpdF6E.addr_opd6E`).
`hE : EnvRel6 wild` and `hM : MemF6 … wild` are
`CodeStep6 … wild`'s (module docstring). Every other premise is `memIntr_sim6E`'s, word for word. -/
theorem memIntr_sim6EW {wild : Bool} {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {Side : MemMap → local_env → Env → VState → St → Prop}
    {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hbulk : cfg.bulkLimit = none)
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hLP : ∀ a ∈ intrOps ins, ∀ (x : local_id) (q : Equiv.Bridge.VPtr), a.2 = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF6 μ σ s.mem wild Ad) (hA : s.accessFree = true)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hBK : BlockSane4 μ s.mem)
    (hP : ∀ (σ' : VState) (m' : LLVM2Lean.IR.Mem), Side μ l (ρ.push .unit) σ' (s.setMem m')) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] wild Ad ∨
      Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ s.mem l ((id, ins), md) := by
  have hN : wild = false → Equiv.Sim.InstrF3.NoNoprov ρ := fun h => by subst h; exact hL0.2
  obtain ⟨n0, s0, i, a0, a1, a2, e3, at3, anns, fty, largs, tk, rfl, rfl, hi, he, rfl, hpa, hfa, hra,
    hmd, hat, htk, hlen, hpar, hret, hsg, hA'⟩ := Equiv.Corr.memIntrCall_parts hI hok hw
  have hck := (Equiv.Sim.Instr.Inst.wf_ok hw).1
  obtain ⟨⟨dt0, e0⟩, pas0⟩ := a0
  obtain ⟨⟨dt1, e1⟩, pas1⟩ := a1
  obtain ⟨⟨dt2, e2⟩, pas2⟩ := a2
  rcases hA' with _ | ⟨-, -, ht0, hO0, hA'⟩
  rename_i la0 largs
  rcases hA' with _ | ⟨-, -, ht1, hO1, hA'⟩
  rename_i la1 largs
  rcases hA' with _ | ⟨-, -, ht2, hO2, hA'⟩
  rename_i la2 largs
  rcases hA' with _ | ⟨-, -, ht3, hO3, hA'⟩
  rename_i la3 largs
  rcases hA' with _ | _
  have hc : ∀ a ∈ [la0, la1, la2, la3], LLVM2Lean.IR.Opd.check m Γ a.val a.ty = .ok () := by
    intro a ha; exact hck (a.val, a.ty) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; simp only [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; rcases ha with rfl | rfl | rfl | rfl <;> simp)
  have hx : ∀ y, ex = some y → Equiv.Corr.mentionsD y e0 = false ∧ Equiv.Corr.mentionsD y e1 = false ∧
      Equiv.Corr.mentionsD y e2 = false ∧ Equiv.Corr.mentionsD y e3 = false := by
    intro y hy; have := hxa y hy
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_cons, List.any_nil,
      Bool.or_false] at this
    exact this.2
  have hg : ∀ e ∈ [e0, e1, e2], GlobalOpd m e := by
    intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · exact hgo (dt0, e) (by simp [Equiv.Corr.instrOpdsD])
    · exact hgo (dt1, e) (by simp [Equiv.Corr.instrOpdsD])
    · exact hgo (dt2, e) (by simp [Equiv.Corr.instrOpdsD])
  obtain ⟨w, hw0, hsg⟩ := hsg
  simp only [List.map_cons, List.map_nil] at hpar
  obtain ⟨vsz, vol, hav3, hev3, hpv3⟩ := volArg hO3 he l genv ρ o s μ.ι
  have hbadV : ∀ {a : dvalue_base}, (∀ addr aid, (DVALUE_Base a : dvalue) ≠ Equiv.Ops.vptr (addr, some [aid])) →
      ∀ {q}, Equiv.Sim.InstrF4Mem.AddrCase4 μ s.mem (.DVALUE_Base a) q → BadV a := by
    intro a hna q hac
    rcases hac with ⟨h, -⟩ | ⟨addr, h, -⟩ | ⟨addr, aid, b, base, h, -⟩
    · cases h; exact .inl rfl
    · cases h; exact .inr ⟨_, rfl⟩
    · exact absurd h (hna addr aid)
  rcases hsg with ⟨rfl, hp⟩ | ⟨hi', hp⟩
  · -- `llvm.memset`
    rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, hq2, -⟩ := hpar
    obtain rfl := tyRel_ptr_inv ht0 hq0.symm
    obtain ⟨sz1, rfl, hsz1⟩ := tyRel_int_inv ht1 hq1.symm
    obtain ⟨sz2, rfl, rfl⟩ := tyRel_int_inv ht2 hq2.symm
    obtain rfl : sz1 = 8 := Pos.toNat_inj (hsz1.trans rfl)
    have hc0 := hc la0 (by simp); rw [← hq0] at hc0
    have hc1 := hc la1 (by simp); rw [← hq1] at hc1
    have hc2 := hc la2 (by simp); rw [← hq2] at hc2
    have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memset := by
      unfold Equiv.Corr.memIntr? at hi
      split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
    have hl0 : ∀ (x : local_id) (q : Equiv.Bridge.VPtr), e0 = EXP_Ident (ID_Local x) →
        Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q :=
      hLP (.DTYPE_Base .DTYPE_Pointer, e0) (by
        simp only [intrOps, hi, List.mem_map]
        exact ⟨(_, true), by simp [Equiv.Whole.GlueF4.intrAccesses], rfl⟩)
    obtain ⟨d, q, hav0, hac0, hev0, hpv0⟩ := MemIntrRest6.ptr_arg6W o hE hN hM hG hl0 hO0
      (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => (hx y hy).1)) (hg e0 (by simp)) hc0
    obtain ⟨x1, w1, hav1, hev1, hpv1, hx1⟩ := int_arg4 o genv hE.toEnvRel hO1 hc1
    obtain ⟨x2, w2, hav2, hev2, hpv2, hx2⟩ := int_arg4 o genv hE.toEnvRel hO2 hc2
    obtain ⟨v, hw1, hfill⟩ : ∃ v : LLVM2Lean.IR.PVal 8, w1 = .int 8 v ∧ FillV x1 := by
      rcases hx1 with ⟨y, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, .inl ⟨y, rfl⟩⟩
      · exact ⟨_, rfl, .inr rfl⟩
    have hevs : ∀ w1' w2', w1 = w1' → w2 = w2' →
        ∀ p ∈ [la0, la1, la2, la3].zip [Val.ptr q, w1', w2', .int 1 (.val 0)],
        (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
      rintro _ _ rfl rfl p hp'
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact ⟨hev0, hpv0⟩
      · exact ⟨hev1, hpv1⟩
      · exact ⟨hev2, hpv2⟩
      · exact ⟨hev3, hpv3⟩
    rcases hx2 with ⟨len, rfl, rfl⟩ | ⟨rfl, rfl⟩
    rotate_left
    · -- a `poison` length: UB on both sides
      exact .inl (memsetSite_lenPoison6 hE hL0 hfr n0 _ s0 _ anns md hint hpa hfa hra hmd d x1 hfill vsz vol
        rfl (by simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl)
        fty _ _ _ _ hp hret hbulk _ _ q v hat htk rfl (hevs _ _ hw1 rfl))
    have hnb : (Equiv.Bridge.Int.toBV sz2 len).toNat =
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat := by
      rw [Equiv.Bridge.Int.unsigned_toInt]; simp
    have hdvs : List.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2)
        [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base (DTYPE_I 8), e1), pas1),
          ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] =
        some [.DVALUE_Base d, .DVALUE_Base x1, .DVALUE_Base (.DVALUE_I sz2 len),
          .DVALUE_Base (.DVALUE_I vsz vol)] := by
      simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
    -- the C cases: a `poison`/`null` destination, or length `0`
    have hC : ∀ (hcase : (Equiv.Bridge.Int.toBV sz2 len).toNat = 0 ∨ (BadV d ∧ BadL q)),
        CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
          [((IVoid n0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name s0)))
            [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base (DTYPE_I 8), e1), pas1),
              ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] anns []), md)]
          [Inst.call { callee := LLVM2Lean.IR.Callee.intrinsic .memset, fty := fty, args := [la0, la1, la2, la3], tail := tk }] wild Ad :=
      fun hcase => memsetSite_C6 hE hM hL0 hfr n0 _ s0 _ anns md hint hpa hfa hra hmd d x1 (addrCase4_opdV hac0)
        hfill sz2 len vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ q (addrCase4_ptrL hac0) v _ hnb hcase
        hat htk rfl (hevs _ _ hw1 rfl) hA (hP σ s.mem)
    by_cases hna : ∀ addr aid, (DVALUE_Base d : dvalue) ≠ Equiv.Ops.vptr (addr, some [aid])
    · exact .inl (hC (.inr ⟨hbadV hna hac0, addrCase4_badL hac0 (hbadV hna hac0)⟩))
    by_cases h0 : Vellvm.Numeric.Integers.unsigned sz2 len = 0
    · exact .inl (hC (.inl (by rw [hnb, h0]; rfl)))
    rcases hac0 with ⟨h, -⟩ | ⟨addr, h, -⟩ | ⟨addr, aid, b, base, h, hι, rfl, hlp⟩
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hna
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hna
    cases h
    obtain ⟨k, hk, -⟩ := hlp.meta hι
    have hpos : 0 < (Vellvm.Numeric.Integers.unsigned sz2 len).toInt := by
      have h1 := (Equiv.Bridge.Int.unsigned_range sz2 len).1
      have h2 : (Vellvm.Numeric.Integers.unsigned sz2 len).toInt ≠ 0 := fun h => h0 (Z.toInt_inj (h.trans rfl))
      omega
    by_cases hY : IntrAccessX μ s.mem (Equiv.Ops.vptr (addr, some [aid]))
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat true
    · exact .inr ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 len, _, hi,
        by simp [Equiv.Whole.GlueF4.intrAccesses], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0, hY⟩
    by_cases hX : BlockExcused μ aid k (addr.toInt - base.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat 1 true
    · exact (MemIntrRest6.memIntr_rest6W o genv hE hN hI hok hw hLP hxa hM hG hgo hBK
        ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 len, _, hi,
          by simp [Equiv.Whole.GlueF4.intrAccesses], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0,
          ⟨addr, aid, b, base, k, rfl, hι, hk, hX⟩, hY⟩).elim
    obtain ⟨⟨hlo, hoff⟩, -, hacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hk hX
    have hlo' : base.toInt ≤ addr.toInt := by omega
    rw [← hnb] at hacc
    refine .inl ?_
    rcases hx1 with ⟨y, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact memsetSite_sim6 hE hM hL0 hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd addr aid b base hι
        hlo' hoff y sz2 len vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _ hnb (fun _ => hacc) hat htk rfl
        (hevs _ _ rfl rfl) hA (fun σ' m' _ _ _ => hP σ' m')
    · exact memsetSite_sim6_poison hE hM hL0 hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd addr aid b
        base hι hlo' hoff sz2 len vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _ hnb (fun _ => hacc) hat htk
        rfl (hevs _ _ rfl rfl) hA (fun σ' m' _ _ _ => hP σ' m')
  · -- `llvm.memcpy` / `llvm.memmove`
    rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, hq2, -⟩ := hpar
    obtain rfl := tyRel_ptr_inv ht0 hq0.symm
    obtain rfl := tyRel_ptr_inv ht1 hq1.symm
    obtain ⟨sz2, rfl, rfl⟩ := tyRel_int_inv ht2 hq2.symm
    have hc0 := hc la0 (by simp); rw [← hq0] at hc0
    have hc1 := hc la1 (by simp); rw [← hq1] at hc1
    have hc2 := hc la2 (by simp); rw [← hq2] at hc2
    have hacs : Equiv.Whole.GlueF4.intrAccesses i [(.DTYPE_Base .DTYPE_Pointer, e0),
        (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2), (.DTYPE_Base (.DTYPE_I .xH), e3)] =
        [((.DTYPE_Base .DTYPE_Pointer, e0), true), ((.DTYPE_Base .DTYPE_Pointer, e1), false)] := by
      rcases hi' with rfl | rfl <;> rfl
    obtain ⟨ov, fam, hfi, hintC⟩ : ∃ ov fam, CopyFam ov fam i ∧
        Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some fam := by
      rcases hi' with rfl | rfl
      · refine ⟨false, _, .inl ⟨rfl, rfl, rfl⟩, ?_⟩
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      · refine ⟨true, _, .inr ⟨rfl, rfl, rfl⟩, ?_⟩
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
    have hlv : ∀ wr e, ((.DTYPE_Base .DTYPE_Pointer, e), wr) ∈ Equiv.Whole.GlueF4.intrAccesses i
        [(.DTYPE_Base .DTYPE_Pointer, e0), (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2),
          (.DTYPE_Base (.DTYPE_I .xH), e3)] →
        ∀ (x : local_id) (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
        Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q :=
      fun wr e hm => hLP (.DTYPE_Base .DTYPE_Pointer, e) (by
        simp only [intrOps, hi, List.mem_map, List.map_cons, List.map_nil]
        exact ⟨(_, wr), hm, rfl⟩)
    obtain ⟨da, q, hav0, hac0, hev0, hpv0⟩ := MemIntrRest6.ptr_arg6W o hE hN hM hG
      (hlv true e0 (by simp [hacs])) hO0
      (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => (hx y hy).1)) (hg e0 (by simp)) hc0
    obtain ⟨sa, r, hav1, hac1, hev1, hpv1⟩ := MemIntrRest6.ptr_arg6W o hE hN hM hG
      (hlv false e1 (by simp [hacs])) hO1
      (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => (hx y hy).2.1)) (hg e1 (by simp)) hc1
    obtain ⟨x2, w2, hav2, hev2, hpv2, hx2⟩ := int_arg4 o genv hE.toEnvRel hO2 hc2
    have hevs : ∀ w2', w2 = w2' → ∀ p ∈ [la0, la1, la2, la3].zip [Val.ptr q, .ptr r, w2', .int 1 (.val 0)],
        (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
      rintro _ rfl p hp'
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact ⟨hev0, hpv0⟩
      · exact ⟨hev1, hpv1⟩
      · exact ⟨hev2, hpv2⟩
      · exact ⟨hev3, hpv3⟩
    rcases hx2 with ⟨len, rfl, rfl⟩ | ⟨rfl, rfl⟩
    rotate_left
    · exact .inl (copySite_lenPoison6 hE hL0 hfr n0 _ s0 _ anns md fam ov i hfi hintC hpa hfa hra hmd da sa
        vsz vol rfl (by simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl)
        fty _ _ _ _ hp hret hbulk _ _ q r hat htk rfl (hevs _ rfl))
    have hnb : (Equiv.Bridge.Int.toBV sz2 len).toNat =
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat := by
      rw [Equiv.Bridge.Int.unsigned_toInt]; simp
    have hC : ∀ (hcase : (Equiv.Bridge.Int.toBV sz2 len).toNat = 0 ∨ (BadV da ∧ BadL q) ∨ (BadV sa ∧ BadL r)),
        CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
          [((IVoid n0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name s0)))
            [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base DTYPE_Pointer, e1), pas1),
              ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] anns []), md)]
          [Inst.call { callee := LLVM2Lean.IR.Callee.intrinsic i, fty := fty, args := [la0, la1, la2, la3], tail := tk }] wild Ad :=
      fun hcase => copySite_C6 hE hM hL0 hfr n0 _ s0 _ anns md fam ov i hfi hintC hpa hfa hra hmd da sa
        (addrCase4_opdV hac0) (addrCase4_opdV hac1) sz2 len vsz vol rfl
        (by simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl)
        fty _ _ _ _ hp hret hbulk _ _ q r (addrCase4_ptrL hac0) (addrCase4_ptrL hac1) _ hnb hcase hat htk rfl
        (hevs _ rfl) hA (hP σ s.mem)
    by_cases hnd : ∀ addr aid, (DVALUE_Base da : dvalue) ≠ Equiv.Ops.vptr (addr, some [aid])
    · exact .inl (hC (.inr (.inl ⟨hbadV hnd hac0, addrCase4_badL hac0 (hbadV hnd hac0)⟩)))
    by_cases hns : ∀ addr aid, (DVALUE_Base sa : dvalue) ≠ Equiv.Ops.vptr (addr, some [aid])
    · exact .inl (hC (.inr (.inr ⟨hbadV hns hac1, addrCase4_badL hac1 (hbadV hns hac1)⟩)))
    by_cases h0 : Vellvm.Numeric.Integers.unsigned sz2 len = 0
    · exact .inl (hC (.inl (by rw [hnb, h0]; rfl)))
    rcases hac0 with ⟨h, -⟩ | ⟨addr, h, -⟩ | ⟨dad, daid, db, dbase, h, hdι, rfl, hdlp⟩
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hnd
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hnd
    cases h
    rcases hac1 with ⟨h, -⟩ | ⟨addr, h, -⟩ | ⟨sad, said, sb, sbase, h, hsι, rfl, hslp⟩
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hns
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hns
    cases h
    obtain ⟨dk, hdk, -⟩ := hdlp.meta hdι
    obtain ⟨sk, hsk, hspd⟩ := hslp.meta hsι
    have hpos : 0 < (Vellvm.Numeric.Integers.unsigned sz2 len).toInt := by
      have h1 := (Equiv.Bridge.Int.unsigned_range sz2 len).1
      have h2 : (Vellvm.Numeric.Integers.unsigned sz2 len).toInt ≠ 0 := fun h => h0 (Z.toInt_inj (h.trans rfl))
      omega
    by_cases hYd : IntrAccessX μ s.mem (Equiv.Ops.vptr (dad, some [daid]))
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat true
    · exact .inr ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 len, _, hi,
        by simp [hacs], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0, hYd⟩
    by_cases hYs : IntrAccessX μ s.mem (Equiv.Ops.vptr (sad, some [said]))
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat false
    · exact .inr ⟨_, (.DTYPE_Base .DTYPE_Pointer, e1), false, _, _, _, .DVALUE_I sz2 len, _, hi,
        by simp [hacs], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav1, hYs⟩
    by_cases hXd : BlockExcused μ daid dk (dad.toInt - dbase.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat 1 true
    · exact (MemIntrRest6.memIntr_rest6W o genv hE hN hI hok hw hLP hxa hM hG hgo hBK
        ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 len, _, hi,
          by simp [hacs], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0,
          ⟨dad, daid, db, dbase, dk, rfl, hdι, hdk, hXd⟩, hYd⟩).elim
    by_cases hXs : BlockExcused μ said sk (sad.toInt - sbase.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat 1 false
    · exact (MemIntrRest6.memIntr_rest6W o genv hE hN hI hok hw hLP hxa hM hG hgo hBK
        ⟨_, (.DTYPE_Base .DTYPE_Pointer, e1), false, _, _, _, .DVALUE_I sz2 len, _, hi,
          by simp [hacs], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav1,
          ⟨sad, said, sb, sbase, sk, rfl, hsι, hsk, hXs⟩, hYs⟩).elim
    obtain ⟨⟨hdlo, hdoff⟩, -, hdacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hdk hXd
    obtain ⟨⟨hslo, hsoff⟩, -, hsacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hsk hXs
    have hdlo' : dbase.toInt ≤ dad.toInt := by omega
    have hslo' : sbase.toInt ≤ sad.toInt := by omega
    rw [← hnb] at hdacc hsacc
    have hdvs : List.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2)
        [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base DTYPE_Pointer, e1), pas1),
          ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] =
        some [.DVALUE_Base (.DVALUE_Pointer (dad, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sad, some [said])),
          .DVALUE_Base (.DVALUE_I sz2 len), .DVALUE_Base (.DVALUE_I vsz vol)] := by
      simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
    have hnopad : ∀ j < (Equiv.Bridge.Int.toBV sz2 len).toNat,
        μ.pad sb ((Equiv.Ops.blockPtr sb sad sbase).off.toNat + j) = false := fun j _ => hspd _
    refine .inl ?_
    rcases hi' with rfl | rfl
    · have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memcpy := by
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      exact memcpySite_sim6 hE hM hL0 hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd dad daid db dbase hdι
        hdlo' hdoff sad said sb sbase hsι hslo' hsoff sz2 len vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _
        hnb (fun _ => hdacc) (fun _ => hsacc) hnopad hat htk rfl (hevs _ rfl) hA (fun σ' m' _ _ _ => hP σ' m')
    · have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memmove := by
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      exact memmoveSite_sim6 hE hM hL0 hfr n0 _ s0 _ anns md hint hpa hfa hra hmd dad daid db dbase hdι
        hdlo' hdoff sad said sb sbase hsι hslo' hsoff sz2 len vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _
        hnb (fun _ => hdacc) (fun _ => hsacc) hnopad hat htk rfl (hevs _ rfl) hA (fun σ' m' _ _ _ => hP σ' m')

end Block

end Equiv.Whole.MemIntrSim6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrP CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF6 (LiveF6 MemF6)
open Equiv.Whole.F6 (RunHypF6 Rq6)
open Equiv.Whole.WalkStepF6 (MemIntrStep6 memIntrName6)


namespace Equiv.Whole.MemIntrLib6

/-- **`RelF6.LiveF6` gives `WalkOkF6.LocalsLive6`**: `GepFactsF6.localsLive6_of_liveF6W`, at any `wild`
(one proof, kept under this name for its callers). -/
theorem localsLive6_of_liveF6W {wild : Bool} {μ : MemMap} {ex : Option local_id} {x : VPos}
    {ρ : LLVM2Lean.IR.Env} {mem : LLVM2Lean.IR.Mem} (h : LiveF6 μ ex x ρ mem wild) :
    Equiv.Whole.WalkOkF6.LocalsLive6 μ mem ex (locals x.st) ρ wild :=
  Equiv.Whole.GepFactsF6.localsLive6_of_liveF6W h


section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`LibStep6 … wild` at the memory-intrinsic heads, at any `Ad`/`Bx`** (`memIntr_libStep6_ad`
at `wild`). `RelF6.livePtr4_accessW` gives the
accessed operands' liveness from `LiveF6 … wild` and `MemF6`'s `live`/`owned`, with `¬ BadDangling`
and `¬ BadWild` from `RunHypF6X`'s clauses 5 and 3 at the reached head. The excused
`BadIntrAccess` is refuted by clause 0 (`RunHypF4At`). So `¬ Bx x` is not read, and `Ad` is used
only through `memIntr_sim6EW`'s `[AdCarry Ad E New]`. -/
theorem memIntr_libStep6W_ad {wild : Bool} (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = true) wild Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL n
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMLG hCG hT hst hcode hnc
    hli hPi
  letI : Who := Who.main
  obtain ⟨n', hli', hmn⟩ := hPi
  simp only [hli, Option.some.injEq] at hli'
  subst hli'
  have hnm6 : n ≠ string.ofString "malloc" := by
    rintro rfl; exact absurd hmn (by decide +kernel)
  -- the head is a call of `@n`
  have hci := hli
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hci
  obtain ⟨t, args, anns, obs, rfl, hlk⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hci
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      Equiv.Corr.instrMentionsD y (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs) = false := by
    intro y hy
    have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h) hI
  obtain ⟨cc, rfl⟩ : ∃ cc, iL = .call cc := by
    cases hI with
    | call => exact ⟨_, rfl⟩
  have hxa : ∀ y, Equiv.Corr.argvOf d = some y →
      Equiv.Corr.instrMentionsD y (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs) = false :=
    fun y hy => Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy
      hbm him
  have hF := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hbm him ⟨_, _, _, _, rfl⟩
  -- `memIntrCallOk`: `callOkD5` at a memory intrinsic
  have hm : Equiv.Corr.isMemIntrCall
      (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs) = true := by
    simp only [Equiv.Corr.isMemIntrCall, Equiv.Corr.memIntr?]
    cases hk : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n with
    | none => simp [memIntrName6, hk] at hmn
    | some k => cases k <;> simp [memIntrName6, hk] at hmn ⊢
  have hok := Equiv.Whole.InF5Facts.memIntrCall_of_callOkD5 (memIntr_hdecl6 hp) hF hm
  -- the operands that name globals: `callOkD5`'s atoms
  have hgo : ∀ a ∈ Equiv.Corr.instrOpdsD
      (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs),
      Equiv.Sim.InstrF4Mem.GlobalOpd m a.2 := by
    intro a ha
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at ha
    obtain ⟨⟨⟨t', e'⟩, pa⟩, hp', rfl⟩ := ha
    have hA : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e' = true := by
      simp only [Equiv.Corr.callOkD5, Bool.and_eq_true, List.all_eq_true] at hF
      have := hF.1.1.1.1.1.2 _ hp'
      simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at this
      exact this.1.2
    cases e' with
    | EXP_Ident i =>
      cases i with
      | ID_Global g =>
        exact Equiv.Whole.RelF4.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using hA)
      | ID_Local _ => intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    | _ => intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  -- liveness of the locals and of the accessed local pointers
  have hL0 := localsLive6_of_liveF6W hinv.1
  rw [hst] at hL0
  have hMx : MemF6 μ x.st.1 s.mem wild Ad := by rw [hst]; exact hMF
  have hnd : ¬ Equiv.Whole.F6.BadDangling F x := hrun.2.2.2.2.2.1 F x hR
  have hWd : ¬ Equiv.Whole.F6.BadWild F x := hrun.2.2.2.1 F x hR
  have hLP : ∀ a ∈ MemIntrRest6.intrOps (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs),
      ∀ (y : local_id) (q : Equiv.Bridge.VPtr), a.2 = EXP_Ident (ID_Local y) →
      Maps.lookup y (locals st) = some (DVALUE_Base (DVALUE_Pointer q)) →
      Equiv.Corr.argvOf d ≠ some y → Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem q :=
    fun a ha y q he hl hex => RelF6.livePtr4_accessW hinv.1 hMx.live hMx.owned hnd hWd
      (MemIntrRest6.mem_headAccessOps hcode ha) he (by rw [hst]; exact hl) hex
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hsim := Equiv.Whole.MemIntrSim6.memIntr_sim6EW
    (Side := WalkLibF6.LibSide6 ((id, INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs), md)
      n μ s)
    {} cl.f cl.fn lb o genv rfl hE hIm hok hw hL0 hLP hxa hMF hA hfr (Equiv.Whole.RelF4.gsF4 m)
    (Equiv.Whole.RelF4.padOf_padF4 hPd) hGL hgo hinv.2.2.2.2
    (fun _ _ => WalkLibF6.libSide6_same hnm6 rfl)
  -- the count: a memory-intrinsic head reads no answer
  have hmal : GlueF4.isMallocExp (EXP_Ident (ID_Global (Name n)) : exp dtyp) = false := by
    unfold GlueF4.isMallocExp
    have he : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
        (EXP_Ident (ID_Global (Name n)) : exp dtyp) = some n := hci
    rw [he]
    cases h : string.eqb n (string.ofString "malloc")
    · exact h
    · exact absurd (Equiv.Whole.RelF4.string_eqb_true' h) hnm6
  have hhm : GlueF4.headMalloc x = none := by
    unfold GlueF4.headMalloc; rw [hcode]
    match args with
    | [] => rfl
    | [((_, _), _)] => simp [hmal]
    | _ :: _ :: _ => rfl
  have hRq : (Rq6 x).length = 0 := by
    unfold Rq6; rw [hcode]; cases id <;> simp [hhm]
  rw [hRqN x hhm, hRq]
  rcases hsim with hsim | hex
  · exact WalkLibF6.CodeSim6A.toL hsim
  -- the excused alternative is `BadIntrAccess`, a `Bad4` clause
  · exfalso
    obtain ⟨⟨-, -, -, -, h5, -⟩, -⟩ := hrun
    have hgx : globals x.st = genv := by rw [hst]; exact hFV.2.1
    rw [← hst] at hex
    exact h5 F x hR (MemIntrBad6.memIntrExcusedI_bad6 hcode hinv hgx
        (fun aid b r k fam hb hk hkind => (hinv.1.2.2.1 aid b r k fam hb hk hkind).1)
        (Equiv.Whole.RelF4.globalLoggedX_of hinv.1.1.2.2.2 hinv.1.2.2.2.2.2.1.2.1 hinv.1.2.2.2.2.2.1.2.2
          hGLog hinv.2.2.1 hgx)
        (MemIntrBad6.opdsInLogG_memIntr6 (mcfg_ctx F) (Equiv.Whole.RelF4.globPtrs_of_inv hG x hgx) hgx
          hLG hxa hF hex)
        (fun aid b r k hb hk hc => by
          obtain ⟨g, hg, pv, hf, ha, hgc⟩ := hCG aid b r k hb hk hc
          exact ⟨g, _, pv.1, hg, hgc, hf, by simp [Equiv.Whole.RunHypF3.ptrOf, ha]⟩) hex)

/-- **`LibStep6 … wild` at the memory-intrinsic heads** at the default `Ad`/`Bx` and `RunHypF6`
(`memIntr_libStep6W_ad`). -/
theorem memIntr_libStep6W_rq {wild : Bool} (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) :
    WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = true) wild Rq :=
  memIntr_libStep6W_ad p ws m F genv o hc hC hp hrun hRqN

/-- **`memIntr_libStep6W` at `Rq6`** (`memIntr_libStep6W_rq` at `F6.rqStd_rq6`). -/
theorem memIntr_libStep6W {wild : Bool} (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p) :
    WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = true) wild :=
  memIntr_libStep6W_rq p ws m F genv o hc hC hp hrun Equiv.Whole.F6.rqStd_rq6

end

end Equiv.Whole.MemIntrLib6

namespace Equiv.Whole.MemIntrF6

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`MemIntrStep6 … wild Rq Ad Bx`** (`memIntrStep6` at `wild`, without `hlive`): the
memory-intrinsic class at full F6, at any standard `Rq`, any `[AdCarry Ad E New]` and any `Bx`,
from `RunHypF6X Adm p`:
`WalkLibF6.memIntrStep6_of_lib` (with `{Ad}{Bx}`) applied to
`MemIntrLib6.memIntr_libStep6W_ad`. -/
theorem memIntrStep6W_rq {wild : Bool} (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild) :
    MemIntrStep6 p ws m F genv o wild Rq Ad Bx :=
  WalkLibF6.memIntrStep6_of_lib p ws m F genv o hC hc hp hrun hMPS
    (MemIntrLib6.memIntr_libStep6W_ad p ws m F genv o hc hC hp hrun hRqN)

/-- **`memIntrStep6W`** at the defaults: `memIntrStep6W_rq` at `RunHypF6`, `Rq6`, `AddrAgreeNoArgv`
and `Bad6`. -/
theorem memIntrStep6W {wild : Bool} (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild) :
    MemIntrStep6 p ws m F genv o wild :=
  memIntrStep6W_rq p ws m F genv o hc hC hp hrun Equiv.Whole.F6.rqStd_rq6 hMPS

end

/-! ## Rule 6: the class -/

/-- **Instance**: `WalkStepF6`'s `memcpy` head is in the class of `memIntrStep6W`. -/
theorem memIntrClass_memcpy :
    ∃ n, GlueF4.libIntr? Equiv.Whole.WalkStepF6.memcpyI = some n ∧ memIntrName6 n = true :=
  ⟨_, Equiv.Whole.WalkStepF6.intr_memcpy.1, Equiv.Whole.WalkStepF6.memIntr_memcpy⟩

/-- **Mutation**: a call of a defined `@f` is not (no intrinsic name). -/
theorem not_memIntrClass_callF :
    ¬ ∃ n, GlueF4.libIntr? Equiv.Whole.WalkStepF6.callFI = some n ∧ memIntrName6 n = true := by
  rintro ⟨n, h, -⟩
  rw [Equiv.Whole.WalkStepF6.call_f_not_intr.1] at h
  cases h

end Equiv.Whole.MemIntrF6
