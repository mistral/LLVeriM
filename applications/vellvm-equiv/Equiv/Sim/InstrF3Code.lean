import Equiv.Sim.InstrF3LoadGep

/-!
# F3's code step: the instruction dispatch and the code prefix

`instr_sim3` dispatches a call-free F3 instruction to the five instruction lemmas: `alloca_sim3`,
`store_sim3` and `op_sim3` (`InstrF3.lean`), and `load_sim3'` and `gep_sim3'`
(`InstrF3LoadGep.lean`, which imports `InstrF3.lean`, so the dispatch sits in this file).
`prefix_sim3` composes `instr_sim3` along a call-free code (induction on `CodeRel`), and
`code_call_sim3` takes a block's code up to its first call. The statements are unchanged from
`InstrF3.lean`.

Duplication: the opens are `InstrF3`'s.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf instrOkD3 opOkD3)
open Equiv.Corr (mentionsD mentionsDL instrMentionsD)
open Equiv.Ops (MemInv)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St instsB Who SemCfg CallTarget Term
  Byte)
open FVM (Orc blockStep)
set_option autoImplicit false

namespace Equiv.Sim.InstrF3

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block
variable [Who]

/-- **A call-free F3 instruction** (`instrOkD3 false [] ha`: with no defined callee, `callOkD3`
admits no call): the five lemmas above. -/
theorem instr_sim3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {i : Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (ha : Bool)
    (hb : cfg.budget = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md i)
    (hF : instrOkD3 false [] ha (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ) (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [((id, ins), md)] [i] := by
  have hx : ∀ x, id = .IId x → x ∉ sc.filterMap _root_.id := by
    intro x hid hm; subst hid
    simp only [List.filterMap_append, slotOf, List.filterMap_cons, List.filterMap_nil] at hN
    exact (List.nodup_append.1 hN).2.2 x hm x (by simp) rfl
  cases hI with
  | call _ => simp only [instrOkD3, Equiv.Corr.callOkD3] at hF; split at hF <;> simp at hF
  | alloca ht hann hcount hal =>
    exact alloca_sim3 cfg f fn lb o hb hE (.alloca ht hann hcount hal)
      (fun _ _ => by simpa [instrOkD3] using hF) (hx _ rfl) hw hM hL hA hVf hfr
  | load ht hann hp hal hmd =>
    exact load_sim3' cfg f fn lb o hE (.load ht hann hp hal hmd)
      (fun _ _ => by simpa [instrOkD3] using hF) (hx _ rfl) hw hL
      (NotArgv.of_not_mentions (fun y hy => by simpa [instrMentionsD] using hxa y hy)) hM hA hVf hfr
  | store ht hann hvo hp hal =>
    exact store_sim3 cfg f fn lb o hE (.store ht hann hvo hp hal)
      (fun _ _ => by simpa [instrOkD3] using hF) hw hL
      (NotArgv.of_not_mentions (fun y hy => by
        have := hxa y hy; simp only [instrMentionsD, Bool.or_eq_false_iff] at this; exact this.2))
      hM hA hVf hfr
  | @op x e _ _ hER =>
    simp only [instrOkD3] at hF
    by_cases hg : ∃ fl dt pe idxs, e = .OP_GetElementPtr fl dt pe idxs
    · obtain ⟨fl, dt, ⟨pt, pe⟩, idxs, rfl⟩ := hg
      have hpt : pt = .DTYPE_Base .DTYPE_Pointer := by
        simp only [opOkD3, Bool.or_eq_true, Bool.and_eq_true] at hF
        rcases hF with hF | hF
        · simp [Equiv.Corr.opOkD] at hF
        · cases pt <;> simp_all [Equiv.Corr.ptrD]
          rename_i b; cases b <;> simp_all
      subst hpt
      exact gep_sim3' cfg f fn lb o hE hER hF (hx _ rfl) hw hL
        (NotArgv.of_not_mentions (fun y hy => by
          have := hxa y hy; simp only [instrMentionsD, mentionsD, Bool.or_eq_false_iff] at this
          exact this.1)) hM hfr
    · exact op_sim3 cfg f fn lb o hE hER hF
        (fun fl dt pe idxs h => hg ⟨fl, dt, pe, idxs, h⟩) (hx _ rfl) hw hL
        (fun y hy => by simpa [instrMentionsD] using hxa y hy) hM hfr
        (by simpa [Equiv.Corr.instrOpdsD] using hP)

/-! ## Code -/

/-- **The ok case composes** along `vi :: rest'` (the head step, then the rest from its state),
when `vi`'s local is not redefined by `rest'` (SSA). -/
theorem CodeOk3.cons {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {i : Inst} {rest' : code dtyp} {is : List Inst}
    {μ1 : MemMap} {l1 : local_env} {ρ1 : Env} {σ1 : VState} {s1 : St}
    {μ3 : MemMap} {l3 : local_env} {ρ3 : Env} {σ3 : VState} {s3 : St}
    (h1 : CodeOk3 cfg m f fn lb o μ sc Γ ex l ρ σ s [((id, ins), md)] [i] μ1 l1 ρ1 σ1 s1)
    (h3 : CodeOk3 cfg m f fn lb o μ1 (sc ++ [slotOf id]) (Γ.push i.resultTy) ex l1 ρ1 σ1 s1
      rest' is μ3 l3 ρ3 σ3 s3)
    (hs : ∀ x, id = IId x → some x ∉ codeSlots rest') :
    CodeOk3 cfg m f fn lb o μ sc Γ ex l ρ σ s (((id, ins), md) :: rest') (i :: is)
      μ3 l3 ρ3 σ3 s3 := by
  obtain ⟨hle1, -, -, -, hAN1, hAF1, hK1, hVF1, hLF1, hV1, hS1⟩ := h1
  obtain ⟨hle3, hE3, hM3, hL3, hAN3, hAF3, hK3, hVF3, hLF3, hV3, hS3⟩ := h3
  refine ⟨hle1.trans hle3, ?_, hM3, hL3, AllocaNew.cons hAN1 hAN3 hle3 hK3 hs,
    AllocaFresh.cons hAF1 hAF3 hle1 hK3 hs, CodeKeep.cons hK1 hK3, hVF1.trans hVF3,
    hLF1.trans hLF3, fun r va kv st h1 h2 => ?_, fun call t rest => ?_⟩
  · have e1 : Γ.push i.resultTy ++ (is.map Inst.resultTy).toArray =
        Γ ++ ((i :: is).map Inst.resultTy).toArray := by
      simp [← Array.append_singleton, Array.append_assoc]
    rw [← e1]; simpa [codeSlots] using hE3
  · rw [show (((id, ins), md) :: rest' : code dtyp) = [((id, ins), md)] ++ rest' from rfl,
      denote_code_append, bind_bind]
    exact (hV1 r va (fun _ => ITree.bind (denote_code rest' va) kv) st h1 h2).trans
      (hV3 r va kv _ rfl rfl)
  · have := hS1 call t (is ++ rest)
    rw [List.singleton_append] at this
    rw [List.cons_append, this]; exact hS3 call t rest

/-- **A call-free F3 code prefix**: `InstrF2.prefix_sim2` with the memory,
by `instr_sim3` and induction. The invariants of the premises are kept by every `ok` step
(`LFrameStep` keeps `accessFree` and the frames). -/
theorem prefix_sim3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (ha : Bool) (k : Nat)
    (hb : cfg.budget = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hC : CodeRel m sc pre isp)
    (hF : pre.all (fun p => instrOkD3 false [] ha p.1) = true)
    (hN : ((sc ++ codeSlots pre).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k isp = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ) (hxa : ArgvFree ex pre)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (hP : ∀ vi ∈ pre, ∀ y ∈ Equiv.Corr.instrOpdsD vi.1.2, Equiv.Corr.opdPtrOkD y = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s pre isp := by
  induction hC generalizing μ Γ l ρ σ s k with
  | nil =>
    exact .inl ⟨μ, l, ρ, σ, s, CodeOk3.refl hE hM hL hfr⟩
  | @cons sc id ins md rest' i is hI _ hR ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    obtain ⟨hw1, hwr⟩ := wfList_cons hw
    obtain ⟨hxa1, hxar⟩ := ArgvFree.cons hxa
    have hN' : ((sc ++ [slotOf id]) ++ codeSlots rest').filterMap _root_.id |>.Nodup := by
      simpa [codeSlots] using hN
    have hN1 : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup :=
      hN'.sublist ((List.sublist_append_left _ _).filterMap _)
    have hs : ∀ x, (((id, ins), md) : (instr_id × instr dtyp) × Equiv.Corr.VMd).1.1 = IId x →
        some x ∉ codeSlots rest' := by
      intro x hid hm
      change id = IId x at hid; subst hid
      have h3 : ((sc ++ [slotOf (IId x)]) ++ codeSlots rest').filterMap _root_.id =
          (sc.filterMap _root_.id ++ [x]) ++ (codeSlots rest').filterMap _root_.id := by
        simp [slotOf]
      rw [h3] at hN'
      exact (List.nodup_append.1 hN').2.2 x (by simp) x (List.mem_filterMap.2 ⟨some x, hm, rfl⟩) rfl
    have hcons : (((id, ins), md) :: rest' : code dtyp) = [((id, ins), md)] ++ rest' := rfl
    have hP1 : ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true :=
      hP _ (List.mem_cons_self ..)
    have hPr : ∀ vi ∈ rest', ∀ y ∈ Equiv.Corr.instrOpdsD vi.1.2, Equiv.Corr.opdPtrOkD y = true :=
      fun vi hvi => hP vi (List.mem_cons_of_mem _ hvi)
    rcases instr_sim3 cfg f fn lb o ha hb hE hI hF1 hN1 hw1 hL hxa1 hM hA hVf hfr hP1 with
      ⟨μ1, l1, ρ1, σ1, s1, hO1⟩ | ⟨msg, why, s', hV, hS⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ2, l2, ρ2, σ2, s2, hpre, hisp, hlen, hO2, hEx, hZ⟩
    · -- the head instruction ran: the rest from the new state
      have hO1c := hO1
      obtain ⟨-, hE1, hM1, hL1, -, -, -, hVF1, hLF1, hV1, hS1⟩ := hO1c
      have e0 : Γ ++ ([i].map Inst.resultTy).toArray = Γ.push i.resultTy := by
        simp [← Array.append_singleton]
      rw [e0] at hE1
      have hE1' : EnvRel μ1.ι (sc ++ [slotOf id]) (Γ.push i.resultTy) l1 ρ1 := by
        simpa [codeSlots] using hE1
      have hVf1 : ∃ fs fr, σ1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr := by
        obtain ⟨fs, fr, h⟩ := hVf
        obtain ⟨f', h'⟩ := hVF1 fs fr h
        exact ⟨fs, f', h'⟩
      rcases ih (μ := μ1) (Γ := Γ.push i.resultTy) (l := l1) (ρ := ρ1) (σ := σ1) (s := s1)
          (k := k + 1) hE1' hFr hN' hwr hL1 hxar hM1 (hLF1.accessFree hA) hVf1
          hLF1.frames_ne hPr with
        ⟨μ3, l3, ρ3, σ3, s3, hO3⟩ | ⟨msg, why, s', hV, hS⟩ |
        ⟨pre1, post, vi, isp1, isp2, μ2, l2, ρ2, σ2, s2, hpre, hisp, hlen, hO2, hEx, hZ⟩
      · exact .inl ⟨μ3, l3, ρ3, σ3, s3, CodeOk3.cons hO1 hO3 (fun x h => hs x h)⟩
      · right; left
        refine ⟨msg, why, s', fun r hU hI va kv st h1 h2 => ?_, fun call t rest => ?_⟩
        · rw [hcons, denote_code_append, bind_bind]
          exact (hV1 r va (fun _ => ITree.bind (denote_code rest' va) kv) st h1 h2).trans
            (hV r hU hI va kv _ rfl rfl)
        · have := hS1 call t (is ++ rest)
          rw [List.singleton_append] at this
          rw [List.cons_append, this]; exact hS call t rest
      · right; right
        have hs' : ∀ x, id = IId x → some x ∉ codeSlots pre1 := by
          intro x h hm; apply hs x h; rw [hpre]; simp [codeSlots] at hm ⊢; exact .inl hm
        refine ⟨((id, ins), md) :: pre1, post, vi, i :: isp1, isp2, μ2, l2, ρ2, σ2, s2,
          by rw [hpre]; rfl, by rw [hisp]; rfl, by simp [hlen], CodeOk3.cons hO1 hO2 hs',
          hEx, fun h => absurd h (List.cons_ne_nil _ _)⟩
    · -- UB at the head
      right; left
      refine ⟨msg, why, s', fun r hU hI va kv st h1 h2 => ?_, fun call t rest => ?_⟩
      · rw [hcons, denote_code_append, bind_bind]
        exact hV r hU hI va (fun _ => ITree.bind (denote_code rest' va) kv) st h1 h2
      · have := hS call t (is ++ rest)
        rw [List.singleton_append] at this
        rw [List.cons_append]; exact this
    · -- excused at the head
      right; right
      refine ⟨pre1, post ++ rest', vi, isp1, isp2 ++ is, μ2, l2, ρ2, σ2, s2, ?_, ?_, hlen, hO2,
        hEx, hZ⟩
      · rw [hcons, hpre]; simp
      · rw [show i :: is = [i] ++ is from rfl, hisp]; simp

/-- **An F3 block's code up to its first call** (part 3): `InstrF2.code_call_sim2` with
`CodeSim3` for the prefix. -/
theorem code_call_sim3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {pre rest : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {is : List Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (ha : Bool) (k : Nat)
    (hb : cfg.budget = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hC : CodeRel m sc (pre ++ ((id, ins), md) :: rest) is)
    (hF : pre.all (fun p => instrOkD3 false [] ha p.1) = true)
    (hN : ((sc ++ codeSlots pre).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k is = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ) (hxa : ArgvFree ex pre)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (hP : ∀ vi ∈ pre, ∀ y ∈ Equiv.Corr.instrOpdsD vi.1.2, Equiv.Corr.opdPtrOkD y = true) :
    ∃ (isp : List Inst) (ic : Inst) (isr : List Inst),
      is = isp ++ ic :: isr ∧ CodeRel m sc pre isp ∧
      InstRel m (sc ++ codeSlots pre) id ins md ic ∧
      CodeRel m (sc ++ codeSlots pre ++ [slotOf id]) rest isr ∧
      LLVM2Lean.IR.Inst.wf m (Γ ++ (isp.map Inst.resultTy).toArray) ic = .ok () ∧
      LLVM2Lean.IR.Inst.wfList m ((Γ ++ (isp.map Inst.resultTy).toArray).push ic.resultTy)
        (k + isp.length + 1) isr = .ok () ∧
      CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s pre isp := by
  obtain ⟨isp, is₂, rfl, hCp, hC2⟩ := Equiv.Sim.CodeCall.codeRel_append hC
  cases hC2 with
  | @cons _ _ _ _ _ ic isr hI _ hR =>
  obtain ⟨hwp, hw2⟩ := Equiv.Sim.CodeCall.wfList_append hw
  obtain ⟨hwc, hwr⟩ := wfList_cons hw2
  exact ⟨isp, ic, isr, rfl, hCp, hI, hR, hwc, hwr,
    prefix_sim3 cfg f fn lb o ha k hb hE hCp hF hN hwp hL hxa hM hA hVf hfr hP⟩

end Block

end Equiv.Sim.InstrF3
