import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Refine.State
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Sem.RunSimp
import FVM.Core.Choice.Congruence
import FVM.Core.Choice.RelocWalk
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step
import FVM.Core.Effects.Rets

/-!
# Instruction-level refinement for the LLVM instance

(docs: refinement, "Refinement between LLVM programs")

The bridge between the memory laws of `Refine/Mem.lean` (pure functions on `Mem`) and
`SemM.RefinedBy` on the semantic monad `M`:

* **`Outcome.IsUB`**, the `U` of the LLVM instance: only `ub` outcomes are ⊤ (`unsupported`,
  `illFormed`, `oom`, … must be matched exactly).
* **`Reloc` for the state primitives** (`reloc_getMem`, `reloc_memWrite`, `reloc_liftMem`, …): the
  side condition of every congruence (`FVM/Core/Choice/Congruence.lean`). A state access is
  relocatable when it ignores the internal counter, which every accessor of `St` but `ticks` does.
* **The memory operations under `StRel j`** (`refines_memRead`, `refines_memWrite`,
  `refines_liftMem`): a memory law (`ExRefines` on `Mem`) is a refinement of the `M` step.
* **Resolving and dropping internal choices** (`refines_choose_left`, `refines_drop_choose`): the
  source may answer an internal choice as it likes (`freeze`, an allocation's success); this is
  what every optimisation of `LLVM2Lean/Tests/IR/Refine` uses.
-/

open Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.SemM FVM.HasTicks
variable {w : Who}

/-- The UB outcomes: the `U` of `SemM.RefinedBy` for the LLVM instance. -/
def Outcome.IsUB : Outcome → Prop
  | .ub _ => True
  | _ => False

@[simp] theorem Outcome.isUB_ub (why : String) : Outcome.IsUB (.ub why) := trivial

variable {α β : Type}

/-! ## The state at another internal counter (`atInt`) -/

@[simp] theorem atInt_mem (s : St) (t : Nat) : (atInt s t).mem = s.mem := rfl
@[simp] theorem atInt_addrs (s : St) (t : Nat) : (atInt s t).addrs = s.addrs := rfl
@[simp] theorem atInt_active (s : St) (t : Nat) : (atInt s t).active = s.active := rfl
@[simp] theorem atInt_eh (s : St) (t : Nat) : (atInt s t).eh = s.eh := rfl

theorem atInt_setMem (s : St) (m : Mem) (t : Nat) : atInt (s.setMem m) t = (atInt s t).setMem m :=
  rfl

/-! ## `Reloc` for the state primitives -/

/-- The semantics' `liftExcept` is the generic one (`liftExcept_eq`). -/
@[semwalk] theorem reloc_liftExcept (x : Except Outcome α) : Reloc (liftExcept x : M α) := by
  rw [liftExcept_eq]; exact SemM.reloc_liftExcept x

theorem reloc_getMem : Reloc (getMem : M Mem) :=
  reloc_get_bind (fun _ _ => rfl) (fun _ => reloc_pure _)

theorem reloc_getAddrs : Reloc (getAddrs : M Addrs) :=
  reloc_get_bind (fun _ _ => rfl) (fun _ => reloc_pure _)

theorem reloc_setMem (m : Mem) : Reloc (setMem m : M Unit) :=
  reloc_modify fun _ _ => rfl

theorem reloc_memRead (f : Mem → Except Outcome α) : Reloc (memRead f) :=
  reloc_bind reloc_getMem fun _ => reloc_liftExcept _

theorem reloc_memWrite (f : Mem → Except Outcome Mem) : Reloc (memWrite f) :=
  reloc_bind reloc_getMem fun _ => reloc_bind (reloc_liftExcept _) fun _ => reloc_setMem _

theorem reloc_liftMem (f : Mem → Except Outcome (α × Mem)) : Reloc (liftMem f) :=
  reloc_bind reloc_getMem fun _ => reloc_bind (reloc_liftExcept _) fun p =>
    reloc_bind (reloc_setMem p.2) fun _ => reloc_pure _

theorem reloc_chooseInt : Reloc (chooseInt : M Nat) := reloc_choose .int

/-- A request at `Mem` (content or record, `IR/Sem/Access.lean`) is its memory operation. -/
theorem reloc_access {β : Type} (r : CReq β) : Reloc (LHeap.access (H := Mem) w r) := by
  cases r <;> simp only [access_mem, memAccess] <;> first
    | exact reloc_memRead _ | exact reloc_memWrite _ | exact reloc_liftMem _ | exact reloc_pure _
    | (split <;> exact reloc_memWrite _)

attribute [semwalk] reloc_getMem reloc_getAddrs reloc_setMem reloc_memRead reloc_memWrite
  reloc_liftMem reloc_access

/-- An OS request at `Mem` is the plain one (`osReqPlain`): it reads or replaces the OS state,
which the internal counter is not part of. -/
theorem reloc_osReq {β : Type} (r : OSReq β) : Reloc (LHeap.osReq (H := Mem) w r) := by
  show Reloc (osReqPlain r : M β)
  cases r <;> simp only [osReqPlain]
  · exact reloc_get_bind (fun _ _ => rfl) fun _ => reloc_pure _
  · exact reloc_modify fun _ _ => rfl
  · exact reloc_pure _
  · exact reloc_pure _
  · exact reloc_get_bind (fun _ _ => rfl) fun _ => reloc_pure _
  · exact reloc_pure _
  · refine reloc_get_bind (fun _ _ => rfl) fun _ => ?_
    split
    · exact reloc_bind (reloc_modify fun _ _ => rfl) fun _ => reloc_pure _
    · exact reloc_pure _

attribute [semwalk] reloc_osReq

/-- The main-thread gate (`Sys.onMain`) runs the entry or is `unsupported`. -/
theorem reloc_onMain [Who] {α : Type} {x : M α} (hx : Reloc x) : Reloc (Sys.onMain x) := by
  unfold Sys.onMain; split
  · exact hx
  · exact reloc_throw _

attribute [semwalk] reloc_onMain

/-! ## The OS entry (`Sem/Sys/Ops.lean`), given its copies and answers

`Sys.exec` is the gate, the start and the call's first section (`Sys.runSection`), `Sys.resume` the
gate and a later section; a section is the instance's OS requests (`reloc_osReq`), copies and
answers. The copies are the C library's checked reads and stores (`Libc.readArea`,
`Libc.storeBytes`) and the answers `chooseEnvs`, whose `Reloc` lemmas come later
(`Refine/Reloc/Env.lean`, `reloc_libcReadArea`, `reloc_chooseEnvs`): the lemmas here take them as
premises (`hE`, `hIn`, `hOut`), which that module discharges. -/

/-- A list's effects, in order (`List.forM`). -/
theorem reloc_forM {γ : Type} {f : γ → M PUnit} (hf : ∀ a, Reloc (f a)) :
    ∀ l : List γ, Reloc (l.forM f)
  | [] => reloc_pure _
  | a :: l => reloc_bind (hf a) fun _ => reloc_forM hf l

attribute [semwalk] reloc_forM

/-- The environment's answer to a question (`Sys.draw`), given the answers' (`chooseEnvs`). -/
theorem reloc_draw_of (hE : ∀ n, Reloc (chooseEnvs n : M (List Nat))) (q : OS.Ask) :
    Reloc (Sys.draw q : M OS.Answer) := by
  unfold Sys.draw; split
  · exact reloc_pure _
  · exact reloc_bind (reloc_choose _) fun _ => reloc_bind (hE _) fun _ => reloc_pure _

/-- The start at the first OS entry (`Sys.ensureStarted`), given the answers' (`chooseEnvs`). -/
theorem reloc_ensureStarted_of (hE : ∀ n, Reloc (chooseEnvs n : M (List Nat))) (cfg : SemCfg) :
    Reloc (Sys.ensureStarted cfg : M Unit) := by
  unfold Sys.ensureStarted Sys.startAnswers; semwalk
  all_goals exact hE _

/-- The source's word at a point of a call (`Sys.src`), given the answers' (`chooseEnvs`). -/
theorem reloc_src_of (hE : ∀ n, Reloc (chooseEnvs n : M (List Nat))) (cfg : SemCfg)
    (p : Sys.Point) : Reloc (Sys.src cfg p : M (Option (List Nat))) := by
  unfold Sys.src; semwalk
  all_goals first | exact hE _ | exact reloc_throw _

/-- The answer to a question (`Sys.answer`), given the answers' (`chooseEnvs`). -/
theorem reloc_answer_of (hE : ∀ n, Reloc (chooseEnvs n : M (List Nat))) (cfg : SemCfg)
    (q : OS.Ask) : Reloc (Sys.answer cfg q : M OS.Answer) := by
  have hS := reloc_src_of (w := w) hE cfg
  have hD := reloc_draw_of hE
  unfold Sys.answer; semwalk
  all_goals first | exact hS _ | exact hD _

/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`), given
its copies' and answers'. -/
theorem reloc_osRun_of {cfg : SemCfg} (hE : ∀ n, Reloc (chooseEnvs n : M (List Nat)))
    (hIn : ∀ p n, Reloc (Sys.copyIn cfg p n : M (List UInt8)))
    (hOut : ∀ p bs, Reloc (Sys.copyOut cfg p bs : M Unit)) {A R : Type}
    (sp : OS.Spec PosixExt A Val R) (a : A) : Reloc ((Sys.osOps cfg).run sp a : M (Option R)) := by
  have hD := reloc_answer_of (w := w) hE cfg
  have hS := reloc_src_of (w := w) hE cfg
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  semwalk
  all_goals first | exact hIn _ _ | exact hOut _ _ | exact hD _ | exact hS _

/-- One section of a call (`Sys.runSection`), given its copies' and answers'. -/
theorem reloc_runSection_of {cfg : SemCfg} (hE : ∀ n, Reloc (chooseEnvs n : M (List Nat)))
    (hIn : ∀ p n, Reloc (Sys.copyIn cfg p n : M (List UInt8)))
    (hOut : ∀ p bs, Reloc (Sys.copyOut cfg p bs : M Unit))
    (c : OS.Linux.Call Val) : Reloc (Sys.runSection cfg c : M Sys.Ret) := by
  have hR := reloc_osRun_of hE hIn hOut (OS.Linux.Table.spec (X := PosixExt)) c
  unfold Sys.runSection; semwalk
  all_goals first | exact hR | exact reloc_throw _

/-- **A call that goes on in a later step** (`Sys.resume`) ignores the internal counter, given its
copies' and answers'. -/
theorem reloc_sysResume_of {cfg : SemCfg} (hE : ∀ n, Reloc (chooseEnvs n : M (List Nat)))
    (hIn : ∀ p n, Reloc (Sys.copyIn cfg p n : M (List UInt8)))
    (hOut : ∀ p bs, Reloc (Sys.copyOut cfg p bs : M Unit))
    (c : OS.Linux.Call Val) : Reloc (Sys.resume cfg c : M Sys.Ret) := by
  have hC := reloc_runSection_of hE hIn hOut c
  have hS := reloc_src_of (w := w) hE cfg
  unfold Sys.resume; semwalk
  all_goals first | exact hC | exact hS _ | exact reloc_throw _

/-- **A system call through the kernel's table** (`Sys.exec`) ignores the internal counter,
given its copies' and answers' (discharged in `Refine/Reloc/Env.lean`). -/
theorem reloc_sysExec_of {cfg : SemCfg} (hE : ∀ n, Reloc (chooseEnvs n : M (List Nat)))
    (hIn : ∀ p n, Reloc (Sys.copyIn cfg p n : M (List UInt8)))
    (hOut : ∀ p bs, Reloc (Sys.copyOut cfg p bs : M Unit)) (pointer : Nat → Val) (n : Nat)
    (args : List Nat) : Reloc (Sys.exec cfg pointer n args : M Sys.Ret) := by
  have hS := reloc_ensureStarted_of (w := w) hE cfg
  have hC := reloc_runSection_of hE hIn hOut
  have hP := reloc_src_of (w := w) hE cfg
  unfold Sys.exec; semwalk
  all_goals first | exact hS | exact hC _ | exact hP _ | exact reloc_throw _

/-! ## Resolving and dropping internal choices -/

/-- **The source resolves an internal choice**: answering `n` to the next internal choice, the
source refines the target if its continuation at `n` does. -/
theorem refines_choose_left {Rv : α → β → Prop} {f : Nat → M α} {k : M β} (n : Nat)
    (hf : Reloc (f n)) (h : RefinedBy Outcome.IsUB Rv IntEqv (f n) k) :
    RefinedBy Outcome.IsUB Rv IntEqv (chooseInt >>= f) k := by
  intro env ss st hst i
  obtain ⟨i'', hi''⟩ := h env (bump ss .int) st (intEqv_bump_int_left.mpr hst) i
  refine ⟨fun p => if p = tick ss .int then n else i'' p, ?_⟩
  rw [run_bind_ok (run_choose _ _ _), T.prepend_nil]
  simp only [Orc.get, ite_true]
  rw [hf.same (i := i'') (fun j hj => by
    simp only [tick_bump_self] at hj
    simp only [show j ≠ tick ss .int by omega, ite_false])]
  exact hi''

/-- **Dropping an internal choice the source does not use.** -/
theorem refines_drop_choose {Rv : α → α → Prop} (hR : ∀ a, Rv a a) {k : M α} (hk : Reloc k) :
    RefinedBy Outcome.IsUB Rv IntEqv (chooseInt >>= fun _ => k) k :=
  refines_choose_left 0 hk (refines_refl hR hk)

/-- A common relocatable prefix, then refining continuations. -/
theorem refines_bind_refl {γ : Type} {Rv : β → γ → Prop} {x : M α} {f : α → M β} {g : α → M γ}
    (hx : Reloc x) (hf : ∀ a, Reloc (f a))
    (h : ∀ a, RefinedBy Outcome.IsUB Rv IntEqv (f a) (g a)) :
    RefinedBy Outcome.IsUB Rv IntEqv (x >>= f) (x >>= g) :=
  refines_bind hx hf (refines_refl (fun _ => rfl) hx) fun a _ hab => hab ▸ h a

/-- A refinement of rewritten programs. -/
theorem RefinedBy.of_eq {Rs : St → St → Prop} {Rv : α → β → Prop} {x x' : M α} {y y' : M β}
    (h : RefinedBy Outcome.IsUB Rv Rs x' y') (hx : x = x') (hy : y = y') :
    RefinedBy Outcome.IsUB Rv Rs x y := hx ▸ hy ▸ h

/-! ## Memory operations under `StRel j` -/

section MemOps

variable {j : Inj}

theorem StRel.setMem {ss st : St} (h : StRel j ss st) {m m' : Mem} (hm : MemRel j m m') :
    StRel j (ss.setMem m) (st.setMem m') :=
  { h with mem := hm }

/-- **A memory update** related by a memory law refines. -/
theorem refines_memWrite {f g : Mem → Except Outcome Mem}
    (h : ∀ ms mt, MemRel j ms mt → ExRefines (MemRel j) (f ms) (g mt)) :
    RefinedBy Outcome.IsUB Eq (StRel j) (memWrite f) (memWrite g) := by
  intro env ss st hst i
  refine ⟨i, ?_⟩
  rw [run_memWrite, run_memWrite]
  have hr := h _ _ hst.mem
  generalize f ss.mem = x at hr ⊢
  generalize g st.mem = y at hr ⊢
  cases hr with
  | ub why t => exact .inl trivial
  | err e => exact .inr ⟨rfl, rfl, hst⟩
  | ok hm => exact .inr ⟨rfl, rfl, hst.setMem hm⟩

/-- **A memory read** related by a memory law refines. -/
theorem refines_memRead {R : α → β → Prop} {f : Mem → Except Outcome α}
    {g : Mem → Except Outcome β} (h : ∀ ms mt, MemRel j ms mt → ExRefines R (f ms) (g mt)) :
    RefinedBy Outcome.IsUB R (StRel j) (memRead f) (memRead g) := by
  intro env ss st hst i
  refine ⟨i, ?_⟩
  rw [run_memRead, run_memRead]
  have hr := h _ _ hst.mem
  generalize f ss.mem = x at hr ⊢
  generalize g st.mem = y at hr ⊢
  cases hr with
  | ub why t => exact .inl trivial
  | err e => exact .inr ⟨rfl, rfl, hst⟩
  | ok ha => exact .inr ⟨rfl, ha, hst⟩

/-- **A memory operation with a result** (allocation) related by a memory law refines. -/
theorem refines_liftMem {R : α → β → Prop} {f : Mem → Except Outcome (α × Mem)}
    {g : Mem → Except Outcome (β × Mem)}
    (h : ∀ ms mt, MemRel j ms mt → ExRefines (fun r r' => R r.1 r'.1 ∧ MemRel j r.2 r'.2)
      (f ms) (g mt)) :
    RefinedBy Outcome.IsUB R (StRel j) (liftMem f) (liftMem g) := by
  intro env ss st hst i
  refine ⟨i, ?_⟩
  rw [run_liftMem, run_liftMem]
  have hr := h _ _ hst.mem
  generalize f ss.mem = x at hr ⊢
  generalize g st.mem = y at hr ⊢
  cases hr with
  | ub why t => exact .inl trivial
  | err e => exact .inr ⟨rfl, rfl, hst⟩
  | ok ha => exact .inr ⟨rfl, ha.1, hst.setMem ha.2⟩

/-- `load` at a scalar type under `StRel j`. -/
theorem refines_load {t : Ty} (ht : t.scalar = true) {p q : PPtr} (hp : PPtr.InjRefines j p q)
    (a : Nat) :
    RefinedBy Outcome.IsUB (Val.InjRefines j) (StRel j) (memRead (·.load t p a))
      (memRead (·.load t q a)) :=
  refines_memRead fun _ _ h => h.load ht hp a

/-- `store` at a scalar type under `StRel j`. -/
theorem refines_store {t : Ty} (ht : t.scalar = true) {p q : PPtr} (hp : PPtr.InjRefines j p q)
    {v v' : Val} (hv : Val.InjRefines j v v') (a : Nat) :
    RefinedBy Outcome.IsUB Eq (StRel j) (memWrite (·.store t p v a)) (memWrite (·.store t q v' a)) :=
  refines_memWrite fun _ _ h => h.store ht hp hv a

/-- `free` under `StRel j`. -/
theorem refines_free (fam : Fam) {p q : PPtr} (hp : PPtr.InjRefines j p q) :
    RefinedBy Outcome.IsUB Eq (StRel j) (memWrite (·.free fam p)) (memWrite (·.free fam q)) :=
  refines_memWrite fun _ _ h => h.free fam hp

/-- `memcpy` under `StRel j`. -/
theorem refines_memcpy {d d' s s' : PPtr} (hd : PPtr.InjRefines j d d')
    (hs : PPtr.InjRefines j s s') (len : Nat) :
    RefinedBy Outcome.IsUB Eq (StRel j) (memWrite (·.memcpy d s len)) (memWrite (·.memcpy d' s' len)) :=
  refines_memWrite fun _ _ h => h.memcpy hd hs len

/-- `memset` under `StRel j`. -/
theorem refines_memset {p q : PPtr} (hp : PPtr.InjRefines j p q) (v : PVal 8) (len : Nat) :
    RefinedBy Outcome.IsUB Eq (StRel j) (memWrite (·.memset p v len)) (memWrite (·.memset q v len)) :=
  refines_memWrite fun _ _ h => h.memset hp v len

/-- `popFrame` under `StRel j`. -/
theorem refines_popFrame :
    RefinedBy Outcome.IsUB Eq (StRel j) (memWrite Mem.popFrame) (memWrite Mem.popFrame) :=
  refines_memWrite fun _ _ h => h.popFrame

/-- The function-entry frame push, with its stack charge, under `StRel j`. -/
theorem refines_pushFrameB (cfg : SemCfg) (f : Nat) :
    RefinedBy Outcome.IsUB Eq (StRel j) (memWrite (·.pushFrameB cfg f)) (memWrite (·.pushFrameB cfg f)) :=
  refines_memWrite fun _ _ h => h.pushFrameB cfg f

end MemOps

/-! ## Programs equal by their runs; state reads -/

/-- Two programs of `M` with the same runs are equal: `SemM.ext` at `M`. -/
theorem M.ext {x y : M α} (h : ∀ o s, x.run o s = y.run o s) : x = y :=
  SemM.ext h

attribute [simp] getMem_bind_const

/-- A memory update that changes nothing is no step at all. -/
theorem memWrite_eq_pure {f : Mem → Except Outcome Mem} (hf : ∀ m, f m = .ok m) :
    memWrite f = pure () :=
  M.ext fun o s => by
    rw [run_memWrite, hf, run_pure]
    rfl

/-- An allocation that returns `a` and changes nothing (a failed `malloc`) is `pure a`. -/
theorem liftMem_eq_pure {f : Mem → Except Outcome (α × Mem)} {a : α} (hf : ∀ m, f m = .ok (a, m)) :
    liftMem f = pure a :=
  M.ext fun o s => by
    rw [run_liftMem, hf, run_pure]
    rfl

/-- **A state-dependent source step**: the source reads the memory; where `P` holds of it, the
source continues as `K'`; elsewhere its run is UB. -/
theorem refines_getMem_left {Rv : α → β → Prop} {K : Mem → M α} {y : M β} (P : Mem → Prop)
    {K' : M α} (hK : ∀ m, P m → K m = K') (h : RefinedBy Outcome.IsUB Rv IntEqv K' y)
    (hub : ∀ m, ¬ P m → ∀ o s, s.mem = m → isUB Outcome.IsUB ((K m).run o s)) :
    RefinedBy Outcome.IsUB Rv IntEqv (getMem >>= K) y := by
  intro env ss st hst i
  have e : ∀ o, (getMem >>= K).run o ss = (K ss.mem).run o ss := fun o => by
    rw [run_bind_ok (run_getMem o ss), T.prepend_nil]
  by_cases hP : P ss.mem
  · obtain ⟨i', hi'⟩ := h env ss st hst i
    exact ⟨i', by rw [e, hK _ hP]; exact hi'⟩
  · exact ⟨i, .inl (by rw [e]; exact hub _ hP _ _ rfl)⟩

/-- `refines_getMem_left` for the whole state: a source that reads the state and goes on as `K'` on
the states satisfying `P`, and is UB on the others, refines what `K'` refines. -/
theorem refines_get_left {Rv : α → β → Prop} {K : St → M α} {y : M β} (P : St → Prop)
    {K' : M α} (hK : ∀ s, P s → K s = K') (h : RefinedBy Outcome.IsUB Rv IntEqv K' y)
    (hub : ∀ s, ¬ P s → ∀ o, isUB Outcome.IsUB ((K s).run o s)) :
    RefinedBy Outcome.IsUB Rv IntEqv (get >>= K) y := by
  intro env ss st hst i
  have e : ∀ o, (get >>= K).run o ss = (K ss).run o ss := fun o => by
    rw [run_bind_ok (run_get o ss), T.prepend_nil]
  by_cases hP : P ss
  · obtain ⟨i', hi'⟩ := h env ss st hst i
    exact ⟨i', by rw [e, hK _ hP]; exact hi'⟩
  · exact ⟨i, .inl (by rw [e]; exact hub _ hP _)⟩

/-- A source that throws UB right away refines anything. -/
theorem isUB_ub_bind {f : α → M β} (why : String) (o : Orc) (s : St) :
    isUB Outcome.IsUB ((ub why >>= f : M β).run o s) := by
  rw [ub, run_bind_error (run_throw _ _ _)]; trivial

/-! ## Choices between implementations -/

/-- **A choice between two implementations** (`Decoders.either`, the shape of `llvm.fmuladd`:
fused or unfused) is refined by the first. -/
theorem refines_either_left {x y : M α} (hx : Reloc x) :
    RefinedBy Outcome.IsUB Eq IntEqv (either .int x y) x := by
  simp only [either, chooseBool, decode_eq_map, bind_map_left]
  refine refines_choose_left 1 ?_ ?_ <;> simp only [decBool] <;> simp
  · exact hx
  · exact refines_refl (fun _ => rfl) hx

/-- … and by the second. -/
theorem refines_either_right {x y : M α} (hy : Reloc y) :
    RefinedBy Outcome.IsUB Eq IntEqv (either .int x y) y := by
  simp only [either, chooseBool, decode_eq_map, bind_map_left]
  refine refines_choose_left 0 ?_ ?_ <;> simp only [decBool] <;> simp
  · exact hy
  · exact refines_refl (fun _ => rfl) hy

/-- **`odr` resolution** (`Decoders.chooseDef`, docs: modules and global values, "odr definitions"):
a call of an `odr` function whose definition is an internal choice is refined by any one of its
definitions. -/
theorem refines_odrCall {defs : List (M α)} (hne : defs ≠ []) (k : Nat) (hk : k < defs.length)
    (hd : Reloc defs[k]) : RefinedBy Outcome.IsUB Eq IntEqv (chooseDef .int defs hne) defs[k] := by
  unfold chooseDef
  refine refines_choose_left k ?_ ?_ <;> simp only [Nat.mod_eq_of_lt hk]
  · exact hd
  · exact refines_refl (fun _ => rfl) hd

/-! ## Boundary checks of a pointer with no attribute -/

/-- Two reads of the memory with no step between them read the same memory. -/
theorem getMem_bind_getMem (k : Mem → Mem → M α) :
    (getMem >>= fun m => getMem >>= fun m' => k m m') = (getMem >>= fun m => k m m) :=
  M.ext fun o s => by
    rw [run_bind_ok (run_getMem o s), T.prepend_nil, run_bind_ok (run_getMem o s), T.prepend_nil,
      run_bind_ok (run_getMem o s), T.prepend_nil]

/-- The value check of a pointer with no metadata: a pointer whose block does not exist becomes
poison (its address is unknown, `ValMd.applyLeaf`). -/
theorem ValMd.applyLeaf_empty_ptr (p : PPtr) :
    ValMd.applyLeaf {} (.ptr p) =
      (getMem >>= fun m => pure (.ptr (if (p.addr? m).isSome then p else .poison))) := by
  simp only [ValMd.applyLeaf_ptr_mem]
  congr 1; funext m
  cases p.addr? m <;> simp

theorem ValMd.apply_empty_ptr (p : PPtr) :
    ValMd.apply {} (.ptr p) =
      (getMem >>= fun m => pure (.ptr (if (p.addr? m).isSome then p else .poison))) := by
  simp only [ValMd.apply, Val.noFPClass_none, ValMd.applyLeaf_empty_ptr, bind_assoc, pure_bind]
  simp

theorem checkAttrs_empty_ptr (what : String) (p : PPtr) :
    checkAttrs what {} (.ptr p) =
      (getMem >>= fun m => pure (.ptr (if (p.addr? m).isSome then p else .poison))) := by
  simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
  simp [ValMd.applyPoison, ValMd.applyLeaf_empty_ptr]

/-- A pointer that passed the check passes it again. -/
@[simp] theorem PPtr.addr?_check (m : Mem) (p : PPtr) :
    PPtr.addr? m (if (PPtr.addr? m p).isSome = true then p else .poison) = PPtr.addr? m p := by
  split
  · rfl
  · rename_i h
    cases e : PPtr.addr? m p with
    | none => rfl
    | some a => rw [e] at h; exact absurd rfl h

@[simp] theorem ite_check {β : Type} (b : Bool) (x y : β) :
    (if b = true then (if b = true then x else y) else y) = if b = true then x else y := by
  cases b <;> rfl

@[simp] theorem Val.hasPoison_check (b : Bool) (p : Ptr) :
    (Val.ptr (if b = true then PPtr.val p else PPtr.poison)).hasPoison = !b := by
  cases b <;> rfl

theorem ValMd.apply_empty_unit : ValMd.apply {} .unit = pure .unit := by
  simp [ValMd.apply, ValMd.applyLeaf]

theorem checkAttrs_empty_unit (what : String) : checkAttrs what {} .unit = pure .unit := by
  simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
  simp [ValMd.applyPoison, ValMd.applyLeaf]

theorem reloc_popFrame : Reloc popFrame :=
  popFrame_mem ▸ reloc_bind (reloc_memWrite _) fun _ => reloc_modify fun _ _ => rfl

theorem ite_bind' {β : Type} (c : Prop) [Decidable c] (x y : M α) (f : α → M β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

/-- A failed `malloc` (the internal answer `succeed = false`) returns null and changes nothing. -/
theorem liftMem_malloc_fail (fam : Fam) (size align c : Nat) :
    liftMem (·.malloc fam size align false c) = pure Ptr.null :=
  liftMem_eq_pure fun m => by simp [Mem.malloc]

theorem ValMd.apply_empty_int {w : Nat} (x : BitVec w) :
    ValMd.apply {} (.int w (.val x)) = pure (.int w (.val x)) := by
  simp [ValMd.apply, ValMd.applyLeaf]

/-! ## Activation limits (`St.acts`) around a built-in -/

/-- Updating the activation limits by a function of the state that ignores the internal counter
commutes with an internal choice. -/
theorem modify_setActs_chooseInt {β : Type} (g : St → List Act)
    (hg : ∀ s, g (bump s .int) = g s) (k : Nat → M β) :
    ((modify fun s => s.setActs (g s)) >>= fun _ => chooseInt >>= k) =
      (chooseInt >>= fun n => (modify fun s => s.setActs (g s)) >>= fun _ => k n) :=
  M.ext fun o s => by
    rw [run_bind_ok (run_modify _ o s), T.prepend_nil, run_bind_ok (run_choose _ _ _),
      T.prepend_nil, run_bind_ok (run_choose _ _ _), T.prepend_nil,
      run_bind_ok (run_modify _ _ _), T.prepend_nil, hg]
    rfl

/-- Pushing limits then popping them is no step. -/
theorem push_pop_acts {β : Type} (a : St → Act) (k : Unit → M β) :
    ((modify fun s => s.setActs (a s :: s.acts)) >>= fun _ =>
      (modify fun s => s.setActs s.acts.tail) >>= k) = k () :=
  M.ext fun o s => by
    rw [run_bind_ok (run_modify _ o s), T.prepend_nil, run_bind_ok (run_modify _ _ _),
      T.prepend_nil]
    cases s; rfl

/-- **The activation mark, then the limits pushed by it** (`pushAct`, `withLimits`): at `Mem` the
mark is the block count (`CReq.actMark`), so the two are one update of the state. -/
theorem actMark_modify {β : Type} (nf : Bool) (f : Nat → St → St) (k : Unit → M β) :
    (LHeap.access (H := Mem) w (.actMark nf) >>= fun mark => (modify (f mark)) >>= k) =
      ((modify fun s => f s.mem.blocks.size s) >>= k) :=
  M.ext fun o s => by
    rw [run_bind_ok (run_access_actMark nf o s), T.prepend_nil, run_bind_ok (run_modify _ o s),
      run_bind_ok (run_modify _ o s)]

end LLVM2Lean.IR
