import Equiv.Sim.InstrFloat

/-!
# Straight-line code with float instructions

`Instr.code_sim` runs straight-line F0 code: the instruction prefix collapses to the
terminator **at the same state**, which holds because integer `Inst.exec` is `liftExcept`
(state- and oracle-free). F5's float instructions read the oracle (`pick`), so they advance the
oracle counters. This file states and proves the generalisation the glue (`BlockLock`) needs:

* `TicksOnly s s'`: `s'` is `s` with other oracle counters (`setTicks`). Every other field is
  unchanged (`mem`, `atexit`, `active`, ...: the `*_setTicks` simp lemmas of `StG`).
* `instrF_step`: an E1 float instruction (`E1Ok`, InstrFloat.lean) has a value `w` fixed before
  the oracle (`∃ w, ∀ o s`): every run at every oracle and state returns `w` with no event and a
  tick change only. (`w` is outside `∀ o` because the float `ValRel` is bit equality; the heap
  type needs `Inhabited`, for one sample state, which LLVM2Lean's `Mem` has.)
* `CodeRelF`: `CodeRel` with a second constructor for a float instruction (`FExpInstRel`), and the
  fragment conditions in the constructors (`instrOkD false none` for an integer instruction,
  `atomsF` for a float one).
* `instrLocalsF`/`codeLocalsF`: Vellvm's locals after the code, `opVal` or else `opValF`
  (`codeLocals` has no float step; `codeLocals_F` shows the two agree where `codeLocals` is
  defined), with `VRun_codeF`.
* `CodeE1 l c is`: E1 holds at every float instruction, in the locals that reach it.
* `codeF_sim`: `Instr.code_sim`'s statement with the state exposed. The left disjunct ends at
  `s'` with `TicksOnly s s'`; `o` and `s` are quantified inside both disjuncts, so the locals, the
  environment and the UB reason do not depend on the oracle.
* `codeRelF_of_codeRel`, `codeE1_int`: the integer instance (Instr.code_sim's hypotheses) is an
  instance of `codeF_sim`'s.

E3 instructions (an oracle per state) are not here: they cannot feed `BlockLock`, which fixes one
oracle for the run. They stay as InstrFloat's E3 lemmas.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv.Sim.VInstrFloat (opValF)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Sim.InstrFloat (FExpInstRel atomsF E1Ok)
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Ops (ResultRel runMG)
open Equiv.Corr (OpdRel ExpInstRel CodeRel InstRel codeSlots atomD opOkD instrOkD slotOf)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Term Block Func Module FnId Label Ret Outcome MG LHeap Who
  SemCfg CallTarget M St StG instsB termB FpCfg FFlags FTy PVal)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.CodeSim

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The frame: a tick change only -/

section Ticks
variable {H : Type}

/-- `s'` is `s` with other oracle counters: every other field of the state is unchanged. -/
def TicksOnly (s s' : StG H) : Prop := ∃ t, s' = FVM.HasTicks.setTicks s t

theorem TicksOnly.refl (s : StG H) : TicksOnly s s := ⟨s.ticks, by cases s; rfl⟩

theorem TicksOnly.trans {s s' s'' : StG H} (h : TicksOnly s s') (h' : TicksOnly s' s'') :
    TicksOnly s s'' := by
  obtain ⟨t, rfl⟩ := h; obtain ⟨t', rfl⟩ := h'; exact ⟨t', rfl⟩

theorem TicksOnly.bump (s : StG H) (k : FVM.ChoiceKind) : TicksOnly s (FVM.HasTicks.bump s k) :=
  ⟨_, rfl⟩

@[simp] theorem mem_hsetTicks (s : StG H) (t : FVM.Ticks) :
    (FVM.HasTicks.setTicks s t).mem = s.mem := rfl
@[simp] theorem atexit_hsetTicks (s : StG H) (t : FVM.Ticks) :
    (FVM.HasTicks.setTicks s t).atexit = s.atexit := rfl
@[simp] theorem active_hsetTicks (s : StG H) (t : FVM.Ticks) :
    (FVM.HasTicks.setTicks s t).active = s.active := rfl
@[simp] theorem addrs_hsetTicks (s : StG H) (t : FVM.Ticks) :
    (FVM.HasTicks.setTicks s t).addrs = s.addrs := rfl
@[simp] theorem acts_hsetTicks (s : StG H) (t : FVM.Ticks) :
    (FVM.HasTicks.setTicks s t).acts = s.acts := rfl
@[simp] theorem eh_hsetTicks (s : StG H) (t : FVM.Ticks) :
    (FVM.HasTicks.setTicks s t).eh = s.eh := rfl

/-- The fields other than the counters, under `TicksOnly`. -/
theorem TicksOnly.mem {s s' : StG H} (h : TicksOnly s s') : s'.mem = s.mem := by
  obtain ⟨t, rfl⟩ := h; rfl
theorem TicksOnly.atexit {s s' : StG H} (h : TicksOnly s s') : s'.atexit = s.atexit := by
  obtain ⟨t, rfl⟩ := h; rfl
theorem TicksOnly.active {s s' : StG H} (h : TicksOnly s s') : s'.active = s.active := by
  obtain ⟨t, rfl⟩ := h; rfl
theorem TicksOnly.frames {s s' : St} (h : TicksOnly s s') : s'.mem.frames = s.mem.frames := by
  rw [h.mem]

end Ticks

/-! ## Vellvm: the locals after code with float instructions -/

/-- The locals after one F5 instruction: `opVal` (F0), or else `opValF` (F5). They agree where
both are defined (conversions, `opVal_opValF`). -/
def instrLocalsF (l : local_env) : (instr_id × instr dtyp) × List (metadata dtyp) → Option local_env
  | ((IId id, INSTR_Op op), _) =>
      match opVal l op <|> opValF l op with
      | some (raise_ret v) => some (Maps.add id v l)
      | _ => none
  | _ => none

/-- The locals after a list of such instructions. -/
def codeLocalsF (l : local_env) : code dtyp → Option local_env
  | [] => some l
  | i :: c => (instrLocalsF l i).bind (fun l' => codeLocalsF l' c)

theorem instrLocals_F {l l' : local_env} {i : (instr_id × instr dtyp) × List (metadata dtyp)}
    (h : instrLocals l i = some l') : instrLocalsF l i = some l' := by
  unfold instrLocals at h
  split at h
  · rename_i id op md
    split at h
    · rename_i v hv
      cases h; simp [instrLocalsF, hv]
    · cases h
  · cases h

/-- `codeLocalsF` extends `codeLocals`: on F0 code they are the same. -/
theorem codeLocals_F {l l' : local_env} {c : code dtyp} (h : codeLocals l c = some l') :
    codeLocalsF l c = some l' := by
  induction c generalizing l with
  | nil => exact h
  | cons i c ih =>
    simp only [codeLocals, Option.bind_eq_some_iff] at h
    obtain ⟨l1, h1, h2⟩ := h
    simp [codeLocalsF, instrLocals_F h1, ih h2]

/-- Where `opValF` has a result, `opVal` has none or the same (the conversions both cover). -/
theorem opVal_orElse_opValF {l : local_env} {e : exp dtyp} {r : EOU dvalue}
    (h : opValF l e = some r) : (opVal l e <|> opValF l e) = some r := by
  cases e with
  | OP_Conversion conv dt a dt' =>
    cases conv with
    | CONV_Pure c =>
      simp only [opValF] at h
      simp only [opVal, h]; rfl
    | _ => simp_all [opVal, opValF]
  | _ => simp_all [opVal, opValF]

theorem instrLocalsF_opF {l : local_env} {x : raw_id} {e : exp dtyp} {md : List (metadata dtyp)}
    {v : dvalue} (h : opValF l e = some (raise_ret v)) :
    instrLocalsF l ((IId x, INSTR_Op e), md) = some (Maps.add x v l) := by
  simp [instrLocalsF, opVal_orElse_opValF h]

theorem VRun_instrF {R O : Type} (r : Runner R O) (i : (instr_id × instr dtyp) × List (metadata dtyp))
    (va : Option _) (k : Unit → CFGtop R) (s : FusedS) (l' : local_env)
    (h : instrLocalsF (locals s) i = some l') :
    TauTo (r.run (ITree.bind (denote_instr i va) k) s) (r.run (k ()) (withLocals s l')) := by
  unfold instrLocalsF at h
  split at h
  · rename_i id op md
    cases hv : opVal (locals s) op with
    | some r0 =>
      rw [hv] at h
      split at h
      · rename_i v hv'
        cases hv'; cases h
        exact VRun_instr_op r id op md va k s v hv
      · cases h
    | none =>
      rw [hv] at h
      split at h
      · rename_i v hv'
        cases h
        exact Equiv.Sim.VInstrFloat.VRun_instr_opF r id op md va k s v (by simpa using hv')
      · cases h
  · cases h

theorem VRun_codeF {R O : Type} (r : Runner R O) (c : code dtyp) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (l' : local_env) (h : codeLocalsF (locals s) c = some l') :
    TauTo (r.run (ITree.bind (denote_code c va) k) s) (r.run (k ()) (withLocals s l')) := by
  induction c generalizing s with
  | nil => cases h; rw [denote_code_nil, bind_ret_l]; exact .refl _
  | cons i c ih =>
    simp only [codeLocalsF, Option.bind_eq_some_iff] at h
    obtain ⟨l₁, h₁, h₂⟩ := h
    rw [denote_code_cons, bind_bind]
    refine (VRun_instrF r i va _ s l₁ h₁).trans ?_
    have := ih (withLocals s l₁) (by simpa using h₂)
    simpa using this

/-! ## One E1 float instruction, state exposed -/

section Inst
variable {H : Type} [LHeap H] [Who]

/-! ## Quiet computations: no event, a tick change only, no claimed error -/

/-- `m` runs at every oracle and state with no event, changes only the counters, and fails only
with a no-claim outcome (`unsupported`, `illFormed`): never UB or out-of-memory. -/

structure Quiet {α : Type} (m : MG H α) : Prop where
  run : ∀ (o : FVM.Orc) (s : StG H), ∃ r s', m.run o s = .ret [] (r, s') ∧ TicksOnly s s' ∧
    ∀ e, r = .error e → Equiv.Ops.Outcome.NoClaim e

omit [Who] in
theorem Quiet.pure {α : Type} (a : α) : Quiet (H := H) (pure a) :=
  ⟨fun o s => ⟨_, s, rfl, .refl s, by simp⟩⟩

omit [Who] in
theorem Quiet.throw {α : Type} (e : Outcome) (he : Equiv.Ops.Outcome.NoClaim e) :
    Quiet (H := H) (throw e : MG H α) :=
  ⟨fun o s => ⟨_, s, rfl, .refl s, by rintro e' ⟨⟩; exact he⟩⟩

omit [Who] in
theorem Quiet.bind {α β : Type} {x : MG H α} {f : α → MG H β} (hx : Quiet x)
    (hf : ∀ a, Quiet (f a)) : Quiet (x >>= f) := by
  constructor; intro o s
  obtain ⟨r, s₁, h, ht, hn⟩ := hx.run o s
  rw [FVM.SemM.run_bind, h]
  cases r with
  | ok a =>
    obtain ⟨r', s₂, h', ht', hn'⟩ := (hf a).run o s₁
    exact ⟨r', s₂, by simp [h'], ht.trans ht', hn'⟩
  | error e => exact ⟨.error e, s₁, rfl, ht, by rintro e' ⟨⟩; exact hn e rfl⟩

omit [Who] in
theorem Quiet.pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    Quiet (H := H) (LLVM2Lean.IR.pick fp cs) := by
  constructor; intro o s
  refine ⟨_, _, Equiv.Ops.pick_run fp cs o s, ?_, by simp⟩
  unfold Equiv.Ops.pickSt; split
  · exact .bump s _
  · exact .refl s

omit [Who] in
theorem Quiet.asInt (w : Nat) (v : Val) : Quiet (H := H) (Val.asInt w v) := by
  unfold Val.asInt
  split
  · split
    · exact .pure _
    · exact .throw _ trivial
  · exact .throw _ trivial

omit [Who] in
theorem Quiet.map {α β : Type} (g : α → β) {x : MG H α} (hx : Quiet x) : Quiet (g <$> x) := by
  rw [map_eq_pure_bind]; exact hx.bind fun _ => .pure _

omit [Who] in
theorem Quiet.unsupported {α : Type} (w : String) : Quiet (H := H) (LLVM2Lean.IR.unsupported w : MG H α) :=
  .throw _ trivial

macro "quiet" : tactic => `(tactic| repeat (first
  | exact Quiet.pure _ | exact Quiet.throw _ trivial | exact Quiet.unsupported _
  | exact Quiet.pick _ _ | exact Quiet.asInt _ _
  | (apply Quiet.bind) | (apply Quiet.map) | intro _ | split | dsimp only))
omit [Who] in
theorem Quiet.fbinVal (fp : FpCfg) (op : LLVM2Lean.IR.FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Quiet (H := H) (LLVM2Lean.IR.fbinVal fp op fl f a b) := by
  unfold LLVM2Lean.IR.fbinVal
  quiet

omit [Who] in
theorem Quiet.fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Quiet (H := H) (LLVM2Lean.IR.fnegVal fp fl f a) := by
  unfold LLVM2Lean.IR.fnegVal; quiet

omit [Who] in
theorem Quiet.fcmpVal (p : LLVM2Lean.IR.FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Quiet (H := H) (LLVM2Lean.IR.fcmpVal p fl f a b) := by
  unfold LLVM2Lean.IR.fcmpVal; quiet

omit [Who] in
theorem Quiet.fcastVal (fp : FpCfg) (op : LLVM2Lean.IR.FCastOp) (fl : FFlags) (nn : Bool)
    (src dst : LLVM2Lean.IR.Ty) (a : Val) :
    Quiet (H := H) (LLVM2Lean.IR.fcastVal fp op fl nn src dst a) := by
  unfold LLVM2Lean.IR.fcastVal; quiet


omit [Who] in
theorem Quiet.of_run {α : Type} {m : MG H α} (a : α) (h : ∀ o s, m.run o s = .ret [] (.ok a, s)) :
    Quiet m := ⟨fun o s => ⟨_, s, h o s, .refl s, by rintro e ⟨⟩⟩⟩

omit [LHeap H] [Who] in
theorem valRel_unique_scalar {ι : Equiv.Bridge.PtrMap} {dt : Vellvm.Syntax.DynamicTypes.dtyp}
    {v : Vellvm.Semantics.DynamicValues.dvalue} {w w' : Val}
    (hs : (∃ sz, dt = .DTYPE_Base (.DTYPE_I sz)) ∨ ∃ fv, dt = .DTYPE_Base (.DTYPE_FP fv))
    (h : ValRel ι dt v w) (h' : ValRel ι dt v w') : w = w' := by
  rcases hs with ⟨sz, rfl⟩ | ⟨fv, rfl⟩ <;> cases h <;> cases h' <;> simp_all

omit [LHeap H] [Who] in
theorem scalar_of_tyRel {dt : Vellvm.Syntax.DynamicTypes.dtyp} {t : LLVM2Lean.IR.Ty} (h : TyRel dt t)
    (ht : (∃ n, t = .int n) ∨ ∃ f, t = .fp f) :
    (∃ sz, dt = .DTYPE_Base (.DTYPE_I sz)) ∨ ∃ fv, dt = .DTYPE_Base (.DTYPE_FP fv) := by
  rcases ht with ⟨n, rfl⟩ | ⟨f, rfl⟩ <;> cases h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

omit [Who] in
theorem Quiet.bind_of_run {α β : Type} {x : MG H α} {f : α → MG H β} (a : α)
    (hx : ∀ o s, x.run o s = .ret [] (.ok a, s)) (hf : Quiet (f a)) : Quiet (x >>= f) := by
  constructor; intro o s
  rw [FVM.SemM.run_bind, hx]
  obtain ⟨r, s', h, ht, hn⟩ := hf.run o s
  exact ⟨r, s', by simp [h], ht, hn⟩

omit [Who] in
/-- A quiet computation whose result is strictly related to a scalar Vellvm result at every oracle
and state returns one value `w`, fixed before the oracle: Vellvm's result is a value (`Quiet`
excludes UB and out-of-memory), and a scalar `ValRel` is a function (`valRel_unique_scalar`). -/
theorem Quiet.strict_val [Inhabited H] {ι : PtrMap} {dt : dtyp} {r : EOU dvalue} {m : MG H Val}
    (hq : Quiet m) (hs : ∀ o s, ResultRel.Strict ι dt r (runMG o m s))
    (hsc : (∃ sz, dt = .DTYPE_Base (.DTYPE_I sz)) ∨ ∃ fv, dt = .DTYPE_Base (.DTYPE_FP fv)) :
    ∃ v w, r = raise_ret v ∧ ValRel ι dt v w ∧
      ∀ (o : Orc) (s : StG H), ∃ s', m.run o s = .ret [] (.ok w, s') ∧ TicksOnly s s' := by
  have key : ∀ o s, ∃ v w s', r = raise_ret v ∧ ValRel ι dt v w ∧ m.run o s = .ret [] (.ok w, s') ∧
      TicksOnly s s' := by
    intro o s
    obtain ⟨x, s', h, ht, hn⟩ := hq.run o s
    have hS := hs o s
    simp only [runMG, h] at hS
    cases hS with
    | ub _ why => exact absurd (hn _ rfl) (by simp [Equiv.Ops.Outcome.NoClaim])
    | oom _ => exact absurd (hn _ rfl) (by simp [Equiv.Ops.Outcome.NoClaim])
    | val v w hv => exact ⟨v, w, s', rfl, hv, h, ht⟩
  obtain ⟨v, w, -, hr, hv, -⟩ := key FVM.Orc.zero ({ mem := default } : StG H)
  refine ⟨v, w, hr, hv, fun o s => ?_⟩
  obtain ⟨v', w', s', hr', hv', h, ht⟩ := key o s
  rw [hr] at hr'; cases hr'
  exact ⟨s', by rw [h, valRel_unique_scalar hsc hv' hv], ht⟩

/-- **An E1 float instruction** has a value `w`, chosen before the oracle: at every oracle `o` and
state `s` it returns `w`, with no event, and only the counters change. Vellvm's result is that
value (`raise_ret v`, related): F5's float operations raise neither UB nor out-of-memory. -/
theorem instrF_step [Inhabited H] {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {e : exp dtyp} {i : Inst}
    (fp : LLVM2Lean.IR.FpCfg) (sl : LLVM2Lean.IR.I2PSlice)
    (hE : EnvRel ι sc Γ l ρ) (hI : FExpInstRel m sc e i) (hA : atomsF e = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ()) (h1 : E1Ok l e i) :
    ∃ (v : dvalue) (w : Val) (dt : dtyp), opValF l e = some (raise_ret v) ∧
      TyRel dt i.resultTy ∧ ValRel ι dt v w ∧
      ∀ (o : Orc) (s : StG H), ∃ s', (Inst.exec ρ i [] fp sl : MG H Val).run o s = .ret [] (.ok w, s') ∧
        TicksOnly s s' := by
  obtain ⟨r, dt, hr, hty, hE1, -⟩ := Equiv.Sim.InstrFloat.instrF_sim (H := H) fp sl hE hI hA hw
  have hsc : (∃ sz, dt = .DTYPE_Base (.DTYPE_I sz)) ∨ ∃ fv, dt = .DTYPE_Base (.DTYPE_FP fv) := by
    refine scalar_of_tyRel hty ?_
    cases hI <;> simp [LLVM2Lean.IR.Inst.resultTy]
    rename_i p _ _ _; cases p <;> simp [Equiv.Sim.InstrFloat.BcPair.lto]
  have hq : Quiet (Inst.exec ρ i [] fp sl : MG H Val) := by
    obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
    cases hI with
    | @fbin op fm dbl e1 e2 a b cs _ _ h1' h2' =>
      simp only [atomsF, Bool.and_eq_true] at hA
      obtain ⟨v1, x1, -, he1, -⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1' hA.1 (Equiv.Sim.InstrFloat.tyFP dbl)
        (hops (a, .fp (Equiv.Ops.FConv.fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
      obtain ⟨v2, x2, -, he2, -⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h2' hA.2 (Equiv.Sim.InstrFloat.tyFP dbl)
        (hops (b, .fp (Equiv.Ops.FConv.fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
      obtain ⟨-, rfl, -⟩ := h1
      simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind, Equiv.Sim.InstrFloat.fbinCVal_nil]
      exact Quiet.fbinVal _ _ _ _ _ _
    | @fneg fm dbl e0 a _ h1' =>
      simp only [atomsF] at hA
      obtain ⟨v1, x1, -, he1, -⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1' hA (Equiv.Sim.InstrFloat.tyFP dbl)
        (hops (a, .fp (Equiv.Ops.FConv.fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
      exact Quiet.fnegVal _ _ _ _
    | @fcmp c fm dbl e1 e2 a b _ h1' h2' =>
      simp only [atomsF, Bool.and_eq_true] at hA
      obtain ⟨v1, x1, -, he1, -⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1' hA.1 (Equiv.Sim.InstrFloat.tyFP dbl)
        (hops (a, .fp (Equiv.Ops.FConv.fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
      obtain ⟨v2, x2, -, he2, -⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h2' hA.2 (Equiv.Sim.InstrFloat.tyFP dbl)
        (hops (b, .fp (Equiv.Ops.FConv.fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
      simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind]
      exact Quiet.fcmpVal _ _ _ _ _
    | @fpext fs e0 a _ h1' =>
      simp only [atomsF] at hA
      obtain ⟨v1, x1, -, he1, -⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1' hA (Equiv.Sim.InstrFloat.tyFP false)
        (hops (a, .fp .float) (by simp [LLVM2Lean.IR.Inst.opdTys]))
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
      exact Quiet.fcastVal _ _ _ _ _ _ _
    | @fptrunc fs e0 a _ _ h1' =>
      simp only [atomsF] at hA
      obtain ⟨v1, x1, -, he1, -⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1' hA (Equiv.Sim.InstrFloat.tyFP true)
        (hops (a, .fp .double) (by simp [LLVM2Lean.IR.Inst.opdTys]))
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
      exact Quiet.fcastVal _ _ _ _ _ _ _
    | @fptoi signed dbl sz e0 a h1' =>
      simp only [atomsF] at hA
      obtain ⟨v1, x1, -, he1, -⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1' hA (Equiv.Sim.InstrFloat.tyFP dbl)
        (hops (a, .fp (Equiv.Ops.FConv.fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
      exact Quiet.fcastVal _ _ _ _ _ _ _
    | @itofp signed nneg dbl sz e0 a _ h1' =>
      simp only [atomsF] at hA
      obtain ⟨v1, x1, -, he1, -⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1' hA (TyRel.int sz)
        (hops (a, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys]))
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
      exact Quiet.fcastVal _ _ _ _ _ _ _
    | @bitcast p e0 a h1' =>
      simp only [atomsF] at hA
      obtain ⟨v1, x1, -, he1, hr1⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1' hA
        (Equiv.Sim.InstrFloat.BcPair.tyFrom p) (hops (a, p.lfrom) (by simp [LLVM2Lean.IR.Inst.opdTys]))
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
      have hb : ∃ n b, x1 = .int n b ∧ ((p.lfrom = .int 64 ∧ p.lto = .fp .double ∧ n = 64) ∨
          (p.lfrom = .fp .double ∧ p.lto = .int 64 ∧ n = 64) ∨
          (p.lfrom = .int 32 ∧ p.lto = .fp .float ∧ n = 32) ∨
          (p.lfrom = .fp .float ∧ p.lto = .int 32 ∧ n = 32)) := by
        cases p <;> simp only [Equiv.Sim.InstrFloat.BcPair.dfrom, Equiv.Sim.InstrFloat.BcPair.lfrom,
          Equiv.Sim.InstrFloat.BcPair.lto] at hr1 ⊢
        · obtain ⟨b, rfl⟩ := Equiv.Sim.Instr.ValRel.int_shape (sz := 32) hr1; exact ⟨_, b, rfl, by simp⟩
        · obtain ⟨b, rfl⟩ := Equiv.Ops.FOps.valRel_float_int hr1; exact ⟨_, b, rfl, by simp⟩
        · obtain ⟨b, rfl⟩ := Equiv.Sim.Instr.ValRel.int_shape (sz := 64) hr1; exact ⟨_, b, rfl, by simp⟩
        · obtain ⟨b, rfl⟩ := Equiv.Ops.FOps.valRel_double_int hr1; exact ⟨_, b, rfl, by simp⟩
      obtain ⟨n, b, rfl, hc⟩ := hb
      refine Quiet.bind_of_run _ (fun o s => Equiv.Sim.InstrFloat.castVal_bitcast_run n _ _ {} b o s hc) ?_
      rw [Equiv.Ops.FCast.provRes_int]; exact Quiet.pure _
  obtain ⟨v, w, rfl, hv, hrun⟩ := hq.strict_val (hE1 h1) hsc
  exact ⟨v, w, dt, hr, hty, hv, hrun⟩

end Inst

/-! ## Code -/

/-- **Straight-line F5 code**: `CodeRel` with a float constructor. Each constructor carries its
fragment condition: an integer instruction is F0 (`instrOkD false none`: no call, no `freeze`), a
float one's operands are atoms (`atomsF`). -/
inductive CodeRelF (m : Module) : Equiv.Corr.Scope → code dtyp → List Inst → Prop where
  | nil {sc : Equiv.Corr.Scope} : CodeRelF m sc [] []
  | int {sc : Equiv.Corr.Scope} {id : instr_id} {ins : instr dtyp} {md : List (metadata dtyp)}
      {rest : code dtyp} {i : Inst} {is : List Inst} :
      InstRel m sc id ins md i → instrOkD false none (id, ins) = true →
      CodeRelF m (sc ++ [slotOf id]) rest is →
      CodeRelF m sc (((id, ins), md) :: rest) (i :: is)
  | float {sc : Equiv.Corr.Scope} {x : raw_id} {e : exp dtyp} {md : List (metadata dtyp)}
      {rest : code dtyp} {i : Inst} {is : List Inst} :
      FExpInstRel m sc e i → atomsF e = true →
      CodeRelF m (sc ++ [some x]) rest is →
      CodeRelF m sc (((IId x, INSTR_Op e), md) :: rest) (i :: is)

/-- **E1 along the code**: at every instruction outside F0 (`opOkD false e = false`, so a float
one), `E1Ok` in the locals that reach it (`instrLocalsF`). Nothing at F0 instructions. -/
def CodeE1 : local_env → code dtyp → List Inst → Prop
  | l, ((IId x, INSTR_Op e), md) :: rest, i :: is =>
      (opOkD false e = false → E1Ok l e i) ∧
      ∀ l', instrLocalsF l ((IId x, INSTR_Op e), md) = some l' → CodeE1 l' rest is
  | _, _, _ => True

section Block
variable [Who] {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

omit [Who] in
/-- A float operation is not F0. -/
theorem opOkD_float {m : Module} {sc : Equiv.Corr.Scope} {e : exp dtyp} {i : Inst}
    (hI : FExpInstRel m sc e i) : opOkD false e = false := by
  cases hI with
  | fptoi => rename_i signed _ _ _ _ _; cases signed <;> rfl
  | itofp => rename_i signed _ _ _ _ _ _ _; cases signed <;> rfl
  | _ => rfl

omit [Who] in
/-- A float operation's run does not read the target (`Inst.exec`'s `tgt`, LLVM2Lean
`IR/Sem/Inst.lean`, is read only by `volatile` loads and stores; `Instr.exec_tgt_op`). -/
theorem exec_tgt_opF {H : Type} [LHeap H] [Who] {sc : Equiv.Corr.Scope} {e : exp dtyp} {i : Inst}
    (hI : FExpInstRel m sc e i) (ρ : Env) (ur : List Nat) (fp : LLVM2Lean.IR.FpCfg)
    (sl : LLVM2Lean.IR.I2PSlice) (tgt : LLVM2Lean.IR.Target) :
    (Inst.exec ρ i ur fp sl tgt : MG H Val) = Inst.exec ρ i ur fp sl := by
  cases hI <;> rfl

/-- A float instruction's step is `execK`. -/
theorem stepI_opF {sc : Equiv.Corr.Scope} {e : exp dtyp} {i : Inst} (hI : FExpInstRel m sc e i)
    (lb : Label) (ρ : Env) (k : Val → LLVM2Lean.IR.BMl Ret) :
    ∃ sl, LLVM2Lean.IR.stepI cfg m call f fn lb ρ k i = LLVM2Lean.IR.execK cfg.fp m.target ρ i k sl := by
  cases hI <;> exact ⟨_, rfl⟩

/-- **Straight-line F5 code** (F0 instructions and E1 float instructions), in scope `sc` and
context `Γ`, `Instr.code_sim` with the state exposed. Either every instruction has a value:
Vellvm's code writes them (`codeLocalsF l c = some l'`, `VRun_codeF`), the environments agree at
the extended scope, and at every oracle `o` and state `s` LLVM2Lean's `instsB` reaches the
terminator `t` in `ρ'` with no event at a state `s'` that differs from `s` in the counters only;
or some instruction is undefined behaviour on both sides, again with no event and a tick change
only. `hN` (SSA) and `hw` are `code_sim`'s. -/
theorem codeF_sim {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {c : code dtyp} {is : List Inst} (lb : Label) (t : Term) (k : Nat)
    (hE : EnvRel ι sc Γ l ρ) (hC : CodeRelF m sc c is)
    (hN : ((sc ++ codeSlots c).filterMap id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k is = .ok ()) (h1 : CodeE1 l c is) :
    (∃ (l' : local_env) (ρ' : Env), codeLocalsF l c = some l' ∧
      EnvRel ι (sc ++ codeSlots c) (Γ ++ (is.map Inst.resultTy).toArray) l' ρ' ∧
      ∀ (o : Orc) (s : St), ∃ s', TicksOnly s s' ∧
        (blockStep (instsB cfg m call f fn lb t ρ is)).run o s =
          (blockStep (termB cfg m call f fn ρ' t)).run o s') ∨
    (∃ (msg : string) (why : String),
      (∀ {T O : Type} (r : Runner T O) (va : Option _)
          (kv : Unit → CFGtop T) (st : FusedS), locals st = l →
        TauTo (r.run (ITree.bind (denote_code c va) kv) st) (raiseUB msg)) ∧
      ∀ (o : Orc) (s : St), ∃ s', TicksOnly s s' ∧
        (blockStep (instsB cfg m call f fn lb t ρ is)).run o s = .ret [] (.error (.ub why), s')) := by
  induction hC generalizing Γ l ρ k with
  | nil =>
    left
    exact ⟨l, ρ, rfl, by simpa [codeSlots] using hE, fun o s => ⟨s, .refl s, rfl⟩⟩
  | @int sc id ins md rest i is hI hF1 hR ih =>
    obtain ⟨hw1, hwr⟩ := Equiv.Sim.Instr.wfList_cons hw
    cases hI with
    | call _ => simp [instrOkD] at hF1
    | alloca => simp [instrOkD] at hF1
    | load => simp [instrOkD] at hF1
    | store => simp [instrOkD] at hF1
    | @op x e _ _ hER =>
    simp only [instrOkD] at hF1
    simp only [CodeE1] at h1
    have hN' : ((sc ++ [some x]) ++ codeSlots rest).filterMap id |>.Nodup := by
      simpa [codeSlots, Equiv.Corr.slotOf] using hN
    have hx : x ∉ sc.filterMap id := by
      have := hN'; simp only [List.filterMap_append, List.append_assoc] at this
      exact fun hm => (List.nodup_append.1 this).2.2 x hm x (by simp) rfl
    obtain ⟨sl, hst⟩ := Equiv.Sim.Instr.stepI_op (cfg := cfg) (call := call) (f := f) (fn := fn) hER lb ρ
      (fun v => instsB cfg m call f fn lb t (ρ.push v) is)
    obtain ⟨r, y, dt, hop, hex, hty, hrel, hoom⟩ :=
      Equiv.Sim.Instr.instr_sim (H := LLVM2Lean.IR.Mem) cfg.fp sl hE hER hF1 hw1
    have hstep : ∀ (v : Val), y = .ok v → ∀ (o : Orc) (s : St),
        (blockStep (instsB cfg m call f fn lb t ρ (i :: is))).run o s =
          (blockStep (instsB cfg m call f fn lb t (ρ.push v) is)).run o s := by
      intro v hy o s; subst hy
      simp only [instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
      rw [Equiv.Sim.Instr.exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
    cases hrel with
    | oom => exact absurd rfl hoom
    | ub msg why =>
      right
      refine ⟨msg, why, fun r va kv st hst' => ?_, fun o s => ⟨s, .refl s, ?_⟩⟩
      · rw [denote_code_cons, bind_bind]
        exact VRun_instr_op_ub r x e md va _ st msg (hst' ▸ hop)
      · simp only [instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
        rw [Equiv.Sim.Instr.exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
    | val v w hv =>
      have hE' := Equiv.Sim.Instr.EnvRel.push hE hx hty hv
      have hl1 : instrLocals l ((IId x, INSTR_Op e), md) = some (Maps.add x v l) := by
        simp [instrLocals, hop]
      have hl1F := instrLocals_F hl1
      rcases ih (Γ := Γ.push i.resultTy) (k := k + 1) hE' hN' hwr (h1.2 _ hl1F) with
        ⟨l', ρ', hc, hE'', hb⟩ | ⟨msg, why, hv', hb⟩
      · left
        refine ⟨l', ρ', by simp [codeLocalsF, hl1F, hc], ?_, fun o s => ?_⟩
        · simpa [codeSlots, Equiv.Corr.slotOf] using hE''
        · obtain ⟨s', hts, hb⟩ := hb o s
          exact ⟨s', hts, (hstep w rfl o s).trans hb⟩
      · right
        refine ⟨msg, why, fun r va kv st hst' => ?_, fun o s => ?_⟩
        · rw [denote_code_cons, bind_bind]
          refine (VRun_instrF r _ va _ st _ (hst' ▸ hl1F)).trans ?_
          subst hst'
          simpa using hv' r va kv (withLocals st (Maps.add x v (locals st))) (by simp)
        · obtain ⟨s', hts, hb⟩ := hb o s
          exact ⟨s', hts, (hstep w rfl o s).trans hb⟩
  | @float sc x e md rest i is hI hA hR ih =>
    obtain ⟨hw1, hwr⟩ := Equiv.Sim.Instr.wfList_cons hw
    simp only [CodeE1] at h1
    have hN' : ((sc ++ [some x]) ++ codeSlots rest).filterMap id |>.Nodup := by
      simpa [codeSlots, Equiv.Corr.slotOf] using hN
    have hx : x ∉ sc.filterMap id := by
      have := hN'; simp only [List.filterMap_append, List.append_assoc] at this
      exact fun hm => (List.nodup_append.1 this).2.2 x hm x (by simp) rfl
    obtain ⟨sl, hst⟩ := stepI_opF (cfg := cfg) (call := call) (f := f) (fn := fn) hI lb ρ
      (fun v => instsB cfg m call f fn lb t (ρ.push v) is)
    obtain ⟨v, w, dt, hop, hty, hv, hrun⟩ :=
      instrF_step (H := LLVM2Lean.IR.Mem) cfg.fp sl hE hI hA hw1 (h1.1 (opOkD_float hI))
    have hstep : ∀ (o : Orc) (s : St), ∃ s', TicksOnly s s' ∧
        (blockStep (instsB cfg m call f fn lb t ρ (i :: is))).run o s =
          (blockStep (instsB cfg m call f fn lb t (ρ.push w) is)).run o s' := by
      intro o s
      obtain ⟨s', hr, hts⟩ := hrun o s
      refine ⟨s', hts, ?_⟩
      simp only [instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
      rw [exec_tgt_opF hI ρ [] cfg.fp sl m.target, FVM.SemM.run_bind, hr]; simp
    have hE' := Equiv.Sim.Instr.EnvRel.push hE hx hty hv
    have hl1F := instrLocalsF_opF (x := x) (md := md) hop
    rcases ih (Γ := Γ.push i.resultTy) (k := k + 1) hE' hN' hwr (h1.2 _ hl1F) with
      ⟨l', ρ', hc, hE'', hb⟩ | ⟨msg, why, hv', hb⟩
    · left
      refine ⟨l', ρ', by simp [codeLocalsF, hl1F, hc], ?_, fun o s => ?_⟩
      · simpa [codeSlots, Equiv.Corr.slotOf] using hE''
      · obtain ⟨s₁, ht₁, h₁⟩ := hstep o s
        obtain ⟨s₂, ht₂, h₂⟩ := hb o s₁
        exact ⟨s₂, ht₁.trans ht₂, h₁.trans h₂⟩
    · right
      refine ⟨msg, why, fun r va kv st hst' => ?_, fun o s => ?_⟩
      · rw [denote_code_cons, bind_bind]
        refine (VRun_instrF r _ va _ st _ (hst' ▸ hl1F)).trans ?_
        subst hst'
        simpa using hv' r va kv (withLocals st (Maps.add x v (locals st))) (by simp)
      · obtain ⟨s₁, ht₁, h₁⟩ := hstep o s
        obtain ⟨s₂, ht₂, h₂⟩ := hb o s₁
        exact ⟨s₂, ht₁.trans ht₂, h₁.trans h₂⟩

end Block

/-! ## The integer instance -/

/-- F0 code under `CodeRel` (`Instr.code_sim`'s `hC` and `hF`) is under `CodeRelF`. -/
theorem codeRelF_of_codeRel {m : Module} {sc : Equiv.Corr.Scope} {c : code dtyp} {is : List Inst}
    (hC : CodeRel m sc c is) (hF : c.all (fun p => instrOkD false none p.1) = true) :
    CodeRelF m sc c is := by
  induction hC with
  | nil => exact .nil
  | cons hI _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hF
    exact .int hI hF.1 (ih hF.2)

/-- F0 code needs no E1 condition: `CodeE1` holds in every local environment. -/
theorem codeE1_int {l : local_env} {c : code dtyp} {is : List Inst}
    (hF : c.all (fun p => instrOkD false none p.1) = true) : CodeE1 l c is := by
  induction c generalizing l is with
  | nil => simp [CodeE1]
  | cons p c ih =>
    obtain ⟨⟨id, ins⟩, md⟩ := p
    simp only [List.all_cons, Bool.and_eq_true] at hF
    cases is with
    | nil => cases id <;> cases ins <;> simp [CodeE1]
    | cons i is =>
      cases id with
      | IVoid n => cases ins <;> simp [CodeE1]
      | IId x =>
        cases ins with
        | INSTR_Op e =>
          simp only [CodeE1]
          refine ⟨fun h => ?_, fun l' _ => ih hF.2⟩
          have : opOkD false e = true := by simpa [instrOkD] using hF.1
          simp [this] at h
        | _ => simp [CodeE1]

end Equiv.Sim.CodeSim
