import Equiv.Whole.ArgvStrChainPinDeclTie
import Equiv.Whole.ArgvStrAvoidAlloc
import Equiv.Whole.ArgvStrChainPinDeclFree
import LLVM2Lean.IR.Own.Builtin
import Equiv.Whole.ArgvStrChainPinDeclCompose

/-!
# `FreeRunPin`

* `freeRun_unit` (the run part): at `FreeRunPin`'s premises, the premise run of `Module.call {} m c`
  at a built-in `free` declaration is event-free and returns `.ret .unit`. `Own.call_builtin_steps`
  unfolds the call to its prelude, `withLimits (Libc.exec {} m .free …)` and `builtinK`; the `free` run
  returns `.ret .unit` (`ArgvStrEq.free_esc`); `builtinResult` returns it after `exitParams`, which is
  `pure ()` (the attributes of a `free` declaration are empty, `paramAttrs_nil_of_inF6`); and
  every piece is `Silent` (no event).

`Silent x` (every ended run of `x` has no event) is proof-internal: its rules (`pure`, `throw`,
`bind`, the state, the oracle, `liftExcept`, loops) are registered locally for `semwalk`, and the
leaves the `free` call passes through (`Libc.prelude`, `withLimits`, `Libc.execAlloc`'s `free`
arm, `freeChecked`, `builtinResult` at empty attributes, `raisePending`) are walked one by one.
`freeCall_unit` is the call-level fact at any module; `freeRun_unit` applies it at the pin's
premises.

* `freeRunPin : FreeRunPin`: `freeRun_unit`, then the block-step tie `declCallTie_heap`
  (`ArgvStrChainPinDeclTie`) at `w := .unit` (`plainVAt_of plainV_unit`).
* `declResumeArm_free := declResumeArm_free_of freeRunPin` (`ArgvStrChainPinDeclFree` §2).
* With it, the compose (`ArgvStrChainPinDeclCompose`) loses its last premise: `retF6OfCallDecl :
  RetF6OfCallDecl` (case 6's named premise) and `chainStep6 : ChainStep6`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos LogExt)
open Equiv.Whole.RelF6 (AddrAgreeNoArgv)
open Equiv.Whole.F6 (VSteps6 Rq6 oracleOf6)

/-! ## 1. Event-free runs, and a `free` call's run -/

namespace FreeRun

/-- Every ended run of `x` has no event. -/
@[irreducible] def Silent {α : Type} (x : M α) : Prop :=
  ∀ o s l r s', x.run o s = .ret l (r, s') → l = []

theorem Silent.run {α : Type} {x : M α} (h : Silent x) {o : Orc} {s s' : St} {l : List Event}
    {r : Except Outcome α} (hr : x.run o s = .ret l (r, s')) : l = [] := by
  unfold Silent at h; exact h o s l r s' hr

theorem Silent.of_run {α : Type} {x : M α}
    (h : ∀ o s l r s', x.run o s = .ret l (r, s') → l = []) : Silent x := by
  unfold Silent; exact h

theorem Silent.of_nil {α : Type} {x : M α} (h : ∀ o s, ∃ p, x.run o s = .ret [] p) : Silent x :=
  .of_run fun o s l r s' hr => by
    obtain ⟨p, hp⟩ := h o s; rw [hp] at hr; cases hr; rfl

theorem Silent.pure' {α : Type} (a : α) : Silent (pure a : M α) := .of_nil fun _ _ => ⟨_, rfl⟩
theorem Silent.throw' {α : Type} (e : Outcome) : Silent (throw e : M α) := .of_nil fun _ _ => ⟨_, rfl⟩
theorem Silent.throwThe' {α : Type} (e : Outcome) : Silent (throwThe Outcome e : M α) :=
  .of_nil fun _ _ => ⟨_, rfl⟩
theorem Silent.get' : Silent (get : M St) := .of_nil fun _ _ => ⟨_, rfl⟩
theorem Silent.set' (t : St) : Silent (set t : M PUnit) := .of_nil fun _ _ => ⟨_, rfl⟩
theorem Silent.modify' (g : St → St) : Silent (modify g : M PUnit) := .of_nil fun _ _ => ⟨_, rfl⟩
theorem Silent.choose' (k : ChoiceKind) : Silent (choose k : M Nat) := .of_nil fun _ _ => ⟨_, rfl⟩
theorem Silent.liftExcept' {α : Type} (x : Except Outcome α) : Silent (_root_.liftExcept x : M α) :=
  .of_nil fun o s => ⟨_, SemM.run_liftExcept x o s⟩
theorem Silent.irLiftExcept {α : Type} (x : Except Outcome α) : Silent (IR.liftExcept x : M α) := by
  cases x <;> simp only [liftExcept_ok, liftExcept_error] <;> first | exact Silent.pure' _ | exact Silent.throw' _

theorem Silent.bind {α β : Type} {x : M α} {g : α → M β} (hx : Silent x) (hg : ∀ a, Silent (g a)) :
    Silent (x >>= g) :=
  .of_run fun o s l r s' h => by
    rw [SemM.run_bind] at h
    cases hr : x.run o s with
    | div d => rw [hr] at h; cases h
    | ret l₁ p =>
      obtain ⟨r₁, s₁⟩ := p
      rw [hr] at h
      have e1 := hx.run hr; subst e1
      cases r₁ with
      | error e =>
        simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at h
        exact h.1.symm
      | ok a =>
        simp only [T.ret_bind] at h
        obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
        simpa using (hg a).run h₂

instance closed : SemM.Closed (ε := Outcome) (σ := St) (E := Event) (fun _ x => Silent x) where
  pure a := Silent.pure' a
  bind hx hf := hx.bind hf

theorem Silent.map {α β : Type} {x : M α} {g : α → β} (hx : Silent x) : Silent (g <$> x) :=
  SemM.Closed.map (Φ := fun _ x => Silent x) g hx
theorem Silent.seq_right {α β : Type} {x : M α} {y : M β} (hx : Silent x) (hy : Silent y) :
    Silent (x *> y) := by
  rw [seqRight_eq_bind]; exact hx.bind fun _ => hy
theorem Silent.discard {α : Type} {x : M α} (hx : Silent x) : Silent (Functor.discard x) :=
  SemM.Closed.discard (Φ := fun _ x => Silent x) hx
theorem Silent.mapM_list {α β : Type} {g : α → M β} (hg : ∀ x, Silent (g x)) :
    ∀ {xs : List α}, Silent (xs.mapM g) :=
  @fun xs => SemM.Closed.mapM (Φ := fun _ x => Silent x) hg xs
theorem Silent.forIn_list {α β : Type} {xs : List α} {b : β} {g : α → β → M (ForInStep β)}
    (hg : ∀ x b, Silent (g x b)) : Silent (forIn xs b g) :=
  SemM.Closed.forIn (Φ := fun _ x => Silent x) hg xs b
theorem Silent.forIn_array {α β : Type} {g : α → β → M (ForInStep β)}
    (hg : ∀ x b, Silent (g x b)) (xs : Array α) (b : β) : Silent (forIn xs b g) :=
  SemM.Closed.forIn_array (Φ := fun _ x => Silent x) hg xs b
theorem Silent.foldlM_list {α β : Type} {g : β → α → M β} (hg : ∀ b x, Silent (g b x)) :
    ∀ {xs : List α} {b : β}, Silent (xs.foldlM g b) :=
  @fun xs b => SemM.Closed.foldlM (Φ := fun _ x => Silent x) hg xs b

attribute [local semwalk] Silent.pure' Silent.throw' Silent.throwThe' Silent.bind Silent.map
  Silent.seq_right Silent.discard Silent.get' Silent.set' Silent.modify' Silent.choose'
  Silent.liftExcept' Silent.irLiftExcept Silent.forIn_list Silent.forIn_array Silent.mapM_list Silent.foldlM_list

section Walk
variable {w : Who}

theorem sl_ub {α : Type} (why : String) : Silent (ub why : M α) := Silent.throw' _
theorem sl_unsupported {α : Type} (why : String) : Silent (unsupported why : M α) := Silent.throw' _
theorem sl_ill {α : Type} (why : String) : Silent (throwIllFormed why : M α) := Silent.throw' _
attribute [local semwalk] sl_ub sl_unsupported sl_ill
theorem sl_getMem : Silent (getMem : M Mem) := by unfold getMem; semwalk
theorem sl_setMem (mm : Mem) : Silent (setMem mm : M Unit) := by unfold setMem; semwalk
attribute [local semwalk] sl_getMem sl_setMem
theorem sl_memRead {α : Type} (f : Mem → Except Outcome α) : Silent (memRead f : M α) := by
  unfold memRead; semwalk
theorem sl_memWrite (f : Mem → Except Outcome Mem) : Silent (memWrite f : M Unit) := by
  unfold memWrite; semwalk
theorem sl_liftMem {α : Type} (f : Mem → Except Outcome (α × Mem)) : Silent (liftMem f : M α) := by
  unfold liftMem; semwalk
attribute [local semwalk] sl_memRead sl_memWrite sl_liftMem
theorem sl_access {β : Type} (r : CReq β) : Silent (LHeap.access (H := Mem) w r) := by
  simp only [access_mem]; cases r <;> simp only [memAccess] <;> semwalk
attribute [local semwalk] sl_access

theorem sl_fixedR (p : PPtr) : Silent (p.fixedR : M _) := by unfold PPtr.fixedR; semwalk
attribute [local semwalk] sl_fixedR
theorem sl_resolveR (p : PPtr) (n al : Nat) (c : Bool) : Silent (p.resolveR n al c : M _) := by
  unfold PPtr.resolveR; semwalk
attribute [local semwalk] sl_resolveR
theorem sl_resolveP (p : PPtr) (n : Nat) (c : Bool) : Silent (p.resolveP n c : M _) := by
  unfold PPtr.resolveP; semwalk
attribute [local semwalk] sl_resolveP
theorem sl_applyLeaf (md : ValMd) (v : Val) : Silent (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf; semwalk
attribute [local semwalk] sl_applyLeaf
theorem sl_applyPoison (md : ValMd) (v : Val) : Silent (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison; semwalk
attribute [local semwalk] sl_applyPoison
theorem sl_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Silent (checkDerefBytes what attr p n : M Unit) := by
  unfold checkDerefBytes; semwalk
attribute [local semwalk] sl_checkDerefBytes
theorem sl_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Silent (checkAttrs what a v : M Val) := by
  unfold checkAttrs; semwalk
attribute [local semwalk] sl_checkAttrs
theorem sl_checkArgs (what : String) (c : _) (pa : List ParamAttrs) (args : List Val) :
    Silent (checkArgs what c pa args : M _) := by
  unfold checkArgs; semwalk
attribute [local semwalk] sl_checkArgs
theorem sl_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    Silent (Libc.prelude f e dc : M _) := by
  unfold Libc.prelude; semwalk
theorem sl_exitLimits (b : Bool) : Silent (exitLimits b : M Unit) := by
  unfold exitLimits; semwalk
theorem sl_raisePending (x : Option String) : Silent (Own.raisePending x : M Unit) := by
  unfold Own.raisePending; semwalk
theorem sl_br (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) : Silent (builtinResult e dc args v : M _) := by
  unfold builtinResult; rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hp]; semwalk
theorem sl_asPtr (v : Val) : Silent (v.asPtr : M PPtr) := by unfold Val.asPtr; semwalk
theorem sl_asInt (n : Nat) (v : Val) : Silent (v.asInt n : M (PVal n)) := by
  unfold Val.asInt; semwalk
attribute [local semwalk] sl_asPtr sl_asInt
theorem sl_checkEffect (p : PPtr) (n : Nat) (wr d : Bool) :
    Silent (checkEffect p n wr d : M _) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; semwalk
theorem sl_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Silent (checkFree b via fam : M Unit) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; semwalk
attribute [local semwalk] sl_checkEffect sl_checkFree
theorem sl_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (sz : Option Nat) (fr nr : Bool) :
    Silent (Libc.freeGuard dc pa p fam sz fr nr : M _) := by
  unfold Libc.freeGuard; semwalk
attribute [local semwalk] sl_freeGuard
theorem sl_freeChecked [Who] (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    Silent (Libc.freeChecked dc fam p nr : M Unit) := by
  unfold Libc.freeChecked; semwalk

attribute [local semwalk] sl_freeChecked
theorem sl_execFree [Who] {m : Module} (e : EnvFrame) (dc : Decl) (as : List Val) :
    Silent (Libc.exec {} m .free e dc as : M Libc.Res) := by
  show Silent (Libc.execAlloc {} .free e dc as : M Libc.Res)
  unfold Libc.execAlloc
  split <;> first | (exfalso; simp_all; done) | (exact sl_ill _) | semwalk

end Walk

theorem Silent.bind_of {α β : Type} {x : M α} {g : α → M β} (hx : Silent x)
    (hg : ∀ a, (∃ o s l s₁, x.run o s = .ret l (.ok a, s₁)) → Silent (g a)) :
    Silent (x >>= g) :=
  .of_run fun o s l r s' h => by
    rw [SemM.run_bind] at h
    cases hr : x.run o s with
    | div d => rw [hr] at h; cases h
    | ret l₁ p =>
      obtain ⟨r₁, s₁⟩ := p
      rw [hr] at h
      have e1 := hx.run hr; subst e1
      cases r₁ with
      | error e =>
        simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at h
        exact h.1.symm
      | ok a =>
        simp only [T.ret_bind] at h
        obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
        simpa using (hg a ⟨o, s, [], s₁, hr⟩).run h₂

section Run
variable [Who]

/-- `free`'s run under its limits returns `void`. -/
theorem withLimits_free_ret {m : Module} (e : EnvFrame) (dc : Decl) (as : List Val) (st : Libc.Res → Bool)
    {o : Orc} {s s' : St} {l : List Event} {r : Libc.Res}
    (h : (withLimits e (Libc.exec {} m .free e dc as) st : M Libc.Res).run o s = .ret l (.ok r, s')) :
    r = .ret .unit := by
  unfold withLimits at h
  obtain ⟨_, _, _, _, -, h⟩ := run_bind_ok_inv h
  obtain ⟨_, _, _, _, -, h⟩ := run_bind_ok_inv h
  obtain ⟨_, r1, _, _, h1, h⟩ := run_bind_ok_inv h
  obtain ⟨_, _, _, _, -, h⟩ := run_bind_ok_inv h
  rw [SemM.run_pure] at h; cases h
  exact (free_esc e dc as (show (Libc.execAlloc {} .free e dc as : M Libc.Res).run _ _ = _ from h1)).2

theorem sl_withLimits_free {m : Module} (e : EnvFrame) (dc : Decl) (as : List Val) (st : Libc.Res → Bool) :
    Silent (withLimits e (Libc.exec {} m .free e dc as) st : M Libc.Res) := by
  unfold withLimits
  refine Silent.bind (sl_access _) fun _ => Silent.bind (Silent.modify' _) fun _ =>
    Silent.bind (sl_execFree e dc as) fun _ => Silent.bind (sl_exitLimits _) fun _ => Silent.pure' _

theorem builtinK_unit_run (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (as : List Val)
    (pend : Option String) (hp : ∀ a ∈ dc.paramAttrs, a = {})
    {o : Orc} {s s' : St} {l : List Event} {r : Ret}
    (h : (Own.builtinK cfg m e dc as pend (.ret .unit) : M Ret).run o s = .ret l (.ok r, s')) :
    l = [] ∧ r = .ret .unit := by
  refine ⟨(Silent.bind (sl_br e dc as .unit hp) fun _ => Silent.bind (sl_raisePending _) fun _ =>
    Silent.pure' _).run h, ?_⟩
  simp only [Own.builtinK, builtinResult, UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hp] at h
  obtain ⟨_, v, _, _, h1, h⟩ := run_bind_ok_inv h
  obtain ⟨_, _, _, _, -, h⟩ := run_bind_ok_inv h
  rw [SemM.run_pure] at h; cases h
  split at h1
  · simp only [ub] at h1; cases h1
  · obtain ⟨_, _, _, _, -, h1⟩ := run_bind_ok_inv h1
    rw [SemM.run_pure] at h1; cases h1; rfl

/-- **A built-in `free`'s call, run to its end with a value**: no event, result `void`. -/
theorem freeCall_unit (m : Module) {d : DeclId} {dc : Decl} (hd : m.decls[d]? = some dc)
    (hb : dc.builtin? = some .free) (hp : ∀ a ∈ dc.paramAttrs, a = {})
    (args : List Val) (tys : List Ty) (site : FnAttrs)
    {o : Orc} {s s' : St} {l : List Event} {r : Ret}
    (h : (Module.call {} m ⟨.decl d, args, tys, site⟩ : M Ret).run o s = .ret l (.ok r, s')) :
    l = [] ∧ r = .ret .unit := by
  rw [Own.call_builtin_steps {} m hd hb (Equiv.Sim.HeapEnvF4.replaces_free m) args tys site] at h
  have hS : Silent (Libc.prelude .free (Own.envOf d dc args tys site) dc >>= fun as =>
      get >>= fun s =>
      withLimits (Own.envOf d dc args tys site)
        (Libc.exec {} m .free (Own.envOf d dc args tys site) dc as) Libc.Res.endsRun >>=
      Own.builtinK {} m (Own.envOf d dc args tys site) dc as
        (Libc.pending .free (Own.envOf d dc args tys site) dc s.acts m) : M Ret) := by
    refine Silent.bind (sl_prelude _ _ _) fun as => Silent.bind Silent.get' fun s0 =>
      Silent.bind_of (sl_withLimits_free _ _ _ _) fun r0 ⟨_, _, _, _, hr0⟩ => ?_
    rw [withLimits_free_ret _ _ _ _ hr0]
    exact Silent.bind (sl_br _ dc as .unit hp) fun _ => Silent.bind (sl_raisePending _) fun _ =>
      Silent.pure' _
  refine ⟨hS.run h, ?_⟩
  obtain ⟨_, as, _, _, -, h⟩ := run_bind_ok_inv h
  obtain ⟨_, s0, _, _, -, h⟩ := run_bind_ok_inv h
  obtain ⟨_, r0, _, _, h1, h⟩ := run_bind_ok_inv h
  rw [withLimits_free_ret _ _ _ _ h1] at h
  exact (builtinK_unit_run _ _ _ _ _ _ hp h).2

end Run
end FreeRun

/-! ## 2. The run part at the pin's premises -/

/-- **The run part of `FreeRunPin`**: `FreeRunPin`'s binders and premises; the premise run is
event-free and returns `.ret .unit`. -/
theorem freeRun_unit :
    ∀ p ws m F genv f fn l1 s1, ChainSetting p ws m F genv f fn l1 s1 →
    ∀ (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St) (l : List Event) (r : Ret),
      ChainCtx p ws m μ s1.mem.blocks.size → c.code = .decl d → m.decls[d]? = some dc →
      dc.builtin? = some .free → cl.f = fc.fn → isp.length = fc.pc →
      headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run (oracleOf6 p m "todo") s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run (oracleOf6 p m "todo") s0 =
        .ret l (.ok r, s') →
      l = [] ∧ r = .ret .unit := by
  intro p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc hB _ _ _ _ _ _
    hrun
  obtain ⟨-, hp, -, -, -, -⟩ := hCtx
  have hcP : Equiv.Corr.CorrP p m := hSet.1.2.1
  obtain ⟨code, args, tys, site⟩ := c
  simp only at hc
  subst hc
  letI : Who := Who.main
  exact FreeRun.freeCall_unit m hdc hB (paramAttrs_nil_of_inF6 hp hcP hdc) args tys site hrun

/-! ## 3. The pin -/

/-- **`FreeRunPin`**: the run part (`freeRun_unit`) and the block-step tie (`declCallTie_heap` at
`.unit`, whose `PlainVAt` is `plainV_unit`'s). -/
theorem freeRunPin : FreeRunPin := by
  intro p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc hB hfn hlen
    hhead hcal hbc hMid hrun
  obtain ⟨rfl, rfl⟩ := freeRun_unit p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s'
    l r hCtx hc hdc hB hfn hlen hhead hcal hbc hMid hrun
  exact ⟨rfl, rfl, declCallTie_heap p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s'
    .unit hCtx hc hdc (.inr hB) hfn hlen hhead hcal hbc hMid hrun
    (letI : Who := Who.main; Equiv.Sim.HeapCallSim4.plainVAt_of Equiv.Sim.InstrF2.plainV_unit _ _)⟩

/-- **The `free` arm of `DeclResumeArm`, unconditional**: `declResumeArm_free_of` at `freeRunPin`. -/
theorem declResumeArm_free : DeclResumeArm fun b => b = .free :=
  declResumeArm_free_of freeRunPin

/-- **`RetF6OfCallDecl`, unconditional** (case 6's named premise): `retF6OfCallDecl_of_free` at
`freeRunPin`; the malloc and puts pins are already discharged there. -/
theorem retF6OfCallDecl : RetF6OfCallDecl := retF6OfCallDecl_of_free freeRunPin

/-- **Case 6 of chain invariant C, unconditional**: `chainStep6_of_free` at `freeRunPin`. -/
theorem chainStep6 : ChainStep6 := chainStep6_of_free freeRunPin

end Equiv.Whole.ArgvStrEq
