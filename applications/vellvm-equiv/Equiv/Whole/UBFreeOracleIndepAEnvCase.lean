import Equiv.Whole.UBFreeOracleIndepAReach
import Equiv.Whole.UBFreeOracleIndepAEnv
import Equiv.Whole.UBFreeVCNoHandlers
import Equiv.Whole.UBFreeOracleIndepBEnv
import Equiv.Whole.UBFreeOracleIndepBM4

/-!
# `EnvStepCase` and `EnvResumeCase`

`UBFreeOracleIndepAReach`'s two environment-frame cases of `invOwn4_of_reach` are proved from
`UBFreeOracleIndepAEnv`'s step lemmas, and no definition is changed.

`envResumeCase : EnvResumeCase` is proved outright. `envStepCase_of : EnvReachFacts →
BuiltinExecKeeps → EnvStepCase` is proved from two named hypotheses, stated below, which have
per-step forms in the repository but no `ReachL` form yet.
-/

namespace Equiv.Whole.UBFreeOracleIndepAEnvCase

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
  Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAEnv
  Equiv.Whole.UBFreeOracleIndepAReach

set_option autoImplicit false

/-! ## The resume -/

/-- **`EnvResumeCase`**: `EnvFrame.resume`'s three `.ret` arms (the start frame takes the entry
function's result, a frame in exit processing is unchanged, a callback's result escapes) and its
`.unwind` arm (an exception passes the start frame). -/
theorem envResumeCase : EnvResumeCase := by
  intro m f args o _ r e st s _ hI l y s' hrun x' hk
  cases r with
  | ret v =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [run_modify] at h1; cases h1
      rw [SemM.run_pure] at h2; cases h2
      simp only [FVM.retK_inl, Sum.inl.injEq] at hk; subst hk
      exact invOwn4_envResume hI (memKeeps_refl _) (fun u hu => hu)
        (fun w hw => by simp at hw; exact .inl hw.symm)
    · rw [SemM.run_pure] at hrun; cases hrun
      simp only [FVM.retK_inl, Sum.inl.injEq] at hk; subst hk
      exact invOwn4_envResume hI (memKeeps_refl _) (fun u hu => hu) (fun w hw => .inr hw)
    · simp only [wholeMem_mem] at hrun
      obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [run_get] at h1; cases h1
      obtain ⟨l1, a, s2, l3, h1, h3⟩ := run_bind_ok_inv h2
      have hs2 : s2 = s := by
        split at h1
        · simp only [unsupported, SemM.run_throw] at h1; cases h1
        · rw [SemM.run_pure] at h1; cases h1; rfl
      subst hs2
      obtain ⟨_, _, _, _, h1, h4⟩ := run_bind_ok_inv h3
      rw [run_modify] at h1; cases h1
      obtain ⟨_, _, _, _, h1, h5⟩ := run_bind_ok_inv h4
      rw [run_modify] at h1; cases h1
      obtain ⟨_, _, s3, _, h1, h6⟩ := run_bind_ok_inv h5
      rw [run_memWrite] at h1; cases h1
      rw [SemM.run_pure] at h6; cases h6
      simp only [FVM.retK_inl, Sum.inl.injEq] at hk; subst hk
      refine invOwn4_envResume hI ?_ (fun u hu => hu) (fun w hw => .inr hw)
      exact memKeeps_escapeVal _ v
  | unwind _ =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨_, _, _, _, _, h2⟩ := run_bind_ok_inv hrun
      rw [SemM.run_throw] at h2; cases h2
    · simp only [unsupported, SemM.run_throw] at hrun; cases hrun

/-! ## `envStep`'s memory outside the built-in's own run

The parts of `envStep`'s built-in arm around `Libc.exec` (`Libc.prelude`, `withLimits`'s mark and
exit, `builtinResult` at attribute-free parameters, `Libc.pending`, `beginExit`) keep the memory. -/

section Walk
variable {w : Who}
theorem mk_liftExcept {α} (e : Except Outcome α) : Fixes StG.mem (IR.liftExcept e : M α) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> keeps
theorem mk_ub {α} (why : String) : Fixes StG.mem (ub why : M α) := Fixes.throw' _
theorem mk_unsupported {α} (why : String) : Fixes StG.mem (unsupported why : M α) :=
  Fixes.throw' _
theorem mk_ill {α} (why : String) : Fixes StG.mem (throwIllFormed why : M α) := Fixes.throw' _
attribute [local semwalk] mk_liftExcept mk_ub mk_unsupported mk_ill
theorem mk_memRead {α} (f : Mem → Except Outcome α) : Fixes StG.mem (memRead f : M α) := by
  unfold memRead getMem; keeps
attribute [local semwalk] mk_memRead
theorem mk_acc_fixedOf (b : BlockId) : Fixes StG.mem (LHeap.access (H := Mem) w (.fixedOf b)) := by
  simp only [access_mem, memAccess]; exact mk_memRead _
theorem mk_acc_liveOf (b : BlockId) : Fixes StG.mem (LHeap.access (H := Mem) w (.liveOf b)) := by
  simp only [access_mem, memAccess]; exact mk_memRead _
theorem mk_acc_actMark (b : Bool) : Fixes StG.mem (LHeap.access (H := Mem) w (.actMark b)) := by
  simp only [access_mem, memAccess]; exact mk_memRead _
theorem mk_acc_actExit : Fixes StG.mem (LHeap.access (H := Mem) w .actExit) := by
  simp only [access_mem, memAccess]; keeps
attribute [local semwalk] mk_acc_fixedOf mk_acc_liveOf mk_acc_actMark mk_acc_actExit
theorem mk_fixedR (p : PPtr) : Fixes StG.mem (p.fixedR : M _) := by
  unfold PPtr.fixedR; keeps
attribute [local semwalk] mk_fixedR
theorem mk_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes StG.mem (p.resolveR n al c : M _) := by
  unfold PPtr.resolveR; keeps
attribute [local semwalk] mk_resolveR
theorem mk_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes StG.mem (p.resolveP n c : M _) := by
  unfold PPtr.resolveP; keeps
attribute [local semwalk] mk_resolveP
theorem mk_applyLeaf (md : ValMd) (v : Val) : Fixes StG.mem (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf; keeps
attribute [local semwalk] mk_applyLeaf
theorem mk_applyPoison (md : ValMd) (v : Val) : Fixes StG.mem (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison; keeps
attribute [local semwalk] mk_applyPoison
theorem mk_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes StG.mem (checkDerefBytes what attr p n : M Unit) := by
  unfold checkDerefBytes; keeps
attribute [local semwalk] mk_checkDerefBytes
theorem mk_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes StG.mem (checkAttrs what a v : M Val) := by
  unfold checkAttrs; keeps
attribute [local semwalk] mk_checkAttrs
theorem mk_checkArgs (what : String) (c : _) (pa : List ParamAttrs) (args : List Val) :
    Fixes StG.mem (checkArgs what c pa args : M _) := by
  unfold checkArgs; keeps
attribute [local semwalk] mk_checkArgs
theorem mk_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    Fixes StG.mem (Libc.prelude f e dc : M _) := by
  unfold Libc.prelude; keeps
theorem mk_beginExit (e : EnvFrame) (how : EnvExit) :
    Fixes StG.mem (beginExit e how : M StepRes) := by
  unfold beginExit; keeps

theorem mk_exitLimits (b : Bool) : Fixes StG.mem (exitLimits b : M Unit) := by
  unfold exitLimits; keeps
theorem mk_pending (x : Option String) :
    Fixes StG.mem ((match x with | some why => unsupported why | none => pure ()) : M Unit) := by
  split <;> keeps
theorem mk_br (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) : Fixes StG.mem (builtinResult e dc args v : M _) := by
  unfold builtinResult; rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hp]; keeps
theorem rets_beginExit (e : EnvFrame) (how : EnvExit) :
    Rets (fun r : StepRes => r = .inl (.env { e with exit := some how }))
      (beginExit e how : M StepRes) := by
  unfold beginExit
  repeat (first
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only)
    | exact Rets.throw _
    | exact Rets.pure rfl)
end Walk

/-! ## The byte relation of a write that stores no fragment -/

end Equiv.Whole.UBFreeOracleIndepAEnvCase

namespace Equiv.Whole.UBFreeOracleIndepANoFragFn

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.UBFreeOracleIndepB (NotFrag)

/-- Every byte of `mm'` is `mm`'s byte at the same place, or is no fragment. -/
def FragKeep (mm mm' : Mem) : Prop :=
  ∀ b o, mm'.byteAt b o = mm.byteAt b o ∨ NotFrag (mm'.byteAt b o)

theorem fragKeep_refl (mm : Mem) : FragKeep mm mm := fun _ _ => .inl rfl

theorem FragKeep.trans {m1 m2 m3 : Mem} (h1 : FragKeep m1 m2) (h2 : FragKeep m2 m3) :
    FragKeep m1 m3 := fun b o => by
  rcases h2 b o with e2 | n2
  · rcases h1 b o with e1 | n1
    · exact .inl (e2.trans e1)
    · exact .inr (e2 ▸ n1)
  · exact .inr n2

end Equiv.Whole.UBFreeOracleIndepANoFragFn

namespace Equiv.Whole.UBFreeOracleIndepAEnvCase

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
  Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAEnv
  Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepANoFragFn (FragKeep fragKeep_refl)

/-- **A memory change that touches no frame, kills no block, and writes no fragment** (`MemKeeps`
with `FragKeep` for the bytes): an F4 built-in's run. A failing call stores the error
number into the thread's `errno` object (`Libc.errnoSet` → `errnoStore`, llvm2lean
IR/Sem/Libc/Base.lean:366-402), an `i32` initialiser (`Mem.initGlobal`, IR/Memory/Mem.lean:1899-1905),
whose bytes are no fragment. -/
structure MemKeepsE (mm mm' : Mem) : Prop where
  frames : mm'.frames = mm.frames
  live : ∀ b, BlkLive mm b → BlkLive mm' b
  bytes : FragKeep mm mm'

/-- **A write that keeps the block table and the frames and stores no fragment**: the `errno`
store (`Libc.errnoStore`, llvm2lean IR/Sem/Libc/Base.lean:366-377; a `writeBytes` of an `i32`
initialiser, IR/Memory/Mem.lean:1899-1905), or none. -/
structure MemWriteNF (mm mm' : Mem) : Prop where
  blocks : mm'.blocks = mm.blocks
  frames : mm'.frames = mm.frames
  bytes : FragKeep mm mm'

theorem MemKeepsE.of_keeps {mm mm' : Mem} (h : MemKeeps mm mm') : MemKeepsE mm mm' :=
  ⟨h.frames, h.live, fun b o => .inl (h.bytes b o)⟩

theorem memKeepsE_refl (mm : Mem) : MemKeepsE mm mm := .of_keeps (memKeeps_refl mm)

theorem MemKeepsE.trans {m1 m2 m3 : Mem} (h1 : MemKeepsE m1 m2) (h2 : MemKeepsE m2 m3) :
    MemKeepsE m1 m3 :=
  ⟨h2.frames.trans h1.frames, fun b h => h2.live b (h1.live b h), h1.bytes.trans h2.bytes⟩

theorem memWriteNF_refl (mm : Mem) : MemWriteNF mm mm := ⟨rfl, rfl, fragKeep_refl mm⟩

theorem MemWriteNF.trans {m1 m2 m3 : Mem} (h1 : MemWriteNF m1 m2) (h2 : MemWriteNF m2 m3) :
    MemWriteNF m1 m3 :=
  ⟨h2.blocks.trans h1.blocks, h2.frames.trans h1.frames, h1.bytes.trans h2.bytes⟩

theorem MemWriteNF.meta? {mm mm' : Mem} (h : MemWriteNF mm mm') (b : BlockId) :
    mm'.meta? b = mm.meta? b := by
  simp only [Mem.meta?, h.blocks]

theorem MemWriteNF.keepsE {mm mm' : Mem} (h : MemWriteNF mm mm') : MemKeepsE mm mm' :=
  ⟨h.frames, fun b ⟨k, hk, hl⟩ => ⟨k, by rw [h.meta?]; exact hk, hl⟩, h.bytes⟩

theorem transfer_keepsE {mm mm' : Mem} (hk : MemKeepsE mm mm') (d : Nat) : Transfer mm mm' d :=
  fun b hb ho => ⟨hk.live b hb, fun i ⟨fr, h1, h2⟩ => ho i ⟨fr, by rw [← hk.frames]; exact h1, h2⟩⟩

theorem memFragOk_keepsE {mm mm' : Mem} (h : MemFragOk mm) (hk : MemKeepsE mm mm') :
    MemFragOk mm' := by
  intro b o q i as hb
  rcases hk.bytes b o with e | n
  · rw [e] at hb
    obtain ⟨h1, h2⟩ := h b o q i as hb
    exact ⟨hk.live _ h1, by rw [hk.frames]; exact h2⟩
  · rw [hb] at n; exact n.elim

/-- `UBFreeOracleIndepAEnv.invOwn4_envRet` along `MemKeepsE`. -/
theorem invOwn4_envRetE {e : EnvFrame} {st : List CallFrame} {s s' : St} {v : Val}
    (h : InvOwn4 (.exec (.env e) st, s)) (hk : MemKeepsE s.mem s'.mem)
    (hv : VOwned s'.mem (fnCount st) v) : InvOwn4 (.ret (.ret v) st, s') := by
  obtain ⟨hM, hl, -, hS⟩ := h
  have hT := transfer_keepsE hk
  refine ⟨memFragOk_keepsE hM hk, by rw [hk.frames]; exact hl, fun w hw => ?_,
    stOwned_transfer hS fun d _ => hT d⟩
  rcases hw with hw | hw
  · cases hw; exact hv
  · cases hw

/-- `UBFreeOracleIndepAEnv.invOwn4_envSelf` along `MemKeepsE`. -/
theorem invOwn4_envSelfE {e e' : EnvFrame} {st : List CallFrame} {s s' : St}
    (h : InvOwn4 (.exec (.env e) st, s)) (hk : MemKeepsE s.mem s'.mem)
    (hargs : ∀ v ∈ e'.args, v ∈ e.args)
    (hex : ∀ v, e'.exit = some (.ret v) → e.exit = some (.ret v)) :
    InvOwn4 (.exec (.env e') st, s') := by
  obtain ⟨hM, hl, ⟨ha, hx⟩, hS⟩ := h
  have hT := transfer_keepsE hk
  exact ⟨memFragOk_keepsE hM hk, by rw [hk.frames]; exact hl,
    ⟨fun v hv => vOwned_transfer (ha v (hargs v hv)) (hT _),
      fun v hv => vOwned_transfer (hx v (hex v hv)) (hT _)⟩,
    stOwned_transfer hS fun d _ => hT d⟩

/-! ## The step, from two named hypotheses

`EnvStepCase` needs two facts this file does not prove: that no exit handler is registered at a
reached environment frame (the exit arm), and what each F4 built-in's own run (`Libc.exec`:
`malloc`, `free`, `puts`, `putchar`) does to the memory and its result. Per-step forms exist
(`UBFreeVCNoHandlers.envStep_noHandlersLib`;
`UBFreeOracleIndepAEnv.memKeeps_malloc`/`memKeeps_free`/`vOwned_malloc`), but no `ReachL` form, and
`vOwned_malloc` needs `Mem.Wf` and a live non-stack null block at the reached state. -/

/-- **No exit handler at a reached environment frame** (F4 has no `__cxa_atexit`/`atexit`). -/
def EnvReachFacts : Prop :=
  ∀ m f args o, InSetting m f args o → ∀ e st s, ReachL m f args o (.exec (.env e) st, s) →
    s.atexit.handlers = []

/-- **An F4 built-in's own run keeps the memory's frames and live blocks, writes no pointer
fragment, and returns a value owned at the frame's depth** (`malloc`: a fresh heap block or null;
`free`: `.freed` is not dead; `puts`/`putchar`: reads only; a failing `malloc`/`puts`/`putchar`
stores the error number into the `errno` object, `Libc.errnoSet`, llvm2lean
IR/Sem/Libc/Base.lean:394-402, an `i32`, so no fragment: `MemKeepsE`). Stated from any state with
the reached state's memory. -/
def BuiltinExecKeeps : Prop :=
  ∀ m f args o, InSetting m f args o → ∀ e st s, ReachL m f args o (.exec (.env e) st, s) →
    InvOwn4 (.exec (.env e) st, s) →
    ∀ dc fn as s1 l r s2, m.decls[e.decl]? = some dc → dc.builtin? = some fn →
      s1.mem = s.mem →
      (haveI : Who := Who.main; (Libc.exec {} m fn e dc as : M Libc.Res)).run o s1 =
        .ret l (.ok r, s2) →
      MemKeepsE s.mem s2.mem ∧ ∀ v, r = .ret v → VOwned s2.mem (fnCount st) v

/-- **`EnvStepCase` from `EnvReachFacts` and `BuiltinExecKeeps`**: exit processing with no
handler returns the entry function's result (`invOwn4_exitRet`); a started frame, `.hang` and
`exit`'s `beginExit` step to themselves (`invOwn4_envSelf`); a built-in's `.ret v` returns
(`invOwn4_envRet`); `.main`, `.status`, `.trap` and a missing declaration throw. -/
theorem envStepCase_of (hR : EnvReachFacts) (hX : BuiltinExecKeeps) : EnvStepCase := by
  intro m f args o hC e st s hx hI l y s' hrun x' hk
  letI : Who := Who.main
  obtain ⟨p, file, hs, -, -⟩ := id hC
  cases hex : e.exit with
  | some how =>
    have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
      unfold envStep; simp only [hex]
    rw [hE] at hrun
    unfold exitStep at hrun
    obtain ⟨_, a, s1, _, h1, h2⟩ := run_bind_ok_inv hrun
    rw [run_get] at h1; cases h1
    simp only [hR m f args o hC e st s hx] at h2
    cases how with
    | main =>
      simp only [throwIllFormed] at h2
      exact absurd (show (throw _ : M StepRes).run o s = _ from h2) (by rw [SemM.run_throw]; simp)
    | status c => simp only at h2; exact absurd h2 (by rw [SemM.run_throw]; simp)
    | ret v =>
      rw [SemM.run_pure] at h2; cases h2
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      exact invOwn4_exitRet hI (memKeeps_refl _) hex
  | none =>
    obtain ⟨hp4, h2, hc, h4, h5⟩ := hs
    have hdb : Equiv.Corr.DeclsBuiltin m :=
      Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
    have hat := UBFreeOracleIndepB.declAttrsNilL_of_setting ⟨hp4, h2, hc, h4, h5⟩
    cases hd : m.decls[e.decl]? with
    | none =>
      exfalso
      simp only [envStep, hex, Module.decl?, hd] at hrun
      obtain ⟨_, _, _, _, h1, -⟩ := run_bind_ok_inv hrun
      exact absurd (show (throw _ : M Decl).run o s = _ from h1) (by rw [SemM.run_throw]; simp)
    | some dc =>
      obtain ⟨fn, hb, hf⟩ := hdb _ _ hd
      have hmem : dc ∈ m.decls.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
      have hpa := (hat dc hmem).1
      have hr : m.replaces? fn = none := by rcases hf with rfl | rfl | rfl | rfl <;> rfl
      simp only [envStep, hex, Module.decl?, hd, hb, hr, pure_bind] at hrun
      cases hst : e.started with
      | true =>
        simp only [hst, ↓reduceIte] at hrun
        rw [SemM.run_pure] at hrun; cases hrun
        simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
        exact invOwn4_envSelf hI (memKeeps_refl _) (fun v hv => hv) (fun v hv => hv)
      | false =>
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨_, as, s1, _, h1, hrun⟩ := run_bind_ok_inv hrun
        have e1 : s1.mem = s.mem := (mk_prelude fn e dc).run h1
        obtain ⟨_, s0, s2, _, hg, hrun⟩ := run_bind_ok_inv hrun
        rw [run_get] at hg; cases hg
        obtain ⟨_, r, s5, _, hw, hrun⟩ := run_bind_ok_inv hrun
        unfold withLimits at hw
        obtain ⟨_, mk, s3, _, ha, hw⟩ := run_bind_ok_inv hw
        have e3 : s3.mem = s1.mem := (mk_acc_actMark _).run ha
        obtain ⟨_, _, s3', _, hm, hw⟩ := run_bind_ok_inv hw
        rw [run_modify] at hm; cases hm
        obtain ⟨_, r', s4, _, hxr, hw⟩ := run_bind_ok_inv hw
        obtain ⟨_, _, s6, _, hel, hw⟩ := run_bind_ok_inv hw
        rw [SemM.run_pure] at hw; cases hw
        have e6 : s5.mem = s4.mem := (mk_exitLimits _).run hel
        obtain ⟨hK, hV⟩ := hX m f args o hC e st s hx hI dc fn as _ _ r s4 hd hb
          (by simp only [StG.setActs]; rw [e3, e1]) hxr
        have hK5 : MemKeepsE s.mem s5.mem := by rw [e6]; exact hK
        cases r with
        | ret v =>
          simp only at hrun
          obtain ⟨_, v1, s7, _, hbr, hr2⟩ := run_bind_ok_inv hrun
          have e7 : s7.mem = s5.mem := (mk_br e dc as v hpa).run hbr
          have hv1 : v1 = v := by
            unfold builtinResult at hbr
            rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hpa] at hbr
            split at hbr
            · obtain ⟨_, _, _, _, hu, _⟩ := run_bind_ok_inv hbr
              exact absurd (show (throw _ : M Unit).run o s5 = _ from hu)
                (by rw [SemM.run_throw]; simp)
            · simp only [pure_bind, SemM.run_pure] at hbr; cases hbr; rfl
          subst hv1
          obtain ⟨_, _, s8, _, hpe, hr3⟩ := run_bind_ok_inv hr2
          have e8 : s8.mem = s7.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hr3; cases hr3
          simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
          refine invOwn4_envRetE hI (by rw [e8, e7]; exact hK5) ?_
          rw [e8, e7, e6]; exact hV v1 rfl
        | exit c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hr2⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          have e9 : s'.mem = s8.mem := (mk_beginExit e _).run hr2
          have hy := rets_beginExit e (.status c) _ _ _ _ _ hr2
          subst hy
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact invOwn4_envSelfE hI (by rw [e9, e8]; exact hK5) (fun v hv => hv)
            (fun v hv => absurd hv (by simp))
        | trap =>
          exfalso
          simp only at hrun
          obtain ⟨_, _, s8, _, -, hr2⟩ := run_bind_ok_inv hrun
          exact absurd (show (throw _ : M StepRes).run o s8 = _ from hr2)
            (by rw [SemM.run_throw]; simp)
        | hang =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hrun; cases hrun
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact invOwn4_envSelfE hI (by rw [e8]; exact hK5) (fun v hv => hv)
            (fun v hv => absurd hv (by simp))
        | next c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hrun; cases hrun
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact invOwn4_envSelfE hI (by rw [e8]; exact hK5) (fun v hv => hv)
            (fun v hv => absurd hv (by simp))

end Equiv.Whole.UBFreeOracleIndepAEnvCase
