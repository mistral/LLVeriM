import Equiv.Whole.UBFreeOracleIndepAEnvCase

/-!
# `UBFreeOracleIndepAEnvCase`'s two hypotheses, discharged

`UBFreeOracleIndepAEnvCase` (`UBFreeOracleIndepAEnvCase.envStepCase_of`) proves `EnvStepCase` from two named
hypotheses; this file discharges them.

* `envReachFacts_of_reach : EnvReachFacts`, with no hypothesis: `handlers_of_reach`, by `ReachL`
  induction, shows no reached configuration has an exit handler.
* `builtinExecKeeps_of (hN : ReachNullOk) : BuiltinExecKeeps`, one arm per built-in
  (`DeclsBuiltin`):
  * `malloc`: `malloc_run`, then `memKeeps_malloc` and `vOwned_malloc`; on a null result
    `errnoSet` may store `ENOMEM` (`errnoStore`, llvm2lean `IR/Sem/Libc/Base.lean:366-402`), which
    changes bytes only, to non-fragments (`MemWriteNF`, `nf_errnoSet`);
  * `free`: `free_run`, through `freeChecked` and `memKeeps_free`; it returns `void`;
  * `puts`/`putchar`: `nf_stdio` (blocks and frames unchanged, every changed byte a
    non-fragment: the `errnoStore` of a failed write) and `stdio_rets` (an `int` result).
* `BuiltinExecKeeps` concludes `MemKeepsE` (`UBFreeOracleIndepAEnvCase`), `MemKeeps` with the byte
  clause weakened to `FragKeep`; the output path's `emitTo`/`outTarget`/`write`/`writeOrFail` and
  `errnoSet` at `failed = false` keep memory exactly (`mk_*`, `mk_errnoSet_ok`).
* `ReachNullOk` (**named hypothesis**) is what `vOwned_malloc`'s null result needs at the reached
  memory: `Mem.Wf`, and a null block 0 that is not dead and not a stack block. It is the shape of
  the `UBFreeOracleIndepAAux` side facts (`ReachL x → x.2.mem.Wf ∧ GlobOk x.2`) at block 0.
* `nullOk_empty`: `ReachNullOk`'s facts at `St.init`'s `Mem.empty`.
* `vOwned_malloc_empty`: a non-null `malloc(16)` from it is owned.
* Mutation `not_vOwned_malloc_deadNull`: with null's block dead, a failing `malloc`'s null is
  not owned at any depth.
-/

namespace Equiv.Whole.UBFreeOracleIndepAEnvFacts

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
  Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAEnv
  Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepAEnvCase

set_option autoImplicit false

/-! ## No exit handler at a reached state -/

/-- A returned run of a computation that keeps `P` ends in `P`. -/
theorem Preserves.ok {α : Type} {P : St → Prop} {x : M α} (h : Preserves P x) {o : Orc}
    {s s' : St} {l : List Event} {a : α} (hs : P s) (hr : x.run o s = .ret l (.ok a, s')) :
    P s' := by
  have := h.run o s hs
  rw [hr] at this
  exact this

/-- **Every `ReachL`-reached configuration has no exit handler**: the set-up keeps `St.init`'s
exit state (`UBFreeOracleIndepBM4.setup_code`), and each machine step keeps "no handler" (`init`,
`fnStep`, `fnResume` keep the exit state; `envStep` of F4's library heads,
`UBFreeVCNoHandlers.envStep_noHandlersLib`; `EnvFrame.resume`, `envResume_noHandlers`). -/
theorem handlers_of_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) {x : MCfg} (hx : ReachL m f args o x) :
    x.2.atexit.handlers = [] := by
  obtain ⟨p, file, hs, hst, -⟩ := hC
  obtain ⟨hp4, -, hc, -, -⟩ := hs
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  induction hx with
  | start h =>
    obtain ⟨fn, -, -, ha⟩ := UBFreeOracleIndepB.startL_inv hst
    have := (UBFreeOracleIndepB.setup_code m f ha).run (o := o) (s := St.init) rfl
    rw [h] at this
    simp only at this ⊢
    rw [this.2]; rfl
  | @step x x' l hx hm ih =>
    letI : Who := Who.main
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    have P := fun {α : Type} (x : M α) (hP : Preserves (fun s => s.atexit.handlers = []) x)
      {a : α} {l} (hr : x.run o s = .ret l (.ok a, s')) => Preserves.ok hP ih hr
    match c, h with
    | .call cc st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_init {} m cc) (fun a => a.handlers = [])) h1
    | .exec (.fn fr) st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_fnStep {} m fr) (fun a => a.handlers = [])) h1
    | .exec (.env e) st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (UBFreeVCNoHandlers.envStep_noHandlersLib {} hdb e) h1
    | .ret r [], h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_fnResume m fr r) (fun a => a.handlers = [])) h1
    | .ret r (.env e :: st), h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (envResume_noHandlers e r) h1

/-- **`EnvReachFacts`** (`UBFreeOracleIndepAEnvCase`'s first hypothesis), proved. -/
theorem envReachFacts_of_reach : EnvReachFacts :=
  fun _ _ _ _ hC _ _ _ hx => handlers_of_reach hC hx

/-! ## The built-ins' own runs -/

section Walk
variable {w : Who}
attribute [local semwalk] mk_liftExcept mk_ub mk_unsupported mk_ill mk_memRead mk_acc_fixedOf
  mk_acc_liveOf mk_acc_actMark mk_acc_actExit mk_fixedR mk_resolveR mk_resolveP

theorem mk_asInt (n : Nat) (v : Val) : Fixes StG.mem (v.asInt n : M (PVal n)) := by
  unfold Val.asInt; keeps
theorem mk_asPtr (v : Val) : Fixes StG.mem (v.asPtr : M PPtr) := by unfold Val.asPtr; keeps
attribute [local semwalk] mk_asInt mk_asPtr
theorem mk_natArg (n : Nat) (v : Val) : Fixes StG.mem (Libc.natArg n v : M _) := by
  unfold Libc.natArg; keeps
theorem mk_allocSucceeds : Fixes StG.mem (Libc.allocSucceeds : M _) := by
  unfold Libc.allocSucceeds; keeps
theorem mk_acc_liveHeap : Fixes StG.mem (LHeap.access (H := Mem) w .liveHeap) := by
  simp only [access_mem, memAccess]; exact mk_memRead _
attribute [local semwalk] mk_acc_liveHeap
theorem mk_heapFits (cfg : SemCfg) (n f : Nat) : Fixes StG.mem (Libc.heapFits cfg n f : M _) := by
  unfold Libc.heapFits; keeps
attribute [local semwalk] mk_natArg mk_allocSucceeds mk_heapFits
theorem mk_allocOk (cfg : SemCfg) (n f : Nat) : Fixes StG.mem (Libc.allocOk cfg n f : M _) := by
  unfold Libc.allocOk; keeps
-- output goes through `outTarget`/`emitTo` (llvm2lean `IR/Sem/Libc/Base.lean:232-268`)
theorem mk_emitTo (to : Libc.OutTo) (out : List UInt8) : Fixes StG.mem (Libc.emitTo to out : M _) := by
  unfold Libc.emitTo; keeps
/-- At `Mem` an OS request is `osReqPlain` (llvm2lean IR/Sem/HeapClass.lean:109-115), which
writes only `StG.os`. -/
theorem mk_osReq {β : Type} (r : OSReq β) : Fixes StG.mem (LHeap.osReq (H := Mem) w r) := by
  show Fixes StG.mem (osReqPlain r : M β)
  cases r <;> (simp only [osReqPlain]; keeps)
attribute [local semwalk] mk_osReq
theorem mk_outTarget (fd : Nat) : Fixes StG.mem (Libc.outTarget fd : M _) := by
  unfold Libc.outTarget; keeps
attribute [local semwalk] mk_emitTo mk_outTarget
theorem mk_write (a : Array Char) (to : Libc.OutTo) : Fixes StG.mem (Libc.write a to : M _) := by
  unfold Libc.write; keeps
attribute [local semwalk] mk_allocOk mk_write
theorem mk_writeOrFail (a : Array Char) (fd : Nat) :
    Fixes StG.mem (Libc.writeOrFail a fd : M _) := by
  unfold Libc.writeOrFail; keeps
/-- `errnoSet` on a call that did not fail stores nothing (llvm2lean IR/Sem/Libc/Base.lean:394-402:
both its arms are guarded by `failed`). -/
theorem mk_errnoSet_ok [Who] (e : EnvFrame) (dc : Decl) (code : Option Nat) :
    Fixes StG.mem (Libc.errnoSet e dc false code : M _) := by
  unfold Libc.errnoSet; simp only [Bool.false_and, Bool.false_eq_true, ite_false]; keeps
theorem mk_outEnd (e : EnvFrame) : Fixes StG.mem (Libc.outEnd? e : M _) := by
  unfold Libc.outEnd?; keeps
theorem mk_checkEffect (p : PPtr) (n : Nat) (wr d : Bool) :
    Fixes StG.mem (checkEffect p n wr d : M _) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; keeps
attribute [local semwalk] mk_writeOrFail mk_outEnd mk_checkEffect
theorem mk_acc_readCStr (p : PPtr) (mx : Option Nat) (ur : List Nat) :
    Fixes StG.mem (LHeap.access (H := Mem) w (.readCStr p mx ur)) := by
  simp only [access_mem, memAccess]; exact mk_memRead _
attribute [local semwalk] mk_acc_readCStr
theorem mk_cStr (p : PPtr) (mx : Option Nat) (d : Bool) :
    Fixes StG.mem (Libc.cStr p mx d : M _) := by
  unfold Libc.cStr; keeps
theorem mk_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes StG.mem (checkFree b via fam : M Unit) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; keeps
attribute [local semwalk] mk_cStr mk_checkFree
theorem mk_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (sz : Option Nat) (fr nr : Bool) :
    Fixes StG.mem (Libc.freeGuard dc pa p fam sz fr nr : M _) := by
  unfold Libc.freeGuard; keeps
theorem mk_heapPre (cfg : SemCfg) (n : Nat) :
    Fixes StG.mem (do let ok ← Libc.allocOk cfg n; let c ← chooseInt; pure (ok, c) :
      M (Bool × Nat)) := by
  keeps
end Walk

/-- **A returned run keeps the memory's frames, live blocks and bytes.** -/
def MK {α : Type} (x : M α) : Prop :=
  ∀ o s l a s', x.run o s = .ret l (.ok a, s') → MemKeeps s.mem s'.mem

theorem MK.of_fixes {α : Type} {x : M α} (h : Fixes StG.mem x) : MK x :=
  fun _ s _ _ s' hr => by rw [show s'.mem = s.mem from h.run hr]; exact memKeeps_refl _

theorem MK.bind {α β : Type} {x : M α} {f : α → M β} (hx : MK x) (hf : ∀ a, MK (f a)) :
    MK (x >>= f) := fun o s l b s' hr => by
  obtain ⟨_, a, s1, _, h1, h2⟩ := run_bind_ok_inv hr
  exact (hx o s _ a s1 h1).trans (hf a o s1 _ b s' h2)

theorem mk_free {w : Who} (fam : Fam) (p : PPtr) :
    MK (LHeap.access (H := Mem) w (.free fam p)) := fun o s l a s' hr => by
  simp only [access_mem, memAccess] at hr
  rw [run_memWrite] at hr
  split at hr
  · rename_i mm' hm; cases hr; exact memKeeps_free hm
  · cases hr

section Walk2
attribute [local semwalk] mk_liftExcept mk_ub mk_unsupported mk_ill mk_memRead mk_acc_fixedOf
  mk_acc_liveOf mk_acc_actMark mk_acc_actExit mk_fixedR mk_resolveR mk_resolveP mk_freeGuard
  mk_asPtr

theorem mk_freeChecked [Who] (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    MK (Libc.freeChecked dc fam p nr : M Unit) := by
  unfold Libc.freeChecked
  refine MK.bind (MK.of_fixes (by keeps)) fun p => ?_
  refine MK.bind (MK.of_fixes (by keeps)) fun c => ?_
  refine MK.bind (MK.of_fixes (by keeps)) fun why => ?_
  refine MK.bind (mk_free _ _) fun _ => ?_
  exact MK.of_fixes (by keeps)

/-- A built-in result whose returned value is owned at every depth of every memory. -/
def ResOwnAll (r : Libc.Res) : Prop := ∀ v, r = .ret v → ∀ mm d, VOwned mm d v

theorem rets_outEnd (e : EnvFrame) :
    Rets (fun x : Option Libc.Res => ∀ r, x = some r → ResOwnAll r) (Libc.outEnd? e : M _) := by
  unfold Libc.outEnd?
  refine Rets.bind fun k => ?_
  split <;> exact Rets.pure (by intro r hr v hv; simp_all)

theorem stdio_rets [Who] (e : EnvFrame) (dc : Decl) (f : Libc.Fn) (as : List Val)
    (hf : f = .puts ∨ f = .putchar) :
    Rets ResOwnAll (Libc.execStdio {} f e dc as : M Libc.Res) := by
  unfold Libc.execStdio
  split
  · refine Rets.bind fun _ => Rets.bind fun bs => Rets.bind_of (rets_outEnd e) fun x hx => ?_
    cases x with
    | some r => exact Rets.pure (hx r rfl)
    | none =>
      refine Rets.bind fun y => ?_
      split
      · exact Rets.pure fun v hv mm d => by cases hv; exact vOwned_int _ _ _ _
      · exact Rets.bind fun _ => Rets.pure fun v hv mm d => by cases hv; exact vOwned_int _ _ _ _
  · refine Rets.bind fun _ => Rets.bind_of (rets_outEnd e) fun x hx => ?_
    cases x with
    | some r => exact Rets.pure (hx r rfl)
    | none =>
      refine Rets.bind fun y => ?_
      split
      · exact Rets.pure fun v hv mm d => by cases hv; exact vOwned_int _ _ _ _
      · exact Rets.bind fun _ => Rets.pure fun v hv mm d => by cases hv; exact vOwned_int _ _ _ _
  · exfalso; simp at hf
  · exact Rets.throw _

attribute [local semwalk] mk_liftExcept mk_ub mk_unsupported mk_ill mk_memRead mk_acc_fixedOf
  mk_acc_liveOf mk_acc_actMark mk_acc_actExit mk_fixedR mk_resolveR mk_resolveP mk_freeGuard
  mk_asPtr mk_natArg mk_allocOk mk_writeOrFail mk_outEnd mk_cStr

/-! ### The `errno` store

A failing `puts`/`putchar`/`malloc` stores the error number into the thread's `errno` object
(`Libc.errnoSet` → `Libc.errnoStore`, llvm2lean IR/Sem/Libc/Base.lean:366-402): a `Mem.initGlobal`
of an `i32` (IR/Memory/Mem.lean:1899-1905), a `writeBytes` whose bytes are bits, no fragment. So the
memory keeps its block table and frames, and every byte is the old one or no fragment
(`MemWriteNF`). -/

/-- **A returned run keeps the block table and the frames, and writes no fragment.** -/
def NF {α : Type} (x : M α) : Prop :=
  ∀ o s l a s', x.run o s = .ret l (.ok a, s') → MemWriteNF s.mem s'.mem

theorem NF.of_fixes {α : Type} {x : M α} (h : Fixes StG.mem x) : NF x :=
  fun _ s _ _ s' hr => by rw [show s'.mem = s.mem from h.run hr]; exact memWriteNF_refl _

theorem NF.bind {α β : Type} {x : M α} {f : α → M β} (hx : NF x) (hf : ∀ a, NF (f a)) :
    NF (x >>= f) := fun o s l b s' hr => by
  obtain ⟨_, a, s1, _, h1, h2⟩ := run_bind_ok_inv hr
  exact (hx o s _ a s1 h1).trans (hf a o s1 _ b s' h2)

/-- An `i32` initialiser (`Mem.initGlobal`, llvm2lean IR/Memory/Mem.lean:1899-1905) writes bits
(`encodeInit_bits`) into the block's bytes and nothing else. -/
theorem memWriteNF_initGlobal {mm mm' : Mem} {b : BlockId} {v : Val}
    (h : mm.initGlobal b (.int 32) v = .ok mm') : MemWriteNF mm mm' := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
        refine ⟨by simp, by simp, fun b' o' => ?_⟩
        rw [Mem.byteAt_writeBytes]
        split
        · right
          obtain ⟨_, _, hx⟩ := Equiv.Ops.MemInvInitF4.encodeInit_bits (t := .int 32) trivial v _ _
            (List.getElem_mem _)
          rw [hx]; trivial
        · left; rfl
      · cases h
    · cases h

theorem nf_errnoStore [Who] (code : Option Nat) : NF (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore
  refine NF.bind (NF.of_fixes (by keeps)) fun s => ?_
  split
  · refine NF.bind (NF.of_fixes ?_) fun v => ?_
    · split <;> keeps
    simp only [checkForeign_mem, pure_bind]
    have hw : ∀ b, NF (LHeap.access ‹Who› (.initGlobal b (.int 32)
        (.int 32 (.val (BitVec.ofNat 32 v)))) : M Unit) := fun b o s l a s' hr => by
      simp only [access_mem, memAccess] at hr
      rw [run_memWrite] at hr
      split at hr
      · rename_i mm hm; cases hr; exact memWriteNF_initGlobal hm
      · cases hr
    split
    · split
      · exact NF.bind (NF.of_fixes (by keeps)) fun _ => hw _
      · exact NF.bind (NF.of_fixes (by keeps)) fun _ => hw _
    · exact hw _
  · exact NF.of_fixes (by keeps)

/-- **`errnoSet`** (llvm2lean IR/Sem/Libc/Base.lean:394-402): its `errnomem` guard, then, on a
failure, the store (`nf_errnoStore`). -/
theorem nf_errnoSet [Who] (e : EnvFrame) (dc : Decl) (b : Bool) (code : Option Nat) :
    NF (Libc.errnoSet e dc b code : M Unit) := by
  unfold Libc.errnoSet
  refine NF.bind (NF.of_fixes (by keeps)) fun s => ?_
  have hjp : NF (if b = true then Libc.errnoStore code else pure () : M Unit) := by
    split
    · exact nf_errnoStore code
    · exact NF.of_fixes (by keeps)
  dsimp only
  split
  · exact NF.bind (NF.of_fixes (by keeps)) fun _ => hjp
  · exact hjp

/-- **`puts`/`putchar`** (`Libc.execStdio`, llvm2lean IR/Sem/Libc/Stdio.lean:26-43): reads, the
output, and on an output error `errnoSet` (`nf_errnoSet`). -/
theorem nf_stdio [Who] (e : EnvFrame) (dc : Decl) (f : Libc.Fn) (as : List Val)
    (hf : f = .puts ∨ f = .putchar) :
    NF (Libc.execStdio {} f e dc as : M Libc.Res) := by
  unfold Libc.execStdio
  split
  · refine NF.bind (NF.of_fixes (by keeps)) fun _ => NF.bind (NF.of_fixes (by keeps)) fun bs =>
      NF.bind (NF.of_fixes (by keeps)) fun x => ?_
    cases x with
    | some r => exact NF.of_fixes (by keeps)
    | none =>
      refine NF.bind (NF.of_fixes (by keeps)) fun y => ?_
      split
      · exact NF.of_fixes (by keeps)
      · exact NF.bind (nf_errnoSet _ _ _ _) fun _ => NF.of_fixes (by keeps)
  · refine NF.bind (NF.of_fixes (by keeps)) fun _ => NF.bind (NF.of_fixes (by keeps)) fun x => ?_
    cases x with
    | some r => exact NF.of_fixes (by keeps)
    | none =>
      refine NF.bind (NF.of_fixes (by keeps)) fun y => ?_
      split
      · exact NF.of_fixes (by keeps)
      · exact NF.bind (nf_errnoSet _ _ _ _) fun _ => NF.of_fixes (by keeps)
  · exfalso; simp at hf
  · exact NF.of_fixes (by keeps)

/-- **`malloc`'s run**: a `Mem.malloc` of the memory before it, whose pointer it returns, gives
`mm1`; the memory after it is `mm1`, or, for a null result, `mm1` with the error number stored
(`errnoSet`, llvm2lean IR/Sem/Libc/Stdlib.lean:40-47; `MemWriteNF`). -/
theorem malloc_run [Who] (e : EnvFrame) (dc : Decl) (as : List Val) {o : Orc} {s s' : St}
    {l : List Event} {r : Libc.Res}
    (h : (Libc.execAlloc {} .malloc e dc as : M Libc.Res).run o s = .ret l (.ok r, s')) :
    ∃ fam size align sc c p mm1, s.mem.malloc fam size align sc c = .ok (p, mm1) ∧
      (s'.mem = mm1 ∨ (p = Ptr.null ∧ MemWriteNF mm1 s'.mem)) ∧
      r = .ret (.ptr (.val p)) := by
  unfold Libc.execAlloc at h
  split at h
  · obtain ⟨_, n, s1, _, h1, h⟩ := run_bind_ok_inv h
    have e1 : s1.mem = s.mem := (mk_natArg _ _).run h1
    obtain ⟨_, v, s2, _, h2, h⟩ := run_bind_ok_inv h
    obtain ⟨_, _, s3, _, h3, h⟩ := run_bind_ok_inv h
    rw [SemM.run_pure] at h; cases h
    unfold Libc.heapAlloc at h2
    obtain ⟨_, ok, t1, _, g1, h2⟩ := run_bind_ok_inv h2
    have f1 : t1.mem = s1.mem := (mk_allocOk _ _ _).run g1
    obtain ⟨_, c, t2, _, g2, h2⟩ := run_bind_ok_inv h2
    have f2 : t2.mem = t1.mem := (by keeps : Fixes StG.mem (chooseInt : M Nat)).run g2
    obtain ⟨_, p, t3, _, g3, h2⟩ := run_bind_ok_inv h2
    rw [SemM.run_pure] at h2; cases h2
    simp only [access_mem, memAccess] at g3
    rw [run_liftMem] at g3
    split at g3
    · rename_i p' mm hm
      cases g3
      rw [f2, f1, e1] at hm
      refine ⟨.malloc, n, 16, ok, c, p, mm, hm, ?_, rfl⟩
      cases hb : (Libc.isNullVal (.ptr (.val p)) && n != 0)
      · rw [hb] at h3
        exact .inl ((mk_errnoSet_ok _ _ _).run h3)
      · rw [hb] at h3
        refine .inr ⟨?_, nf_errnoSet _ _ _ _ _ _ _ _ _ h3⟩
        simp only [Libc.isNullVal, Libc.isNullArg, Bool.and_eq_true, decide_eq_true_eq] at hb
        exact hb.1
    · cases g3
  all_goals first
    | (exfalso; simp_all; done)
    | (simp only [throwIllFormed] at h; cases h)

/-- **`free`'s run** keeps the memory's frames, live blocks and bytes, and returns `void`. -/
theorem free_run [Who] (e : EnvFrame) (dc : Decl) (as : List Val) {o : Orc} {s s' : St}
    {l : List Event} {r : Libc.Res}
    (h : (Libc.execAlloc {} .free e dc as : M Libc.Res).run o s = .ret l (.ok r, s')) :
    MemKeeps s.mem s'.mem ∧ r = .ret .unit := by
  unfold Libc.execAlloc at h
  split at h
  all_goals first
    | (exfalso; simp_all; done)
    | (simp only [throwIllFormed] at h; cases h)
    | skip
  obtain ⟨_, p, s1, _, h1, h⟩ := run_bind_ok_inv h
  have e1 : s1.mem = s.mem := (mk_asPtr _).run h1
  obtain ⟨_, _, s2, _, h2, h⟩ := run_bind_ok_inv h
  rw [SemM.run_pure] at h; cases h
  exact ⟨e1 ▸ mk_freeChecked _ _ _ _ _ _ _ _ _ h2, rfl⟩

end Walk2

/-- **The memory facts `BuiltinExecKeeps` needs at a reached environment frame** (named
hypothesis; side facts give them): memory is well formed, and null's block 0 exists, is not dead
and is not a stack block. -/
def ReachNullOk : Prop :=
  ∀ m f args o, InSetting m f args o → ∀ x, ReachL m f args o x →
    x.2.mem.Wf ∧
      ∃ k, x.2.mem.meta? Ptr.null.blk = some k ∧ k.live ≠ .dead ∧ k.kind ≠ .stack

/-- **`BuiltinExecKeeps`** (`UBFreeOracleIndepAEnvCase`'s second hypothesis) from `ReachNullOk`. -/
theorem builtinExecKeeps_of (hN : ReachNullOk) : BuiltinExecKeeps := by
  intro m f args o hC e st s hx _ dc fn as s1 l r s2 hd hb e1 h
  letI : Who := Who.main
  obtain ⟨p, file, hs, -, -⟩ := id hC
  obtain ⟨hp4, -, hc, -, -⟩ := hs
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  obtain ⟨fn', hb', hf⟩ := hdb _ _ hd
  rw [hb] at hb'; cases hb'
  rcases hf with rfl | rfl | rfl | rfl
  · obtain ⟨fam, size, align, sc, c, q, mm1, hm, hs, rfl⟩ := malloc_run e dc as h
    rw [e1] at hm
    obtain ⟨hW, k, hk, hl, hs0⟩ := hN m f args o hC _ hx
    have hq := vOwned_malloc hm (frameBlk_lt_of_wf hW) (vOwned_null hW hk hl hs0 0)
    rcases hs with hs | ⟨-, hw⟩
    · rw [hs]
      exact ⟨.of_keeps (memKeeps_malloc hm), fun v hv => by cases hv; exact hq _⟩
    · refine ⟨(MemKeepsE.of_keeps (memKeeps_malloc hm)).trans hw.keepsE, fun v hv => ?_⟩
      cases hv
      exact vOwned_transfer (hq _) (transfer_keepsE hw.keepsE _)
  · obtain ⟨hk, rfl⟩ := free_run e dc as h
    exact ⟨.of_keeps (e1 ▸ hk), fun v hv => by cases hv; exact vOwned_unit _ _⟩
  · have hF := nf_stdio e dc .puts as (.inl rfl) o s1 l r s2 h
    refine ⟨e1 ▸ hF.keepsE, fun v hv => ?_⟩
    exact stdio_rets e dc .puts as (.inl rfl) o s1 l r s2 h v hv _ _
  · have hF := nf_stdio e dc .putchar as (.inr rfl) o s1 l r s2 h
    refine ⟨e1 ▸ hF.keepsE, fun v hv => ?_⟩
    exact stdio_rets e dc .putchar as (.inr rfl) o s1 l r s2 h v hv _ _

/-! ## Rule 6: `ReachNullOk`'s memory facts at work, and without them -/

/-- **Instance**: `ReachNullOk`'s memory facts hold at `St.init`'s memory `Mem.empty` (null's block
0 is `BlockMeta.null`: alive, not a stack block). -/
theorem nullOk_empty :
    Mem.empty.Wf ∧
      ∃ k, Mem.empty.meta? Ptr.null.blk = some k ∧ k.live ≠ .dead ∧ k.kind ≠ .stack :=
  ⟨Mem.Wf.empty, BlockMeta.null, rfl, by decide, by decide⟩

/-- **Instance**: `malloc(16)` from `Mem.empty` succeeds (at `c = 0`) with a non-null pointer, which
is owned at depth 0, through `builtinExecKeeps_of`'s malloc arm (`vOwned_malloc`, `vOwned_null`). -/
theorem vOwned_malloc_empty : ∃ p mm, Mem.empty.malloc .malloc 16 16 true 0 = .ok (p, mm) ∧
    p ≠ Ptr.null ∧ VOwned mm 0 (.ptr (.val p)) := by
  obtain ⟨p, mm, h⟩ : ∃ p mm, Mem.empty.malloc .malloc 16 16 true 0 = .ok (p, mm) :=
    ⟨_, _, rfl⟩
  refine ⟨p, mm, h, ?_, ?_⟩
  · have hb : (match Mem.empty.malloc .malloc 16 16 true 0 with
        | .ok (q, _) => decide (q ≠ Ptr.null) | .error _ => false) = true := by decide
    rw [h] at hb; exact of_decide_eq_true hb
  exact vOwned_malloc h (frameBlk_lt_of_wf nullOk_empty.1)
    (vOwned_null nullOk_empty.1 rfl (by decide) (by decide) 0) 0

/-- A memory whose null block 0 is dead. -/
def memDeadNull : Mem := { Mem.empty with blocks := #[{ BlockMeta.null with live := .dead }] }

/-- **Mutation**: without `ReachNullOk`'s "block 0 is not dead", a failing `malloc` (`succeed =
false`) returns null, which is not owned (not live) at any depth: `BuiltinExecKeeps`' result
clause fails. -/
theorem not_vOwned_malloc_deadNull (d : Nat) :
    memDeadNull.malloc .malloc 16 16 false 0 = .ok (Ptr.null, memDeadNull) ∧
      ¬ VOwned memDeadNull d (.ptr (.val Ptr.null)) := by
  refine ⟨rfl, fun ⟨hv, _⟩ => ?_⟩
  cases hv with
  | ptr _ h =>
    obtain ⟨k, hk, hl⟩ := h
    cases hk
    exact hl rfl

end Equiv.Whole.UBFreeOracleIndepAEnvFacts
