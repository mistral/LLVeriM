import Equiv.Whole.ArgvStrLowNewMalloc
import Equiv.Whole.UBFreeOracleIndepAAuxGlobFnStepOps
import Equiv.Whole.UBFreeOracleIndepAReachInit
import Equiv.Ops.HeapNotDeadF4

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

/-!
# Rest arm: environment frames other than an acting `malloc`

A piece of `NewLowRestStmt`, namely the
environment-frame class. An `envStep` from a frame that is not an acting `malloc` frame
(`¬ (e.exit = none ∧ name = "malloc")`) keeps `mem.blocks.size`, in a module whose declarations are
the built-ins (`DeclsBuiltin`, from `Corr`):

* exit processing (`exitStep`) keeps the memory (`Fixes StG.mem`);
* a started frame steps to itself;
* `free` only marks a block freed (`Mem.free` keeps the block table's size, `size_free`);
* `puts`/`putchar` keep the memory;
* the prelude, `withLimits`, `builtinResult` (its `exitParams` only poisons bytes), the pending check
  and `beginExit` keep the block table.

The size is kept exactly (not just bounded), and no `Mem.Wf` premise is needed. Compare
`UBFreeOracleIndepAEnvAvoid.size_envStep` (`≤`, at any environment step): at a frame that is not
an acting `malloc`, this `=` form is the stronger one.

* `size_envStep_rest`: the run-level form.
* `size_machineT_env_rest`: the machine-step form, at `x.1 = .exec (.env e) st`.

See `ArgvStrLowNewEnvExamples.lean`.
-/

namespace Equiv.Whole.ArgvStrEq

section Walk
open UBFreeOracleIndepAEnvCase (mk_ub mk_unsupported mk_ill)
open UBFreeOracleIndepAReachInit (mfix_func?)
open UBFreeOracleIndepAAux.GlobOps (gkeeps_getAddrs)
open UBFreeOracleIndepAEnvFacts (mk_asPtr)

theorem mfix_decl? (m : Module) (d : DeclId) : Fixes (StG.mem (H := Mem)) (m.decl? d : M Decl) := by
  unfold Module.decl?; split
  · exact Fixes.pure' _
  · exact Fixes.throw' _

attribute [local semwalk] mk_ub mk_unsupported mk_ill mfix_func? mfix_decl?

theorem mfix_codeTy (m : Module) (c : Code) : Fixes (StG.mem (H := Mem)) (codeTy m c : M FnTy) := by
  unfold codeTy; split <;> semwalk (disch := rfl)

attribute [local semwalk] mfix_codeTy gkeeps_getAddrs mk_asPtr

/-- **Exit processing keeps the memory** (`exitStep`: a handler's call is only prepared). -/
theorem mfix_exitStep [Who] (m : Module) (e : EnvFrame) (how : EnvExit) :
    Fixes StG.mem (exitStep m e how : M StepRes) := by
  unfold exitStep; semwalk (disch := rfl)

end Walk

/-! ## Runs that keep the block count -/

/-- **A returned run keeps the block count.** -/
def SizeK {α : Type} (x : M α) : Prop :=
  ∀ o s l a s', x.run o s = .ret l (.ok a, s') → s'.mem.blocks.size = s.mem.blocks.size

theorem SizeK.of_fixes {α : Type} {x : M α} (h : Fixes StG.mem x) : SizeK x :=
  fun _ _ _ _ _ hr => by rw [show _ = _ from h.run hr]

theorem SizeK.bind {α β : Type} {x : M α} {f : α → M β} (hx : SizeK x) (hf : ∀ a, SizeK (f a)) :
    SizeK (x >>= f) := fun o s l b s' hr => by
  obtain ⟨_, a, s1, _, h1, h2⟩ := run_bind_ok_inv hr
  exact (hf a o s1 _ b s' h2).trans (hx o s _ a s1 h1)

theorem size_free {mm mm' : Mem} {fam : Fam} {p : PPtr} (h : mm.free fam p = .ok mm') :
    mm'.blocks.size = mm.blocks.size := by
  unfold Mem.free at h
  repeat' (split at h)
  all_goals first
    | (cases h; rfl)
    | (cases h; exact Mem.size_modifyMeta _ _ _)
    | cases h

theorem sk_free {w : Who} (fam : Fam) (p : PPtr) :
    SizeK (LHeap.access (H := Mem) w (.free fam p)) := fun o s l a s' hr => by
  simp only [access_mem, memAccess] at hr
  rw [run_memWrite] at hr
  split at hr
  · rename_i mm' hm; cases hr; exact size_free hm
  · cases hr

theorem blocks_poisonMem (a : ParamAttrs) (u : Bool) (x : Option Val) (mm : Mem) :
    (a.poisonMem u x mm).blocks = mm.blocks := by
  unfold ParamAttrs.poisonMem; split
  · exact Equiv.Ops.blocks_poisonArg _ _ _
  · rfl

theorem sk_poisonParam [Who] (a : ParamAttrs) (u : Bool) (x : Option Val) :
    SizeK (poisonParam a u x : M Unit) := fun o s l r s' hr => by
  simp only [poisonParam, access_mem, memAccess] at hr
  rw [run_memWrite] at hr
  cases hr
  exact congrArg Array.size (blocks_poisonMem a u x s.mem)

theorem SizeK.pure {α : Type} (a : α) : SizeK (pure a : M α) := SizeK.of_fixes (Fixes.pure' a)

/-- A run that keeps the block table (`UBFreeOracleIndepAEnvFacts.NF`: `MemWriteNF`) keeps the
block count. -/
theorem SizeK.of_nf {α : Type} {x : M α} (h : UBFreeOracleIndepAEnvFacts.NF x) : SizeK x :=
  fun o s l a s' hr => by rw [(h o s l a s' hr).blocks]

/-- **An exit's parameter pass outside a defined function's end** (`fin = false`) keeps the block
count: it only poisons bytes (`poisonParam`). -/
theorem sk_exitParams [Who] (u : Bool) (arg : Nat → Option Val) :
    ∀ (as : List ParamAttrs) (i : Nat), SizeK (exitParams false u arg as i : M Unit)
  | [], _ => SizeK.pure _
  | a :: as, i => by
    unfold exitParams
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · exact SizeK.bind (sk_poisonParam _ _ _) fun _ => sk_exitParams u arg as (i + 1)
    · exact sk_exitParams u arg as (i + 1)

section Walk2
open UBFreeOracleIndepAEnvCase (mk_liftExcept mk_ub mk_unsupported mk_ill mk_memRead
  mk_acc_fixedOf mk_acc_liveOf mk_acc_actMark mk_acc_actExit mk_fixedR mk_resolveR mk_resolveP)
open UBFreeOracleIndepAEnvFacts (mk_freeGuard mk_asPtr)
attribute [local semwalk] mk_liftExcept mk_ub mk_unsupported mk_ill mk_memRead mk_acc_fixedOf
  mk_acc_liveOf mk_acc_actMark mk_acc_actExit mk_fixedR mk_resolveR mk_resolveP mk_freeGuard
  mk_asPtr

theorem sk_freeChecked [Who] (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    SizeK (Libc.freeChecked dc fam p nr : M Unit) := by
  unfold Libc.freeChecked
  refine SizeK.bind (SizeK.of_fixes (by keeps)) fun p => ?_
  refine SizeK.bind (SizeK.of_fixes (by keeps)) fun c => ?_
  refine SizeK.bind (SizeK.of_fixes (by keeps)) fun why => ?_
  refine SizeK.bind (sk_free _ _) fun _ => ?_
  exact SizeK.of_fixes (by keeps)

/-- **`free`'s own run keeps the block count** (`Mem.free` only marks a block freed). -/
theorem sk_execFree [Who] (e : EnvFrame) (dc : Decl) (as : List Val) :
    SizeK (Libc.execAlloc {} .free e dc as : M Libc.Res) := fun o s l r s' h => by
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
  rw [← e1]; exact sk_freeChecked _ _ _ _ _ _ _ _ _ h2
end Walk2

theorem sk_builtinResult [Who] (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    SizeK (builtinResult e dc args v : M Val) := by
  unfold builtinResult
  split
  · exact SizeK.bind (SizeK.of_fixes (UBFreeOracleIndepAEnvCase.mk_ub _)) fun _ =>
      SizeK.bind (sk_exitParams _ _ _ _) fun _ => SizeK.pure _
  · exact SizeK.bind (sk_exitParams _ _ _ _) fun _ => SizeK.pure _

/-- **The built-ins other than `malloc`** (`free`, `puts`, `putchar`) keep the block count. -/
theorem sk_exec_rest [Who] {m : Module} {fn : Libc.Fn} (hf : fn = .free ∨ fn = .puts ∨ fn = .putchar)
    (e : EnvFrame) (dc : Decl) (as : List Val) : SizeK (Libc.exec {} m fn e dc as : M Libc.Res) := by
  rcases hf with rfl | rfl | rfl
  · exact sk_execFree e dc as
  · exact SizeK.of_nf (UBFreeOracleIndepAEnvFacts.nf_stdio e dc .puts as (.inl rfl))
  · exact SizeK.of_nf (UBFreeOracleIndepAEnvFacts.nf_stdio e dc .putchar as (.inr rfl))

open UBFreeOracleIndepAEnvCase (mk_prelude mk_acc_actMark mk_exitLimits mk_pending
  mk_beginExit) in
/-- **An environment frame step that is not an acting `malloc` keeps the block count**: exit
processing (`exitStep`) keeps the memory; a started frame steps to itself; `free` only marks a
block freed; `puts`/`putchar` keep the memory; the frame's prelude, limits, result checks
(`builtinResult`: its `exitParams` only poisons bytes, `Equiv.Ops.blocks_poisonArg`), pending
check and `beginExit` keep the block table. -/
theorem size_envStep_rest [Who] {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {e : EnvFrame}
    (hR : ¬ (e.exit = none ∧ ∃ dc, m.decls[e.decl]? = some dc ∧ dc.name = "malloc"))
    {o : Orc} {s s' : St} {l : List Event} {y : StepRes}
    (h : (envStep {} m e : M StepRes).run o s = .ret l (.ok y, s')) :
    s'.mem.blocks.size = s.mem.blocks.size := by
  cases hex : e.exit with
  | some how =>
    have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
      unfold envStep; simp only [hex]
    rw [hE] at h
    rw [(mfix_exitStep m e how).run h]
  | none =>
    cases hd : m.decls[e.decl]? with
    | none =>
      exfalso
      simp only [envStep, hex, Module.decl?, hd] at h
      obtain ⟨_, _, _, _, h1, -⟩ := run_bind_ok_inv h
      exact absurd (show (throw _ : M Decl).run o s = _ from h1) (by rw [SemM.run_throw]; simp)
    | some dc =>
      obtain ⟨fn, hbi, hf⟩ := hdb _ _ hd
      have hf' : fn = .free ∨ fn = .puts ∨ fn = .putchar := by
        rcases hf with rfl | hf
        · exact absurd ⟨hex, dc, hd, UBFreeOracleIndepB.name_malloc hbi⟩ hR
        · exact hf
      have hr : m.replaces? fn = none := by rcases hf' with rfl | rfl | rfl <;> rfl
      simp only [envStep, hex, Module.decl?, hd, hbi, hr, pure_bind] at h
      cases hst : e.started with
      | true =>
        simp only [hst, ↓reduceIte] at h
        rw [SemM.run_pure] at h; cases h; rfl
      | false =>
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, as, s1, _, h1, h⟩ := run_bind_ok_inv h
        have e1 : s1.mem = s.mem := (mk_prelude fn e dc).run h1
        obtain ⟨_, s0, s2, _, hg, h⟩ := run_bind_ok_inv h
        rw [run_get] at hg; cases hg
        obtain ⟨_, r, s5, _, hw, h⟩ := run_bind_ok_inv h
        unfold withLimits at hw
        obtain ⟨_, mk, s3, _, ha, hw⟩ := run_bind_ok_inv hw
        have e3 : s3.mem = s1.mem := (mk_acc_actMark _).run ha
        obtain ⟨_, _, s3', _, hm, hw⟩ := run_bind_ok_inv hw
        rw [run_modify] at hm; cases hm
        obtain ⟨_, r', s4, _, hxr, hw⟩ := run_bind_ok_inv hw
        obtain ⟨_, _, s6, _, hel, hw⟩ := run_bind_ok_inv hw
        rw [SemM.run_pure] at hw; cases hw
        have e6 : s5.mem = s4.mem := (mk_exitLimits _).run hel
        have hN : s5.mem.blocks.size = s.mem.blocks.size := by
          rw [e6, sk_exec_rest hf' e dc as _ _ _ _ _ hxr]
          simp [StG.setActs, e3, e1]
        cases r with
        | ret v =>
          simp only at h
          obtain ⟨_, v1, s7, _, hbr, h⟩ := run_bind_ok_inv h
          have e7 := sk_builtinResult e dc as v _ _ _ _ _ hbr
          obtain ⟨_, _, s8, _, hpe, h⟩ := run_bind_ok_inv h
          have e8 : s8.mem = s7.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at h; cases h
          rw [e8, e7]; exact hN
        | exit c =>
          simp only at h
          obtain ⟨_, _, s8, _, hpe, h⟩ := run_bind_ok_inv h
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          have e9 : s'.mem = s8.mem := (mk_beginExit e _).run h
          rw [e9, e8]; exact hN
        | trap =>
          exfalso
          simp only at h
          obtain ⟨_, _, s8, _, -, h⟩ := run_bind_ok_inv h
          exact absurd (show (throw _ : M StepRes).run o s8 = _ from h)
            (by rw [SemM.run_throw]; simp)
        | hang =>
          simp only at h
          obtain ⟨_, _, s8, _, hpe, h⟩ := run_bind_ok_inv h
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at h; cases h
          rw [e8]; exact hN
        | next c =>
          simp only at h
          obtain ⟨_, _, s8, _, hpe, h⟩ := run_bind_ok_inv h
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at h; cases h
          rw [e8]; exact hN

open UBFreeOracleIndepAReach (machineT_inl run_map_ok) in
/-- **A machine step from an environment frame that is not an acting `malloc`** keeps the block
count. -/
theorem size_machineT_env_rest {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {o : Orc}
    {x x' : MCfg} {l' : List Event} {e : EnvFrame} {st : List CallFrame}
    (hx1 : x.1 = .exec (.env e) st)
    (hR : ¬ (e.exit = none ∧ ∃ dc, m.decls[e.decl]? = some dc ∧ dc.name = "malloc"))
    (hm : machineT {} m o x = .ret l' (.inl x')) : x'.2.mem.blocks.size = x.2.mem.blocks.size := by
  letI : Who := Who.main
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h ⊢
  subst hx1
  obtain ⟨y, h1, -⟩ := run_map_ok h
  exact size_envStep_rest hdb hR h1

end Equiv.Whole.ArgvStrEq
