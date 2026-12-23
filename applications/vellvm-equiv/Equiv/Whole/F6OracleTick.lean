import Equiv.Whole.F6Oracle
import Equiv.Ops.MemInvInitF4L
import Equiv.Ops.TickKeepF5
import Equiv.Corr.Literal

/-!
# LLVM2Lean's counter at `@main`'s entry is `initAns6`'s length

`oracleOf6` answers LLVM2Lean's module set-up with `initAns6 m env` and then Vellvm's run from the
counter `(initAns6 m env).length` (`F6Oracle.oracleFrom6_oracleOf6`). `GlueF6Step`'s entry
statements (`R_F6_main_entry0`, `R_F6_entry_argc`) take the oracle hand-off at
`HasTicks.tick s1 .int`, LLVM2Lean's internal counter at `@main`'s entry. This file proves that the
two agree on every returning set-up run, whatever the oracle:

* `kt_initModule_tick`: `initModule m` makes `initTicks m` internal choices, one per global, one
  per function and declaration (`allocCode`), one per label block (`Func.addrCount`); the
  initialisers make none (`TickKeepF5.tkeeps_constEval`);
* `kt_argvSetupL_tick`: `argvSetupL` makes 2 (the string's block and `argv`'s);
* `initAns6_length`: `initAns6 m env` has `initTicks m` answers, plus 2 exactly when `main` is
  `i32 (i32, ptr)`;
* **`tick_initModule6`** (`i32 main()`, the counter after `initModule` from `{ mem := Mem.empty }`,
  as `R_F6_main_entry0` takes `s1`) and **`tick_mainSetup6`** (`i32 main(i32, ptr)`, the counter after
  `mainSetupL`, as `R_F6_entry_argc` takes `s1`): `HasTicks.tick s1 .int = (initAns6 m env).length`.

The only hypothesis is that the set-up run returns (`initModule` did not throw); a throwing set-up
never reaches `@main`'s entry. `env` is free: the count does not depend on Vellvm's addresses.

Rule 6: `puts_add.ll` (a global, a declaration of `@puts`, `main(i32, ptr)`), `initAns6_puts` at an
actual kernel-evaluated run (`mainSetup_puts_o0`: counter 6 = 1 + 1 + 1 + 1 label block + 2), and
the mutation `initTicks_puts_ne` (without `argv`'s two answers the count is 4, not 6).
-/

namespace Equiv.Whole.F6OracleTick

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Ops.MemInvInitF4 (KT.chooseInt' KT.forIn_prefix)

set_option autoImplicit false
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The number of internal choices `initModule m` makes. -/
def initTicks (m : Module) : Nat :=
  m.globals.size + m.funcs.size + m.decls.size + (m.funcs.toList.map (·.addrCount)).sum

/-- One internal choice advances the counter by one. -/
@[simp] theorem ticks_bump_int (s : St) : (HasTicks.bump s .int).ticks.int = s.ticks.int + 1 := by
  show (HasTicks.ticks (HasTicks.bump s .int)).int = _
  rw [HasTicks.ticks_bump]; rfl

/-- An environment answer leaves the internal counter alone. -/
@[simp] theorem ticks_bump_env_int (s : St) : (HasTicks.bump s .env).ticks.int = s.ticks.int := by
  show (HasTicks.ticks (HasTicks.bump s .env)).int = _
  rw [HasTicks.ticks_bump]; rfl

/-- `chooseEnvs` (LLVM2Lean `IR/Sem/Havoc.lean`, drawn by `initModule` for a global
without initialiser, `IR/Sem/Run.lean`) draws environment answers only: the internal
counter is fixed. -/
theorem tkeeps_chooseEnvs : ∀ n, Fixes Equiv.Ops.TickKeepF5.tint (chooseEnvs n : M (List Nat))
  | 0 => by rw [chooseEnvs]; exact Fixes.pure' _
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (Fixes.choose' fun s => ticks_bump_env_int s) fun _ =>
      Fixes.bind (tkeeps_chooseEnvs n) fun _ => Fixes.pure' _

section
variable [Who]

omit [Who] in
theorem kt_of_fixes {α : Type} {x : M α} (h : Fixes Equiv.Ops.TickKeepF5.tint x) (k : Nat) :
    KT (fun s => s.ticks.int = k) x (fun _ s => s.ticks.int = k) :=
  KT.of_run fun o s hs => by
    split
    · rename_i l a s' hr
      have := h.run hr
      simp only [Equiv.Ops.TickKeepF5.tint] at this
      rw [this, hs]
    · trivial
    · trivial

theorem kt_allocCode_tick (k n : Nat) (u : Nat → Bool) :
    KT (fun s => s.ticks.int = k) (IR.allocCode n u : M _) (fun _ s => s.ticks.int = k + n) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [access_mem, memAccess]
  refine ((KT.forIn_prefix (fun _ => True) (fun pre _ s => s.ticks.int = k + pre.length)
    (fun pre x b _ => ?_) _ [] #[] (fun _ _ => trivial)).conseq
    (fun s hs => by simpa using hs) fun _ _ h => by simpa using h).bind fun ps =>
      KT.pure ps fun _ h => h
  refine KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun _ s => s.ticks.int = k + (pre ++ [x]).length)
    fun s hs a mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, h⟩
  obtain ⟨s₀, h₀, rfl⟩ := hs
  rw [St.ticks_setMem, ticks_bump_int, h₀]; simp; omega

/-- **`initModule`'s counter**: a returning run advances the internal counter by `initTicks m`. -/
theorem kt_initModule_tick (m : Module) (k : Nat) :
    KT (fun s => s.ticks.int = k) (IR.initModule m : M Unit)
      (fun _ s => s.ticks.int = k + initTicks m) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  refine KT.bind (R := fun _ s => s.ticks.int = k + m.globals.size) ?_ fun gs => ?_
  · refine (KT.forIn_prefix (fun _ => True) (fun pre _ s => s.ticks.int = k + pre.length)
      (fun pre g gs _ => ?_) m.globals.toList [] #[] (fun _ _ => trivial)).conseq
      (fun s hs => by simpa using hs) fun _ _ h => by simpa using h
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun _ s => s.ticks.int = k + (pre ++ [g]).length)
      fun s hs p mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, h⟩
    obtain ⟨s₀, h₀, rfl⟩ := hs
    rw [St.ticks_setMem, ticks_bump_int, h₀]; simp; omega
  refine (kt_allocCode_tick _ _ _).bind fun funcs => ?_
  refine (kt_allocCode_tick _ _ _).bind fun decls => ?_
  let k1 := k + m.globals.size + m.funcs.size + m.decls.size
  refine KT.bind (R := fun _ s => s.ticks.int = k1 + (m.funcs.toList.map (·.addrCount)).sum) ?_
    fun bl => ?_
  · have hz : m.funcs.toList.zipIdx.map (·.1.addrCount) = m.funcs.toList.map (·.addrCount) := by
      rw [← List.zipIdx_map_fst 0 m.funcs.toList, List.map_map, List.zipIdx_map_fst]; rfl
    refine (KT.forIn_prefix (fun _ => True)
      (fun pre _ s => s.ticks.int = k1 + (pre.map (·.1.addrCount)).sum)
      (fun pre x b _ => ?_) m.funcs.toList.zipIdx [] [] (fun _ _ => trivial)).conseq
      (fun s hs => by simp only [List.map_nil, List.sum_nil]; omega)
      fun _ _ h => by rw [List.nil_append, hz] at h; exact h
    refine KT.bind (R := fun _ s => s.ticks.int = k1 + ((pre ++ [x]).map (·.1.addrCount)).sum)
      ?_ fun r => KT.pure _ fun s h => ⟨_, rfl, h⟩
    refine (KT.forIn_prefix (fun _ => True)
      (fun pre' _ s => s.ticks.int = k1 + (pre.map (·.1.addrCount)).sum + pre'.length)
      (fun pre' l b' _ => ?_) (List.range x.1.addrCount) [] b (fun _ _ => trivial)).conseq
      (fun s hs => by simpa using hs)
      fun _ _ h => by simp only [List.nil_append, List.length_range] at h; simp; omega
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun _ s => s.ticks.int =
        k1 + (pre.map (·.1.addrCount)).sum + (pre' ++ [l]).length)
      fun s hs a mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, h⟩
    obtain ⟨s₀, h₀, rfl⟩ := hs
    rw [St.ticks_setMem, ticks_bump_int, h₀]; simp; omega
  refine (KT.modify (Q := fun _ s => s.ticks.int = k + initTicks m)
    fun s hs => by rw [St.ticks_setAddrs, hs]; simp only [initTicks, k1]; omega).bind fun _ => ?_
  refine (kt_of_fixes ?_ _).bind fun _ => KT.pure () fun _ h => h
  refine Fixes.forIn_list fun x _ => ?_
  obtain ⟨g, p⟩ := x
  dsimp only
  split
  · keeps; exact Equiv.Ops.TickKeepF5.tkeeps_constEval _
  · exact Fixes.bind (tkeeps_chooseEnvs _) fun _ => by keeps

/-- **`argvSetupL`'s counter**: its two internal choices (the string's and `argv`'s blocks). -/
theorem kt_argvSetupL_tick (file : String) (k : Nat) :
    KT (fun s => s.ticks.int = k) (Sim.L.argvSetupL file : M Val)
      (fun _ s => s.ticks.int = k + 2) := by
  unfold Sim.L.argvSetupL
  refine KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun _ s => s.ticks.int = k + 1) fun s hs str mm e => ?_).bind
    fun str => ?_
  · obtain ⟨s₀, h₀, rfl⟩ := hs
    rw [St.ticks_setMem, ticks_bump_int, h₀]
  refine (KT.memWrite (Q := fun _ s => s.ticks.int = k + 1)
    fun s hs mm e => by rw [St.ticks_setMem, hs]).bind fun _ => ?_
  refine KT.chooseInt'.bind fun c2 => ?_
  refine (KT.liftMem (Q := fun _ s => s.ticks.int = k + 2) fun s hs arr mm e => ?_).bind
    fun arr => ?_
  · obtain ⟨s₀, h₀, rfl⟩ := hs
    rw [St.ticks_setMem, ticks_bump_int, h₀]
  refine (KT.memWrite (Q := fun _ s => s.ticks.int = k + 2)
    fun s hs mm e => by rw [St.ticks_setMem, hs]).bind fun _ => ?_
  exact KT.pure _ fun _ h => h

end

/-! ## The length of `initAns6` -/

/-- `main`'s type with `argc` and `argv`. -/
abbrev argcTy : FnTy := ⟨[.int 32, .ptr], .int 32, false⟩

theorem initAns6_length (m : Module) (env : Vellvm.Semantics.InterpretationStack.FusedS) :
    (Equiv.Whole.F6.initAns6 m env).length = initTicks m +
      (match (Equiv.Whole.mainIdx m).bind (m.funcs[·]?) with
       | some fn => if fn.ty == argcTy then 2 else 0
       | none => 0) := by
  unfold Equiv.Whole.F6.initAns6 initTicks
  simp only [List.length_append, List.length_map, Array.length_toList, List.length_flatMap,
    List.length_replicate]
  split <;> (try split) <;> simp_all <;> omega

/-! ## The counter at `@main`'s entry -/

/-- **`i32 main()`**: after `initModule`, LLVM2Lean's internal counter is the number of
`initAns6`'s answers. -/
theorem tick_initModule6 {m : Module} {f : FnId} {fn : Func} (hmi : Equiv.Whole.mainIdx m = some f)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (env : Vellvm.Semantics.InterpretationStack.FusedS) {o : Orc} {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1)) :
    HasTicks.tick s1 .int = (Equiv.Whole.F6.initAns6 m env).length := by
  letI : Who := Who.main
  have := (kt_initModule_tick m 0).run (o := o) (s := { mem := Mem.empty }) rfl
  rw [hrun] at this
  rw [initAns6_length, hmi]
  simp only [Option.bind_some, hf, hty]
  show s1.ticks.int = _
  rw [this]; simp

/-- **`i32 main(i32, ptr)`**: after `mainSetupL` (`initModule`, then `argv`'s two blocks),
LLVM2Lean's internal counter is the number of `initAns6`'s answers. -/
theorem tick_mainSetup6 {m : Module} {f : FnId} {fn : Func} (hmi : Equiv.Whole.mainIdx m = some f)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = argcTy) (file : String)
    (env : Vellvm.Semantics.InterpretationStack.FusedS) {o : Orc} {sL : St} {l : List Event} {ct : CallTarget}
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init = .ret l (.ok ct, sL)) :
    HasTicks.tick sL .int = (Equiv.Whole.F6.initAns6 m env).length := by
  letI : Who := Who.main
  have hk : KT (fun s => s.ticks.int = 0) (Sim.L.mainSetupL m f file : M CallTarget)
      (fun _ s => s.ticks.int = initTicks m + 2) := by
    unfold Sim.L.mainSetupL
    refine (kt_initModule_tick m 0).bind fun _ => ?_
    rw [bind_assoc]
    refine (kt_argvSetupL_tick file _).bind fun v => ?_
    rw [pure_bind]
    exact KT.pure _ fun s h => by rw [h]; omega
  have := hk.run (o := o) (s := St.init) rfl
  rw [hrun] at this
  rw [initAns6_length, hmi]
  simp only [Option.bind_some, hf, hty]
  show sL.ticks.int = _
  rw [this]; simp

/-! ## Rule 6: an instance with a global, a declaration and `argv` -/

/-- `puts_add.ll`: `@s = global [3 x i8] c"hi\00"`, `declare i32 @puts(ptr)`,
`define i32 @main(i32 %argc, ptr %argv)`. -/
def mPuts : Module := ll_file% "fixtures/vtests/puts_add.ll"

/-- The zero oracle. -/
def o0 : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- `mPuts`'s `initModule` makes 4 choices: one global, one function, one declaration, and
`main`'s one label block (`Func.addrCount` counts every block, reachable or not); `argv` 2 more. -/
theorem initTicks_puts : initTicks mPuts = 4 := by decide +kernel

theorem mainIdx_puts : Equiv.Whole.mainIdx mPuts = some 0 := by decide +kernel

theorem main_puts : ∃ fn, mPuts.funcs[0]? = some fn ∧ fn.ty = argcTy :=
  ⟨_, rfl, by decide +kernel⟩

/-- An actual run of `mainSetupL` on `mPuts` at the zero oracle returns, with LLVM2Lean's counter at
`6`. -/
theorem mainSetup_puts_o0 : ∃ l ct sL,
    (letI : Who := Who.main; (Sim.L.mainSetupL mPuts 0 "todo" : M CallTarget)).run o0 St.init =
      .ret l (.ok ct, sL) ∧ HasTicks.tick sL .int = 6 := by
  have h : (match (letI : Who := Who.main;
      (Sim.L.mainSetupL mPuts 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret _ (.ok _, s) => decide (HasTicks.tick s .int = 6)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i l ct s heq
    exact ⟨l, ct, s, heq, of_decide_eq_true h⟩
  · cases h

/-- **The instance**: at every Vellvm environment, `initAns6 mPuts` has the 6 answers that
`mainSetupL`'s run consumes (`tick_mainSetup6` at a real run). -/
theorem initAns6_puts (env : Vellvm.Semantics.InterpretationStack.FusedS) :
    (Equiv.Whole.F6.initAns6 mPuts env).length = 6 := by
  obtain ⟨fn, hf, hty⟩ := main_puts
  obtain ⟨l, ct, sL, hrun, h5⟩ := mainSetup_puts_o0
  rw [← tick_mainSetup6 mainIdx_puts hf hty "todo" env hrun, h5]

/-- **Mutation**: an answer list without `argv`'s two answers (`initModule`'s 4 choices alone) is
not the counter at `@main`'s `argc` entry. -/
theorem initTicks_puts_ne : initTicks mPuts ≠ 6 := by rw [initTicks_puts]; decide

/-! ## Rule 6: `i32 main()` and the `hty` mutation -/

/-- `entry_f4.ll`: `@g = global i32 7`, `declare @putchar`, `declare @llvm.memset…`,
`define i32 @main()`. -/
def mMain0 : Module := ll_file% "fixtures/vtests/entry_f4.ll"

theorem mainIdx_main0 : Equiv.Whole.mainIdx mMain0 = some 0 := by decide +kernel

theorem main_main0 : ∃ fn, mMain0.funcs[0]? = some fn ∧ fn.ty = ⟨[], .int 32, false⟩ :=
  ⟨_, rfl, by decide +kernel⟩

/-- An actual run of `initModule` on `mMain0` from the empty memory at the zero oracle returns, with
LLVM2Lean's counter at `initTicks mMain0`. -/
theorem initModule_main0_o0 : ∃ l s1,
    (letI : Who := Who.main; (IR.initModule mMain0 : M Unit)).run o0 { mem := Mem.empty } =
      .ret l (.ok (), s1) ∧ HasTicks.tick s1 .int = initTicks mMain0 := by
  have h : (match (letI : Who := Who.main;
      (IR.initModule mMain0 : M Unit)).run o0 { mem := Mem.empty } with
      | .ret _ (.ok _, s) => decide (HasTicks.tick s .int = initTicks mMain0)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i l u s heq
    cases u
    exact ⟨l, s, heq, of_decide_eq_true h⟩
  · cases h

/-- **The `i32 main()` instance**: `tick_initModule6` at a real returning run; `initAns6 mMain0` has
exactly `initModule`'s choices (no `argv` answers). -/
theorem initAns6_main0 (env : Vellvm.Semantics.InterpretationStack.FusedS) :
    (Equiv.Whole.F6.initAns6 mMain0 env).length = initTicks mMain0 := by
  obtain ⟨fn, hf, hty⟩ := main_main0
  obtain ⟨l, s1, hrun, h⟩ := initModule_main0_o0
  rw [← tick_initModule6 mainIdx_main0 hf hty env hrun, h]

/-- `mPuts` with `main`'s type replaced by the parameterless one; everything else unchanged. -/
def mPutsNoArgs : Module :=
  { mPuts with funcs := mPuts.funcs.modify 0 fun fn => { fn with ty := ⟨[], .int 32, false⟩ } }

/-- **Mutation of `tick_mainSetup6`'s `hty`**: on `mPutsNoArgs`, `mainSetupL` still runs `argv`'s
set-up and leaves the counter at `6`, but `initAns6` (which reads `main`'s type) has `4` answers.
So the conclusion fails once `hty : fn.ty = argcTy` is dropped. -/
theorem mainSetup_noArgs_ne : ∃ l ct sL,
    (letI : Who := Who.main; (Sim.L.mainSetupL mPutsNoArgs 0 "todo" : M CallTarget)).run o0 St.init =
      .ret l (.ok ct, sL) ∧ HasTicks.tick sL .int = 6 ∧
    ∀ env : Vellvm.Semantics.InterpretationStack.FusedS,
      (Equiv.Whole.F6.initAns6 mPutsNoArgs env).length = 4 := by
  have h : (match (letI : Who := Who.main;
      (Sim.L.mainSetupL mPutsNoArgs 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret _ (.ok _, s) => decide (HasTicks.tick s .int = 6)
      | _ => false) = true := by decide +kernel
  have hlen : ∀ env : Vellvm.Semantics.InterpretationStack.FusedS,
      (Equiv.Whole.F6.initAns6 mPutsNoArgs env).length = 4 := by
    intro env
    rw [initAns6_length]
    decide +kernel
  split at h
  · rename_i l ct s heq
    exact ⟨l, ct, s, heq, of_decide_eq_true h, hlen⟩
  · cases h

/-- Rule 6, the `hty` mutation stated as the negated conclusion: at `mPutsNoArgs` (puts_add.ll with
`main : () -> i32`, so `tick_mainSetup6`'s `hty` fails while `hmi`/`hf` hold), `mainSetupL` returns
and its counter differs from `initAns6`'s length for every `env`. So `tick_mainSetup6` without `hty`
is false. Corollary of `mainSetup_noArgs_ne` (6 against 4). -/
theorem mainSetup_noArgs_tick_ne : ∃ l ct sL,
    (letI : Who := Who.main; (Sim.L.mainSetupL mPutsNoArgs 0 "todo" : M CallTarget)).run o0 St.init =
      .ret l (.ok ct, sL) ∧
    ∀ env : Vellvm.Semantics.InterpretationStack.FusedS,
      HasTicks.tick sL .int ≠ (Equiv.Whole.F6.initAns6 mPutsNoArgs env).length := by
  obtain ⟨l, ct, sL, hrun, h6, h4⟩ := mainSetup_noArgs_ne
  exact ⟨l, ct, sL, hrun, fun env => by rw [h6, h4 env]; decide⟩

/-- The mutation changes only `hty`: at `mPutsNoArgs`, `hmi` holds at
`f = 0`, `main` is `funcs[0]`, and its type is not `argcTy`. So `mainSetup_noArgs_tick_ne` is a
checked single-premise mutation of `tick_mainSetup6`. -/
theorem mainSetup_noArgs_only_hty : Equiv.Whole.mainIdx mPutsNoArgs = some 0 ∧
    ∃ fn, mPutsNoArgs.funcs[0]? = some fn ∧ fn.ty ≠ argcTy :=
  ⟨by decide +kernel, _, rfl, by decide +kernel⟩

end Equiv.Whole.F6OracleTick
