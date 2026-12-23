import Equiv.Whole.ArgvStrShape
import Equiv.Whole.ArgvStrBundles
import Equiv.Whole.ArgvStrSimExamples
import Equiv.Whole.ExamplesRunF4
import Equiv.Whole.MemPtrsEntryF6Examples

/-!
# Rule 6 for `ArgvStrShape` and the `ArgvStrBundles` discharges

Instances and mutations for
`ArgvStrShape.strShape_reach : StrShapeStmt` and the `<bundle>_of_facts` lemmas of
`ArgvStrBundles.lean`. The bundle instances are at the bundle level: a hand-built
configuration `xF` (an acting `@free` env frame over a memory whose block 1 is the string
block) with `StrLockFacts` built by hand, not through `lockex`.

Instances:
- `strLockFacts_xF`, then `allocStrHyp_xF` (`allocStrHyp_of_facts`), `freeStrHyp_xF`
  (`freeStrHyp_of_facts`, `0 < sb`) and `placeStr_memF` (`placeStr_of_placeAt`).
- `strShape_mainargs`: `StrShape` at every reached configuration of mainargs.ll's "todo" run
  (`shapeMS_reach` + `strShape_of_shapeMS`).
- `strShape_putscall_act`: a reached acting `@puts` env frame (putscall.ll, step 3) with
  `StrShape`, so `envDecl` is exercised at a non-start frame.

Mutations:
- `not_freeStrHyp_xF_zero`: at `sb = 0`, `StrLockV` holds and `FreeStrHyp` fails.
- `not_placeStr_memLow`: a string block below `c + size`; `PlaceAt` holds, `PlaceStr` and
  `StrLow` fail.
- `not_strShape_exitcall`: exitcall.ll has `NoResume` but reaches an acting `@exit` frame,
  where `StrShape` fails (`DeclsBuiltin` is needed).
- `not_noResume_resM`: a module with `resume` refutes `NoResume`.
- `not_strShape_unwind`: an unwind result breaks `noUnwind`.
- `not_strShape_callback`: a result reaching an acting env frame breaks `noCallback`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrShapeExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole (ReachL)
open Equiv.Whole.F6 (argvLow)

/-! ## Reached configurations, decided -/

/-- `n` continuing machine steps. -/
def stepN (m : Module) (o : Orc) : Nat → MCfg → Option MCfg
  | 0, x => some x
  | n + 1, x => match machineT {} m o x with
    | .ret _ (.inl x') => stepN m o n x'
    | _ => none

/-- The configuration `n` steps after the set-up. -/
def nthCfg (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (n : Nat) : Option MCfg :=
  (LibOkExact.startCfg m f args o).bind (stepN m o n)

theorem reachL_stepN {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} :
    ∀ n x y, ReachL m f args o x → stepN m o n x = some y → ReachL m f args o y := by
  intro n
  induction n with
  | zero => intro x y hx h; cases h; exact hx
  | succ n ih =>
    intro x y hx h
    unfold stepN at h
    split at h
    · exact ih _ _ (.step hx (by assumption)) h
    · cases h

theorem reachL_of_nthCfg {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {n : Nat}
    {x : MCfg} (h : nthCfg m f args o n = some x) : ReachL m f args o x := by
  unfold nthCfg at h
  cases h0 : LibOkExact.startCfg m f args o with
  | none => rw [h0] at h; cases h
  | some x0 =>
    rw [h0] at h
    exact reachL_stepN n x0 x (LibOkExact.reachL_start h0) h


/-! ## A hand-built `"todo"` configuration acting for `free` -/

/-- `declare void @free(ptr)`. -/
def freeDc : Decl := { name := "free", ty := ⟨[.ptr 0], .void, false⟩ }

/-- A module whose one declaration is `free`, with no definitions. -/
def freeMod : Module := { decls := #[freeDc] }

/-- An environment frame acting for `free(null)`. -/
def eFree : EnvFrame := { decl := 0, args := [.ptr (.val Ptr.null)] }

/-- A block record at address `a` (size 8, alive). -/
def metaAt (a : Nat) : BlockMeta :=
  { size := 8, align := 1, addr := BitVec.ofNat 64 a, kind := .global, live := .alive }

/-- The null block, the string block `1` at `argvLow`, the array block `2` above it. -/
def memF : Mem :=
  { blocks := #[BlockMeta.null, metaAt argvLow, metaAt (argvLow + 2 ^ 33)], contents := ∅,
    frames := [], mark := 0 }

/-- The configuration: `free(null)` acting, above the start frame. -/
def xF : MCfg := (.exec (.env eFree) rootStack, { St.init with mem := memF })

theorem argvLow_lt : argvLow < 2 ^ 64 := by decide

theorem meta_memF (b : BlockId) (k : BlockMeta) (h : memF.meta? b = some k) :
    (b = 0 ∧ k = BlockMeta.null) ∨ (b = 1 ∧ k = metaAt argvLow) ∨
      (b = 2 ∧ k = metaAt (argvLow + 2 ^ 33)) := by
  unfold Mem.meta? memF at h
  rcases b with _ | _ | _ | b
  · exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  · exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  · simp at h

theorem strLockL_xF : StrLockL freeMod 1 xF where
  regs :=
    { env := fun fr hfr => by simp [xF, cfgFrames, rootStack] at hfr
      callArgs := fun fr hfr => by simp [xF, cfgFrames, rootStack] at hfr
      envArgs := fun e he => by
        simp only [xF, cfgFrames, rootStack, List.mem_cons, CallFrame.env.injEq,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · refine ⟨fun v hv => ?_, fun v hv => by simp [eFree] at hv⟩
          simp only [eFree, List.mem_singleton] at hv
          subst hv
          exact .ptr _ (by simp [PPtrOff, Ptr.null, argvBlks])
        · exact ⟨fun v hv => by simp [EnvFrame.start] at hv,
            fun v hv => by simp [EnvFrame.start] at hv⟩
      target := fun c st hx => by simp [xF] at hx
      ret := fun r st hx => by simp [xF] at hx }
  mem :=
    { frag := fun b o _ => by
        simp [xF, memF, Mem.byteAt, ByteOff, Byte.poison]
      notEscaped := fun b _ k hk => by
        rcases meta_memF b k hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl }
  low :=
    { sbAddr := ⟨metaAt argvLow, rfl, by simp [metaAt, Nat.mod_eq_of_lt argvLow_lt]⟩
      below := fun b k hb hk _ => by
        rcases meta_memF b k hk with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
        · simp [BlockMeta.null]
        · simp [argvBlks] at hb
        · simp [argvBlks] at hb }
  addrs := by simp [StrAddrs, xF, St.init]
  stack := fun fr hfr => by simp [xF, memF] at hfr

theorem strLockV_xF (o : Orc) (sb : BlockId) : StrLockV freeMod o sb xF where
  acc :=
    { inst := fun fr st i hx => by simp [xF] at hx
      env := fun e st dc hx _ _ _ v hv => by
        simp only [xF, MState.exec.injEq, CallFrame.env.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        simp only [eFree, List.head?_cons, Option.some.injEq] at hv
        exact Or.inr (Or.inl hv.symm) }
  place :=
    { alloca := fun fr st t cw count al sd hx => by simp [xF] at hx
      malloc := fun e st dc k hx _ _ hdc hn => by
        simp only [xF, MState.exec.injEq, CallFrame.env.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        simp only [freeMod, eFree] at hdc
        cases hdc
        simp [freeDc] at hn }

theorem strShape_xF : StrShape freeMod xF where
  envDecl e st hx _ := by
    simp only [xF, MState.exec.injEq, CallFrame.env.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    exact ⟨freeDc, rfl, by simp [freeDc]⟩
  noUnwind r fr st hx := by simp [xF] at hx
  noCallback v e st hx := by simp [xF] at hx

/-- **The lock facts at a hand-built configuration** acting for `free(null)`, string block `1`. -/
theorem strLockFacts_xF (o : Orc) : StrLockFacts freeMod o 1 xF :=
  ⟨strLockL_xF, strLockV_xF o 1, strShape_xF⟩


/-! ## Bundles at `xF` -/

/-- `freeMod` has no definitions, so no `alloca`. -/
theorem allocaPlainM_freeMod : AllocaPlainM freeMod := by
  intro f fn _ _ _ _ _ _ _ _ hf
  simp [freeMod] at hf

/-- **Instance**: `.alloc`'s bundle at `xF`, from the hand-built facts. -/
theorem allocStrHyp_xF (o : Orc) : AllocStrHyp freeMod 1 o xF :=
  allocStrHyp_of_facts allocaPlainM_freeMod (by decide) (strLockFacts_xF o)

/-- **Instance**: `free`'s field at `xF` (`free(null)`, block `0 ≠ 1`). -/
theorem freeStrHyp_xF (o : Orc) : FreeStrHyp freeMod 1 xF :=
  freeStrHyp_of_facts (by decide) (strLockFacts_xF o)

/-- **Mutation** (`freeStrHyp_of_facts`'s `0 < sb`): at `sb = 0` the Vellvm half still holds at
`xF` (F3 `acc.env` admits null), but `free(null)` frees block `0 = sb`, so `FreeStrHyp` fails. -/
theorem not_freeStrHyp_xF_zero (o : Orc) :
    StrLockV freeMod o 0 xF ∧ ¬ FreeStrHyp freeMod 0 xF := by
  refine ⟨strLockV_xF o 0, fun h => ?_⟩
  have := h eFree rootStack freeDc rfl rfl rfl rfl (.val Ptr.null) rfl
  exact this rfl

/-! ## `placeStr_of_placeAt` -/

/-- **Instance**: F4's placement of 8 bytes at `4096` in `memF` is `PlaceStr` at `sb = 1`. -/
theorem placeStr_memF : PlaceStr 1 memF 8 1 4096 :=
  placeStr_of_placeAt strLockL_xF.low (by unfold PlaceAt; decide +kernel)

/-- `memF` with the string block at address `64` (F5's `sbAddr` broken). -/
def memLow : Mem :=
  { blocks := #[BlockMeta.null, metaAt 64, metaAt (argvLow + 2 ^ 33)], contents := ∅,
    frames := [], mark := 0 }

/-- **Mutation** (`placeStr_of_placeAt`'s `StrLow`): with `sb` at `64`, F4's placement at `4096`
holds but is not `PlaceStr`: it is not clear of `sb` (`SbClear`), and `StrLow` fails. -/
theorem not_placeStr_memLow :
    PlaceAt memLow 8 1 4096 ∧ ¬ PlaceStr 1 memLow 8 1 4096 ∧ ¬ StrLow 1 memLow := by
  refine ⟨by unfold PlaceAt; decide +kernel, fun h => ?_, fun h => ?_⟩
  · have := h.2 (metaAt 64) rfl
    simp [metaAt] at this
  · obtain ⟨k, hk, ha⟩ := h.sbAddr
    cases hk
    change (metaAt 64).addr.toNat = argvLow at ha
    simp [metaAt, argvLow] at ha


/-! ## F8 (`StrShape`) at reached configurations -/

/-- An acting environment frame (`exit = none`) whose declaration satisfies `P`. -/
def envActB (m : Module) (P : Decl → Bool) : Option MCfg → Bool
  | some (.exec (.env e) _, _) =>
    e.exit.isNone && match m.decls[e.decl]? with
      | some dc => P dc
      | none => false
  | _ => false

theorem of_envActB {m : Module} {P : Decl → Bool} {ox : Option MCfg} (h : envActB m P ox = true) :
    ∃ x e st dc, ox = some x ∧ x.1 = .exec (.env e) st ∧ e.exit = none ∧
      m.decls[e.decl]? = some dc ∧ P dc = true := by
  unfold envActB at h
  split at h
  · rename_i e st s
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨he, hd⟩ := h
    split at hd
    · rename_i dc hdc
      exact ⟨_, e, st, dc, rfl, rfl, he, hdc, hd⟩
    · cases hd
  · cases h

/-- No `resume`, as a Boolean. -/
def noResumeB (m : Module) : Bool :=
  m.funcs.all fun fn => fn.blocks.all fun b => match b.term with
    | .resume _ => false
    | _ => true

theorem noResume_of_B {m : Module} (h : noResumeB m = true) : NoResume m := by
  intro f fn l b hf hb e he
  unfold noResumeB at h
  rw [Array.all_eq_true] at h
  obtain ⟨hfl, hfe⟩ := Array.getElem?_eq_some_iff.mp hf
  have h1 := h f hfl
  rw [hfe, Array.all_eq_true] at h1
  obtain ⟨hbl, hbe⟩ := Array.getElem?_eq_some_iff.mp hb
  have h2 := h1 l hbl
  rw [hbe, he] at h2
  cases h2

theorem resume_of_not_B {m : Module} (h : noResumeB m = false) : ¬ NoResume m := by
  intro hn
  have : noResumeB m = true := by
    unfold noResumeB
    rw [Array.all_eq_true]
    intro f hfl
    rw [Array.all_eq_true]
    intro l hbl
    split
    · rename_i e he
      exact absurd he (hn f _ l _ (Array.getElem?_eq_getElem hfl) (Array.getElem?_eq_getElem hbl) e)
    · rfl
  rw [this] at h
  cases h

open Equiv.Whole.ExamplesRunF4 (s0_fidelity_putscallP s0_fidelity_putscallM corrP_s0_fidelity_putscall)
open Equiv.Whole.ExamplesRunF1 (mainargsP mainargsM corrP_mainargs)
open Equiv.Whole.GlueF6Full (argcArgsL)

theorem inF6_putscall : Equiv.Fragment.InF6 s0_fidelity_putscallP := by decide +kernel

/-- **Instance**: F8 at every configuration of `mainargs.ll`'s `"todo"` run at `oM`, from
`shapeMS_reach` with `CorrP` and `InF6` (no `RunHypF6` needed). -/
theorem strShape_mainargs : ∀ x, ReachL mainargsM 0 (argcArgsL "todo") oM x → StrShape mainargsM x :=
  fun _ hx =>
    have hd := declsBuiltin_of_ctx Equiv.Whole.MemPtrsEntryF6Examples.inF6_mainargs corrP_mainargs
    strShape_of_shapeMS hd (shapeMS_reach (noResume_of_corrP corrP_mainargs) hd hx)

set_option maxRecDepth 100000 in
theorem putscall_act : envActB s0_fidelity_putscallM (fun dc => dc.name == "puts")
    (nthCfg s0_fidelity_putscallM 0 (pure []) oM 3) = true := by decide +kernel

/-- **Instance, non-vacuous**: `putscall.ll` reaches an environment frame acting for `@puts`
(`exit = none`), where F8's `envDecl` is exercised, and `StrShape` holds there. -/
theorem strShape_putscall_act : ∃ x e st dc, ReachL s0_fidelity_putscallM 0 (pure []) oM x ∧
    x.1 = .exec (.env e) st ∧ e.exit = none ∧ s0_fidelity_putscallM.decls[e.decl]? = some dc ∧
    dc.name = "puts" ∧ StrShape s0_fidelity_putscallM x := by
  obtain ⟨x, e, st, dc, hx, h1, h2, h3, h4⟩ := of_envActB putscall_act
  have hr := reachL_of_nthCfg hx
  have hd := declsBuiltin_of_ctx inF6_putscall corrP_s0_fidelity_putscall
  exact ⟨x, e, st, dc, hr, h1, h2, h3, by simpa using h4,
    strShape_of_shapeMS hd (shapeMS_reach (noResume_of_corrP corrP_s0_fidelity_putscall) hd hr)⟩

/-- `stage0/fidelity/exitcall.ll`: `declare void @exit(i32)`; `@main` calls `exit(3)`. Not F6
(`@exit` is not one of the four built-ins). -/
def exitM : Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/exitcall.ll"

set_option maxRecDepth 100000 in
theorem exitcall_act : envActB exitM (fun dc => dc.name == "exit")
    (nthCfg exitM 0 (pure []) oM 3) = true := by decide +kernel

theorem noResume_exitM : NoResume exitM := noResume_of_B (by decide +kernel)

/-- **Mutation** (`envDecl`, and `DeclsBuiltin` in `shapeMS_reach`/`strShape_of_shapeMS`):
`exitcall.ll` has no `resume` but reaches an environment frame acting for `@exit`, where
`StrShape` fails. So `strShape_reach`'s `InF6` (through `DeclsBuiltin`) is load-bearing. -/
theorem not_strShape_exitcall : NoResume exitM ∧ ∃ x, ReachL exitM 0 (pure []) oM x ∧
    ¬ StrShape exitM x := by
  obtain ⟨x, e, st, dc, hx, h1, h2, h3, h4⟩ := of_envActB exitcall_act
  refine ⟨noResume_exitM, x, reachL_of_nthCfg hx, fun h => ?_⟩
  obtain ⟨dc', hdc', hn⟩ := h.envDecl e st h1 h2
  rw [h3] at hdc'
  cases hdc'
  simp only [beq_iff_eq] at h4
  rw [h4] at hn
  simp at hn

/-- A module whose function ends in `resume` (personality `__gxx_personality_v0`). -/
def resM : Module := ll_text% "declare i32 @__gxx_personality_v0(...)
define void @f() personality ptr @__gxx_personality_v0 {
  resume { ptr, i32 } zeroinitializer
}
define i32 @main() {
  call void @f()
  ret i32 0
}"

/-- **Mutation** (`NoResume`, the premise `noResume_of_corrP` gives): a module with a `resume`
terminator refutes it. -/
theorem not_noResume_resM : ¬ NoResume resM := resume_of_not_B (by decide +kernel)

/-- **Mutation** (`noUnwind`): a frame result that unwinds into a suspended frame fails F8 and
`ShapeMS`, in any module. -/
theorem not_strShape_unwind (m : Module) (v : Val) (fr : CallFrame) (st : List CallFrame) (s : St) :
    ¬ StrShape m (.ret (.unwind v) (fr :: st), s) ∧ ¬ ShapeMS m (.ret (.unwind v) (fr :: st)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw⟩ := h.noUnwind _ fr st rfl
    cases hw
  · obtain ⟨⟨w, hw⟩, -⟩ := h
    cases hw

/-- **Mutation** (`noCallback`, and why `ShapeSusp` asks `exit ≠ none`): a result returning into a
suspended environment frame that is not in exit processing fails F8 and `ShapeMS`. The start frame
(`exit = some .main`) is the suspended environment frame `ShapeMS` admits. -/
theorem not_strShape_callback (m : Module) (v : Val) (e : EnvFrame) (he : e.exit = none)
    (st : List CallFrame) (s : St) :
    ¬ StrShape m (.ret (.ret v) (.env e :: st), s) ∧ ¬ ShapeMS m (.ret (.ret v) (.env e :: st)) ∧
      ShapeMS m (.ret (.ret v) rootStack) := by
  refine ⟨fun h => h.noCallback v e st rfl he, fun h => h.2 (.env e) List.mem_cons_self he, ?_⟩
  refine ⟨⟨v, rfl⟩, fun fr hfr => ?_⟩
  simp only [rootStack, List.mem_singleton] at hfr
  subst hfr
  simp [ShapeSusp, EnvFrame.start]

end Equiv.Whole.ArgvStrShapeExamples
