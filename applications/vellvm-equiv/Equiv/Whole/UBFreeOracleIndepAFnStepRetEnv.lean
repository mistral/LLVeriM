import Equiv.Whole.UBFreeOracleIndepAFnStepRetPlaced
import Equiv.Corr.FragmentF4
import LLVM2Lean.IR.Sound.Main
import LLVM2Lean.IR.Sound.Run
import LLVM2Lean.IR.CallKept.Keeps

/-!
# Oracle independence (A): the frame steps at the setting's modules

`UBFreeOracleIndepAFnStepRetPlaced` (`UBFreeOracleIndepAFnStepRetPlaced.placedReach_of`) proves
`PlacedReachStmt` from `FrameStepsSettingStmt`: the five primitive frame steps `FrameStepsW {} m`
(the vendored `FrameOk`/`Susp` triples of `Sound/Main.lean:22` as `KT`s, ok results only) at every
module of `invOwn4_stmt`'s setting (`InSetting`). This file proves it,
`frameSteps_setting : FrameStepsSettingStmt`.

- `init`, `fnStep`, `fnResume`, `envResume` are the vendored triples, from `m.wf = .ok ()`
  (`wf_of_setting`), weakened by `ST.toKT` (CallKept/Main.lean:86).
- `envStep` is `envStepOk_builtin`, the built-in half of the vendored `envStepOk`
  (`Sound/EnvStep.lean:340-411`) as a `KT`. An F4 module's declarations are all built-ins
  (`DeclsBuiltin`, derived inside `InSetting` by `declsBuiltin_of_corr`, not assumed), so `envStep`
  never reaches the C++ runtime (`Eh.exec`) or the unknown-external step `EnvFrame.step`. The
  built-in branch needs `LibcExecOkW` (the vendored leaf `LibcExecOk`, Sound/EnvStep.lean:31, as a
  `KT`) only at those built-ins: `libcExecOk_of_declsBuiltin` proves it for `malloc`, `free`, `puts`,
  `putchar` (`st_heapAlloc`, `st_freeChecked`, `st_cStr`, `st_outEnd`, `st_writeOrFail`,
  `kt_errnoSet`, `st_natArg`).

**Why `KT`.** A failing
`malloc`/`puts`/`putchar` stores `errno` (`Libc.errnoSet`, IR/Sem/Libc/Base.lean:394-402, through
`Libc.errnoStore`, :366-377), with `Mem.initGlobal` at `addrs.errno` (IR/Memory/Mem.lean:1899-1905),
which is `illFormed` at a missing block. `Inv` says nothing of `addrs.errno`, so the vendored
`LibcExecOk` (and `FrameSteps.envStep`) is false at these modules. When the store returns, it kept the
frames (`KeepsSizes.initGlobal`, Sound/Run.lean:72): `kt_errnoStore`.

**Not used, and still open in LLVM2Lean:** the vendored `EnvActOk` (the frame step
`EnvFrame.step` of an unknown external function). It quantifies over every declaration, built-ins
included, so it is not vacuous at an F4 module; `frameSteps` (`Sound/Main.lean`) would ask for it.
`envStepOk_builtin` avoids it, so F4 does not depend on it.

Rule 6: `frameSteps_global` (instance: `putsglobal.ll`, a module of the setting) and
`not_declsBuiltin_ax` (mutation: `atexit_handler.ll` declares `__cxa_atexit`, outside
`DeclsBuiltin`, so `envStepOk_builtin` does not apply; its env frame takes the C++-runtime branch
`Eh.exec`, through `Eh.Fn.ofDecl?`, not `EnvFrame.step`).
-/

namespace Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Sound Equiv.Whole Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAFnStepRet
open Equiv.Whole.UBFreeOracleIndepAFnStepRetPlaced (FrameStepsSettingStmt FrameStepsW)
open LLVM2Lean.IR.CallKept (KT ST.toKT)

/-! ## The interface -/

/-! `FrameStepsSettingStmt` is `UBFreeOracleIndepAFnStepRetPlaced`'s
`UBFreeOracleIndepAFnStepRetPlaced.FrameStepsSettingStmt` (`FrameStepsW {} m` at every module of
`InSetting`, as the main thread), used here as it stands. -/

/-! ## Reading a C string raises no `illFormed` -/

section
variable {mm : LLVM2Lean.IR.Mem}

theorem readCStr_go_noIll (q : Ptr) (left : Nat) :
    ∀ (fuel i : Nat) (acc : Array UInt8), NoIll (LLVM2Lean.IR.Mem.readCStr.go mm q left fuel i acc)
  | 0, _, _ => by unfold LLVM2Lean.IR.Mem.readCStr.go; exact NoIll.ub _
  | fuel + 1, i, acc => by
    unfold LLVM2Lean.IR.Mem.readCStr.go
    split
    · exact NoIll.ok _
    refine NoIll.bind (Mem.loadU_noIll _ _ _) fun v _ => ?_
    split
    · split
      · exact NoIll.ok _
      · exact readCStr_go_noIll q left fuel _ _
    · split <;> exact NoIll.ub _

theorem readCStr_noIll (p : PPtr) (max : Option Nat) : NoIll (mm.readCStr p max) := by
  unfold LLVM2Lean.IR.Mem.readCStr
  refine NoIll.bind (Mem.deref_noIll _ _ _) fun q _ => ?_
  split
  · exact NoIll.bind (NoIll.ub _) fun _ h => by cases h
  refine NoIll.bind (Mem.check_noIll _ _ _ _) fun k _ => ?_
  split
  · exact NoIll.bind (NoIll.ub _) fun _ h => by cases h
  exact readCStr_go_noIll _ _ _ _ _

end

/-! ## The built-ins' pieces keep `Inv` -/

variable {m : Module} {n : Nat}

section
variable [Who]

theorem st_natArg (w : Nat) (x : PVal w) : ST (Inv m n) (Libc.natArg w (.int w x) : M Nat) (fun _ s => Inv m n s) := by
  unfold Libc.natArg
  simp only [Val.asInt_int, pure_bind]
  split
  · exact IR.Sound.ST.pure _ fun _ h => h
  · exact IR.Sound.ST.ub _

/-- `errno`'s store (`Libc.errnoStore`, IR/Sem/Libc/Base.lean:366-377) keeps `Inv` at the runs that
return: its `initGlobal` (IR/Memory/Mem.lean:1899-1905) keeps the frames when it succeeds
(`KeepsSizes.initGlobal`, Sound/Run.lean:72). It may be `illFormed` (a missing `errno` block),
which `KT` allows. -/
theorem kt_errnoStore (code : Option Nat) :
    KT (Inv m n) (Libc.errnoStore code : M Unit) (fun _ s => Inv m n s) := by
  unfold Libc.errnoStore
  simp only [checkForeign_mem, pure_bind, access_mem, memAccess_initGlobal]
  refine (ST.toKT ST.get).bind fun a => ?_
  split
  · rename_i p _
    refine KT.bind (R := fun _ s => Inv m n s) ?_ fun v => ?_
    · split
      · exact KT.pure _ fun _ h => h.2
      · exact (ST.toKT (ST.chooseEnv.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.2.bump _)).bind fun _ =>
          KT.pure _ fun _ h => h
    have hw : KT (Inv m n) (IR.memWrite fun x => x.initGlobal p.blk (Ty.int 32)
        (Val.int 32 (PVal.val (BitVec.ofNat 32 v)))) (fun _ s => Inv m n s) :=
      KT.memWrite fun s hs mm h => hs.setMem (by rw [(KeepsSizes.initGlobal h).2, hs.frames])
    split
    · split
      · exact KT.ub_bind _
      · exact (KT.modify fun s hs => hs.setActs _).bind fun _ => hw
    · exact hw
  · exact KT.pure _ fun _ h => h.2

/-- `errno` set on a failure path (`Libc.errnoSet`, IR/Sem/Libc/Base.lean:394-402) keeps `Inv` at the
runs that return (`kt_errnoStore`). -/
theorem kt_errnoSet (e : EnvFrame) (dc : Decl) (b : Bool) (code : Option Nat) :
    KT (Inv m n) (Libc.errnoSet e dc b code : M Unit) (fun _ s => Inv m n s) := by
  unfold Libc.errnoSet
  refine (ST.toKT (ST.get.post fun _ _ h => h.2)).bind fun _ => ?_
  dsimp only
  split <;> split
  all_goals first
    | exact KT.ub_bind _
    | exact kt_errnoStore _
    | exact KT.pure _ fun _ h => h

theorem st_heapAlloc (cfg : SemCfg) (fam : Fam) (k : Nat) :
    ST (Inv m n) (Libc.heapAlloc cfg fam k : M Val) (fun v s => v.hasTy .ptr = true ∧ Inv m n s) := by
  unfold Libc.heapAlloc Libc.allocOk Libc.allocSucceeds Libc.heapFits
  simp only [access_mem, memAccess_malloc, memAccess_liveHeap, bind_assoc, pure_bind]
  refine (IR.Sound.ST.chooseInt.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun c => ?_
  refine IR.Sound.ST.bind (R := fun _ s => Inv m n s) ?_ fun ok => ?_
  · split
    · exact IR.Sound.ST.pure _ fun _ h => h
    · exact (IR.Sound.ST.memRead (f := fun mm => .ok (Libc.liveHeap mm)) (Q := fun _ s => Inv m n s)
        fun _ hs => hs).bind fun _ => IR.Sound.ST.pure _ fun _ h => h
  refine (IR.Sound.ST.chooseInt.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun c' => ?_
  refine (IR.Sound.ST.liftMem_inv (R := fun _ => True) (k := n) (fun _ _ => Mem.malloc_noIll _ _ _ _ _)
    fun s q mm hs h => ⟨trivial, by rw [Mem.malloc_frames h, hs.frames]⟩).bind fun p => ?_
  exact IR.Sound.ST.pure _ fun _ h => ⟨rfl, h.2⟩


theorem st_outEnd (e : EnvFrame) :
    ST (Inv m n) (Libc.outEnd? e : M (Option Libc.Res)) (fun r s => (∀ v, r ≠ some (.ret v)) ∧ Inv m n s) := by
  unfold Libc.outEnd?
  refine (IR.Sound.ST.chooseEnv.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun c => ?_
  split
  all_goals exact IR.Sound.ST.pure _ fun _ h => ⟨by simp, h⟩

theorem st_emitTo {P : St → Prop} (to : Libc.OutTo) (out : List UInt8) :
    ST P (Libc.emitTo to out : M Unit) (fun _ s => P s) := by
  unfold Libc.emitTo
  split
  · exact IR.Sound.ST.emit _
  · exact IR.Sound.ST.pure _ fun _ h => h

theorem st_writeOrFail (out : Array Char) (fd : Nat) :
    ST (Inv m n) (Libc.writeOrFail out fd : M (Except Nat Nat)) (fun _ s => Inv m n s) := by
  unfold Libc.writeOrFail Libc.write Libc.outTarget
  refine (IR.Sound.ST.chooseEnv.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun c => ?_
  refine IR.Sound.ST.bind (R := fun _ s => Inv m n s) ?_ fun to => ?_
  · split
    · exact (IR.Sound.ST.osReq _).bind fun _ => IR.Sound.ST.pure _ fun _ h => h
    · exact IR.Sound.ST.pure _ fun _ h => h
  split
  · refine IR.Sound.ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => IR.Sound.ST.pure _ fun _ h => h
    split
    · exact IR.Sound.ST.pure _ fun _ h => h
    · exact st_emitTo _ _
  · exact (st_emitTo _ _).bind fun _ => IR.Sound.ST.pure _ fun _ h => h

theorem st_cStr (p : PPtr) :
    ST (Inv m n) (Libc.cStr p : M (List UInt8)) (fun _ s => Inv m n s) := by
  unfold Libc.cStr
  simp only [access_mem, memAccess_readCStr]
  refine (IR.Sound.ST.memRead_inv (R := fun _ => True) (fun _ _ => readCStr_noIll _ _) fun _ _ _ _ => trivial).bind fun bs => ?_
  refine ((IR.Sound.ST.checkEffect _ _ _ _).pre fun _ h => h.2).bind fun ur => ?_
  exact (IR.Sound.ST.memRead_inv (R := fun _ => True) (fun _ _ => readCStr_noIll _ _)
    fun _ _ _ _ => trivial).post fun _ _ h => h.2


/-- A walk over a program that only reads the state, or ends in UB/`unsupported`. -/
local macro "stw" : tactic => `(tactic| (repeat' (first
  | exact IR.Sound.ST.pure _ fun _ h => h
  | exact IR.Sound.ST.ub _
  | exact IR.Sound.ST.unsupported _
  | exact IR.Sound.ST.ub_bind _
  | exact IR.Sound.ST.unsupported_bind _
  | refine (IR.Sound.ST.get.post fun _ _ h => h.2).bind fun _ => ?_
  | refine (IR.Sound.ST.checkFree _ _ _).bind fun _ => ?_
  | refine (IR.Sound.ST.fixedOf _).bind fun _ => ?_
  | refine (IR.Sound.ST.liveOf _).bind fun _ => ?_
  | refine (IR.Sound.ST.fixedR _).bind fun _ => ?_
  | refine (IR.Sound.ST.resolveP _ _ _).bind fun _ => ?_
  | split)))

theorem st_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (size : Option Nat) (frees noreturn : Bool) :
    ST (Inv m n) (Libc.freeGuard dc pa p fam size frees noreturn : M (Option String))
      (fun _ s => Inv m n s) := by
  unfold Libc.freeGuard
  dsimp only
  stw

theorem st_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (noreturn : Bool) :
    ST (Inv m n) (Libc.freeChecked dc fam p noreturn : M Unit) (fun _ s => Inv m n s) := by
  unfold Libc.freeChecked
  simp only [access_mem, memAccess_free]
  refine (IR.Sound.ST.resolveP _ _ _).bind fun p => ?_
  refine (IR.Sound.ST.fixedR _).bind fun _ => ?_
  refine (st_freeGuard _ _ _ _ _ _ _).bind fun why => ?_
  refine (IR.Sound.ST.memWrite_inv (fun _ _ => Mem.free_noIll _ _) fun s mm hs h => by
    rw [Mem.free_frames h, hs.frames]).bind fun _ => ?_
  refine IR.Sound.ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ?_
  · split
    · split
      · refine IR.Sound.ST.get.bind fun _ => ?_
        split
        · exact IR.Sound.ST.throw trivial
        · exact IR.Sound.ST.pure _ fun _ h => h.2
      · exact IR.Sound.ST.pure _ fun _ h => h
    · exact IR.Sound.ST.pure _ fun _ h => h
  · refine IR.Sound.ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => IR.Sound.ST.pure _ fun _ h => h
    split
    · exact IR.Sound.ST.ub _
    · exact IR.Sound.ST.pure _ fun _ h => h

/-- `withLimits` (IR/Sem/Env.lean:77-83) around a `KT`: the vendored `ST.withLimits`
(Sound/EnvStep.lean:182) with every outcome allowed. -/
theorem kt_withLimits {α : Type} (e : EnvFrame) {x : M α} {R : α → Prop} {stays : α → Bool}
    (hx : KT (Inv m n) x (fun a s => R a ∧ Inv m n s)) :
    KT (Inv m n) (IR.withLimits e x stays) (fun a s => R a ∧ Inv m n s) := by
  unfold IR.withLimits
  refine (ST.toKT ST.actMark).bind fun _ => ?_
  refine (KT.modify (Q := fun _ s => Inv m n s) fun s hs => hs.setActs _).bind fun _ => ?_
  refine hx.bind fun a => ?_
  refine KT.intro fun s ⟨ha, hs⟩ => ?_
  exact (ST.toKT ((ST.exitLimits (stays a)).pre fun _ h => h ▸ hs)).bind fun _ =>
    KT.pure _ fun _ h => ⟨ha, h⟩

/-- **The built-in library functions, ok results only**: the vendored `LibcExecOk`
(Sound/EnvStep.lean:31) as a `KT` (every outcome allowed). `LibcExecOk` itself fails at
`malloc`/`puts`/`putchar` (a failure path's `errnoStore`, `kt_errnoStore`). -/
def LibcExecOkW (cfg : SemCfg) (m : Module) : Prop :=
  ∀ (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (args : List Val) (n : Nat),
    m.decls[e.decl]? = some dc → dc.builtin? = some f →
    Val.haveTys (args.take dc.ty.params.length) dc.ty.params = true →
    (dc.ty.varargs = true ∨ args.length = dc.ty.params.length) →
    Val.haveTys args e.argTys = true →
    KT (Inv m n) (Libc.exec cfg m f e dc args)
      (fun r s => (∀ v, r = .ret v → v.hasTy dc.ty.ret = true) ∧ Inv m n s)

theorem libcExecOk_of_declsBuiltin (cfg : SemCfg) (hD : Equiv.Corr.DeclsBuiltin m) :
    LibcExecOkW cfg m := by
  intro f e dc args k hdc hb hty hlen _
  obtain ⟨f', hb', hf'⟩ := hD _ _ hdc
  rw [hb] at hb'; cases hb'
  have ht := Equiv.Corr.ty_of_builtin hb
  rw [ht] at hty hlen ⊢
  rcases hf' with rfl | rfl | rfl | rfl
  all_goals
    simp only [Libc.Fn.ty] at hty hlen ⊢
    have hl : args.length = 1 := by simpa using hlen
    rw [List.take_of_length_le (by simp [hl])] at hty
    obtain ⟨a, rfl, ha⟩ := args_one hty
  · obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
    unfold Libc.exec Libc.execAlloc
    refine (ST.toKT (st_natArg _ _)).bind fun _ => ?_
    refine (ST.toKT (st_heapAlloc _ _ _)).bind fun r => ?_
    refine KT.intro fun s₀ ⟨hr, hs₀⟩ => ?_
    refine ((kt_errnoSet _ _ _ _).conseq (fun _ h => h ▸ hs₀) fun _ _ h => h).bind fun _ =>
      KT.pure _ fun _ h => ⟨fun v hv => by cases hv; exact hr, h⟩
  · unfold Libc.exec Libc.execAlloc
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp ha
    simp only [Val.asPtr, pure_bind]
    refine (ST.toKT (st_freeChecked _ _ _ _)).bind fun _ =>
      KT.pure _ fun _ h => ⟨fun v hv => by cases hv; rfl, h⟩
  · unfold Libc.exec Libc.execStdio
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp ha
    dsimp only
    refine (ST.toKT (IR.Sound.ST.liftExcept (r := Libc.ptrVal (.ptr q))
      (Q := fun p s => p = q ∧ Inv m k s) fun _ h => ⟨rfl, h⟩)).bind fun _ => ?_
    refine (ST.toKT ((st_cStr _).pre fun _ h => h.2)).bind fun bs => ?_
    refine (ST.toKT (st_outEnd _)).bind fun r => ?_
    split
    · exact KT.pure _ fun _ ⟨hr, h⟩ => ⟨fun v hv => (hr v (by rw [hv])).elim, h⟩
    refine (ST.toKT ((st_writeOrFail _ _).pre fun _ h => h.2)).bind fun w => ?_
    split
    · exact KT.pure _ fun _ h => ⟨fun v hv => by cases hv; rfl, h⟩
    · exact (kt_errnoSet _ _ _ _).bind fun _ => KT.pure _ fun _ h => ⟨fun v hv => by cases hv; rfl, h⟩
  · unfold Libc.exec Libc.execStdio
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
    dsimp only
    refine (ST.toKT (st_natArg _ _)).bind fun _ => ?_
    refine (ST.toKT (st_outEnd _)).bind fun r => ?_
    split
    · exact KT.pure _ fun _ ⟨hr, h⟩ => ⟨fun v hv => (hr v (by rw [hv])).elim, h⟩
    refine (ST.toKT ((st_writeOrFail _ _).pre fun _ h => h.2)).bind fun w => ?_
    split
    · exact KT.pure _ fun _ h => ⟨fun v hv => by cases hv; rfl, h⟩
    · exact (kt_errnoSet _ _ _ _).bind fun _ => KT.pure _ fun _ h => ⟨fun v hv => by cases hv; rfl, h⟩

/-- **The environment step at a module of built-ins, ok results only**: the built-in half of the
vendored `envStepOk` (Sound/EnvStep.lean:340-411) as a `KT`, the `FrameStepsW.envStep` field. -/
theorem envStepOk_builtin {cfg : SemCfg} (hm : m.wf = .ok ()) (hD : Equiv.Corr.DeclsBuiltin m) :
    ∀ g c e, KT (FrameOk m g c (.env e)) (IR.envStep cfg m e) (StepOk m g c) := by
  have hL := libcExecOk_of_declsBuiltin cfg hD
  intro g c e
  refine KT.intro fun s₀ ⟨⟨hc, hns, hargs⟩, hs₀⟩ => ?_
  obtain ⟨dc, hdc, h1, h2, h3⟩ := hargs
  have hret : ∀ v, v.hasTy dc.ty.ret = true → c.RetOk m (.ret v) := fun v hv t ht => by
    rw [hc] at ht; simp [Code.ty?, hdc] at ht; subst ht; exact hv
  unfold IR.envStep
  split
  · rename_i how hhow
    exact ST.toKT ((IR.Sound.ST.exitStep hc hns ⟨dc, hdc, h1, h2, h3⟩ hhow).pre fun s h => h ▸ hs₀)
  rename_i hnone
  have hexit : e.exit = none := by
    cases h : e.exit with
    | none => rfl
    | some how => exact absurd h (hnone how)
  rw [Module.decl?_eq hdc, pure_bind]
  dsimp only
  split
  · rename_i f hf
    split
    · -- A call that never returns steps silently.
      exact KT.pure _ fun s h => ⟨⟨hc, hns, ⟨dc, hdc, h1, h2, h3⟩⟩, h ▸ hs₀⟩
    refine (ST.toKT ((IR.Sound.ST.prelude hm f hdc h1 h3).pre fun s h => h ▸ hs₀)).bind fun args => ?_
    refine KT.intro fun s₁ ⟨ha1, ha2, ha3, hs₁⟩ => ?_
    split
    · -- The module replaces what the default form calls or may be handed: the deallocation's
      -- decided UB (`nofree`, the activations' rules, `noreturn`), then `unsupported`.
      repeat' (first
        | exact KT.ub_bind _
        | exact KT.unsupported_bind _
        | exact KT.ub _
        | exact KT.unsupported _
        | refine (ST.toKT (IR.Sound.ST.checkFree (P := fun s => s = s₁) _ _ _)).bind fun _ => ?_
        | split)
    have hlen : dc.ty.varargs = true ∨ args.length = dc.ty.params.length := by
      rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [ha2, h])
    refine (ST.toKT (IR.Sound.ST.get (P := fun s => s = s₁))).bind fun st => ?_
    refine ((kt_withLimits e (hL f e dc args g hdc hf ha1 hlen ha3)).conseq
      (P' := fun s => st = s ∧ s = s₁) (fun s h => h.2 ▸ hs₁) fun _ _ h => h).bind
      fun r => KT.intro fun s₂ ⟨hr, hs₂⟩ => ?_
    -- The call's `unsupported` answers (`Libc.pending`), raised after its decided UB.
    cases r with
    | ret v =>
      refine (ST.toKT ((IR.Sound.ST.builtinResult e dc args (hr v rfl)).pre fun s h => h ▸ hs₂)).bind
        fun v' => ?_
      try dsimp only
      split
      · exact KT.unsupported_bind _
      · simp only [pure_bind]
        exact KT.pure _ fun s ⟨hv', h⟩ => ⟨h, hret v' hv'⟩
    | exit st' =>
      try dsimp only
      split
      · exact KT.unsupported_bind _
      · simp only [pure_bind]
        exact ST.toKT ((IR.Sound.ST.beginExit hc ⟨dc, hdc, h1, h2, h3⟩ st').pre fun s h => h ▸ hs₂)
    | trap =>
      try dsimp only
      split
      · exact KT.unsupported_bind _
      · simp only [pure_bind]
        exact KT.throw _
    | hang =>
      try dsimp only
      split
      · exact KT.unsupported_bind _
      · simp only [pure_bind]
        exact KT.pure _ fun s h => ⟨⟨hc, hns, ⟨dc, hdc, h1, h2, h3⟩⟩, h ▸ hs₂⟩
    | next c' =>
      -- fd07 `Libc.Res.next` (Sound/EnvStep.lean:406-411): the frame continues.
      try dsimp only
      split
      · exact KT.unsupported_bind _
      · simp only [pure_bind]
        exact KT.pure _ fun s h => ⟨⟨hc, hns, ⟨dc, hdc, h1, h2, h3⟩⟩, h ▸ hs₂⟩
  rename_i hnb
  exfalso
  obtain ⟨f, hb, -⟩ := hD _ _ hdc
  exact hnb f hb

end

/-! ## The frame steps at the setting -/

/-- The setting's modules declare built-ins only (`DeclsBuiltin`). -/
theorem declsBuiltin_of_setting {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) : Equiv.Corr.DeclsBuiltin m := by
  obtain ⟨p, file, ⟨hp4, -, hc, -, -⟩, -, -⟩ := hC
  exact Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)

/-- **`FrameStepsSettingStmt`**: the vendored `FrameSteps` triples weakened to `KT`s (`ST.toKT`),
with `envStep` from `envStepOk_builtin`. Its `DeclsBuiltin` is not an extra hypothesis: it is derived from the setting,
`InSetting` → `UBFreeF4.Setting` → (`InF4`, `CorrP`) → `Equiv.Corr.declsBuiltin_of_corr`
(`declsBuiltin_of_setting`). -/
theorem frameSteps_setting : FrameStepsSettingStmt := fun _ _ _ _ hC =>
  letI : Who := Who.main
  { init := fun g c => ST.toKT (IR.Sound.ST.init (wf_of_setting hC) g c)
    fnStep := fun g c fr => ST.toKT
      (IR.Sound.ST.fnStep (wf_of_setting hC) constOk (intrinsicOk {}) (instOk constOk) ehOk g c fr)
    envStep := envStepOk_builtin (wf_of_setting hC) (declsBuiltin_of_setting hC)
    fnResume := fun g c fr c' r h => ST.toKT
      (IR.Sound.ST.fnResume (wf_of_setting hC) constOk ehOk g c fr c' r h)
    envResume := fun g c e c' r h => ST.toKT (IR.Sound.ST.envResume g c e c' r h) }

end Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv
