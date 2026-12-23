import Equiv.Whole.UBFreeOracleIndepBEnvStdio
import Equiv.Whole.UBFreeOracleIndepBRun
import Equiv.Whole.UBFreeVCNoHandlers
import Equiv.Ops.AddrsKeep
import Equiv.Sim.HeapDeclF4

/-!
# Oracle independence (B): `envStep`

Proof of `EnvStepStmt` (`UBFreeOracleIndepBRun`, `CFAvoid m A`) at `SelfB`:
* exit processing (`e.exit = some how`, `exitStep_selfB`): `InvB` fixes `handlers = []`, so the step
  is ill-formed (`.main`), returns the entry function's result (`.ret v`, avoiding `A` by
  `CFAvoid`'s second conjunct) or ends the run (`.status c`);
* a declaration (`e.exit = none`): `DeclsBuiltin` bounds it to malloc/free/puts/putchar,
  `CFAvoid m A (.env e)`'s `NotMallocD m e.decl` excludes `malloc` and `free` (`name_malloc`,
  `name_free`), and neither puts nor putchar has a replacement
  (`Module.replaces? = none`). `selfA_envStep_builtin` walks the arm: `Libc.prelude` with empty
  parameter attributes (`DeclAttrsNilL`, `selfA_prelude`), the built-in under its limits
  (`stdio_self`),
  `builtinResult` (`exitParams` is a no-op, `selfA_builtinResult`), the `pending` refusals, and
  `beginExit` for `.exit`;
* the lift: the arm keeps the address table (`ekeeps_*`, the `Equiv.Ops.AddrsKeep` walk) and
  `handlers = []` (`UBFreeVCNoHandlers.envStep_noHandlersLib`), so `SelfA.toAA` and `SelfB.ofAA`.

`envStep_selfB : EnvStepStmt` has no hypothesis. The `free` arm is proved (`free_self`, blind
because `MemJ.noHeap` makes `Mem.free` of a non-null pointer UB on
both sides). llvm2lean v0.2.0's `free` first maps a pointer whose address is 0 to null
(`Libc.deallocArg`), and an out-of-bounds `.val` pointer (a plain `getelementptr`) reaches address 0
at some layouts only. (B) never calls `free`: `freeOk` (D-0042) takes a
`malloc` root, and `NoDynAlloc` leaves none, so `free` is excluded with `malloc` in
`NotMallocD` (`UBFreeOracleIndepBBridge.noFreeCallL_of_setting`).
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable [Who] {A : List BlockId}

theorem selfA_checkAttrs_empty' (what : String) {v : Val} (hv : VAvoid A v) :
    SelfA A (VAvoid A) (checkAttrs what {} v : M Val) := by
  have e : (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    cases hv with
    | vec _ hvs =>
      refine SelfA.bind' (SelfA.mapM' (fun a ha => selfA_applyLeaf ha) vs hvs) fun ws hws => ?_
      exact SelfA.pure' (.vec _ hws)
  | _ => exact selfA_applyLeaf hv

theorem paramAt_empty {ps : List ParamAttrs} (h : ∀ a ∈ ps, a = {}) (i : Nat) : paramAt ps i = {} := by
  unfold paramAt
  cases hi : ps[i]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hi)

theorem builtinChecks_empty : Libc.builtinChecks {} = {} := rfl

theorem selfA_checkArgs_builtin (what : String) {ps : List ParamAttrs} (hp : ∀ a ∈ ps, a = {})
    {args : List Val} (ha : ∀ v ∈ args, VAvoid A v) :
    SelfA A (fun vs => ∀ v ∈ vs, VAvoid A v) (checkArgs what Libc.builtinChecks ps args : M (List Val)) := by
  unfold checkArgs
  refine SelfA.mapM' (Pa := fun x : Val × Nat => VAvoid A x.1) (fun x hx => ?_) _ fun x hx =>
    ha _ (List.fst_mem_of_mem_zipIdx hx)
  obtain ⟨v, i⟩ := x
  show SelfA A (VAvoid A) (checkAttrs what (Libc.builtinChecks (paramAt ps i)) v)
  rw [paramAt_empty hp, builtinChecks_empty]
  exact selfA_checkAttrs_empty' what hx

theorem selfA_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (hp : ∀ a ∈ dc.paramAttrs, a = {})
    (ha : ∀ v ∈ e.args, VAvoid A v) :
    SelfA A (fun vs => ∀ v ∈ vs, VAvoid A v) (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude
  refine SelfA.bind' (selfA_checkArgs_builtin _ hp ha) fun args hargs => ?_
  dsimp only
  repeat' (first
    | exact SelfA.pure' hargs
    | exact RSI.throw _
    | (refine SelfA.get_bind (fun _ => rfl) fun _ => ?_)
    | (refine SelfA.bindR (by semwalk (disch := first | rfl | (intro s; rfl))) fun _ => ?_)
    | split)

/-! ## Exit processing (`e.exit = some how`): no handler under `InvB` -/

theorem exitStep_selfB (m : Module) (e : EnvFrame) (how : EnvExit)
    (hv : ∀ v, how = .ret v → VAvoid A v) :
    SelfB A (StepResAvoid m A) (exitStep m e how : M StepRes) := by
  intro o o' s s' l r t he hI hI' hs hx
  unfold exitStep at hx ⊢
  rw [run_bind_ret (IR.run_get o s)] at hx
  rw [run_bind_ret (IR.run_get o' s')]
  simp only [hI.2.2] at hx
  simp only [hI'.2.2]
  cases how with
  | main => exact (RSI.throw _ : SelfB A (StepResAvoid m A) _) o o' s s' l r t he hI hI' hs hx
  | ret v =>
    exact (RSI.pure ⟨rfl, hv v rfl⟩ : SelfB A (StepResAvoid m A) (pure (.inr (.inl (.ret v))))) o o' s s'
      l r t he hI hI' hs hx
  | status c => exact (RSI.throw _ : SelfB A (StepResAvoid m A) _) o o' s s' l r t he hI hI' hs hx

omit [Who] in
/-- No exit processing for parameters with no attributes (as `LibIOF4.L.exitParams_empty`). -/
theorem exitParams_nil' [Who] (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (as : List ParamAttrs) (i : Nat), (∀ a ∈ as, a = {}) →
      (exitParams fin unwind arg as i : M Unit) = pure ()
  | [], _, _ => rfl
  | a :: as, i, h => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    simp only [exitParams]
    rw [exitParams_nil' fin unwind arg as (i + 1) (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp

theorem selfA_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) {v : Val}
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) (hv : VAvoid A v) :
    SelfA A (VAvoid A) (builtinResult e dc args v : M Val) := by
  unfold builtinResult
  rw [exitParams_nil' _ _ _ _ _ hp]
  split
  · exact SelfA.throw_bind _
  · simp only [pure_bind]
    exact SelfA.pure' hv

theorem selfR_pending (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (acts : List Act) (m : Module) :
    SelfR (MemJ A) ((match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => pure () : M Unit)) := by
  split
  · exact SelfR.unsupported' _
  · exact SelfR.pure' _

theorem selfA_beginExit (m : Module) (e : EnvFrame) (c : BitVec 32) (he : ∀ v ∈ e.args, VAvoid A v) :
    SelfA A (StepResAvoid m A) (beginExit e (.status c) : M StepRes) := by
  unfold beginExit
  refine SelfA.get_bind (fun _ => rfl) fun s => ?_
  dsimp only
  repeat' (first
    | exact SelfA.pure' (show CFAvoid m A _ from ⟨he, fun v hv => by cases hv, fun h => by cases h⟩)
    | exact RSI.throw _
    | exact SelfA.throw_bind _
    | (refine SelfA.bindR (selfR_actMark _) fun _ => ?_)
    | (refine SelfA.bindR (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => ?_)
    | split)
  exact SelfA.pure' (P := StepResAvoid m A) (show CFAvoid m A (.env _) from
    ⟨he, fun v hv => by simp at hv, fun h => by simp at h⟩)

omit [Who] in
theorem name_malloc {dc : Decl} (h : dc.builtin? = some .malloc) : dc.name = "malloc" :=
  Equiv.Sim.HeapDeclF4.name_malloc h

omit [Who] in
theorem name_free {dc : Decl} (h : dc.builtin? = some .free) : dc.name = "free" :=
  Equiv.Sim.HeapDeclF4.name_free h

theorem selfA_envStep_builtin (cfg : SemCfg) (m : Module) (e : EnvFrame)
    (dc : Decl) (f : Libc.Fn) (hf : f = .puts ∨ f = .putchar)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) (he : CFAvoid m A (.env e)) :
    SelfA A (StepResAvoid m A) (do
      if e.started then return .inl (.env e)
      let args ← Libc.prelude f e dc
      let s ← get
      match ← withLimits e (Libc.exec cfg m f e dc args) Libc.Res.endsRun with
      | .ret v =>
        let v ← builtinResult e dc args v
        let _ ← (match Libc.pending f e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inr (.inl (.ret v))
      | .exit c =>
        let _ ← (match Libc.pending f e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← beginExit e (.status c)
      | .trap =>
        let _ ← (match Libc.pending f e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← (throw .trap : M StepRes)
      | .hang =>
        let _ ← (match Libc.pending f e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with started := true })
      | .next c =>
        let _ ← (match Libc.pending f e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with sys := some c }) : M StepRes) := by
  split
  · exact SelfA.pure' he
  refine SelfA.bind' (selfA_prelude f e dc hp he.1) fun args hargs => ?_
  refine SelfA.get_bind (fun _ => rfl) fun s => ?_
  have hx : SelfA A (fun r : Libc.Res => ∀ v, r = .ret v → VAvoid A v)
      (withLimits e (Libc.exec cfg m f e dc args) Libc.Res.endsRun : M Libc.Res) :=
    stdio_self cfg m A e dc f args hf hargs
  refine SelfA.bind' hx fun r hr => ?_
  cases r with
  | ret v =>
    refine SelfA.bind' (selfA_builtinResult e dc args hp (hr v rfl)) fun w hw => ?_
    exact SelfA.bindR (selfR_pending _ _ _ _ _) fun _ => SelfA.pure' hw
  | exit c => exact SelfA.bindR (selfR_pending _ _ _ _ _) fun _ => selfA_beginExit m e c he.1
  | trap => exact SelfA.bindR (selfR_pending _ _ _ _ _) fun _ => RSI.throw _
  | hang => exact SelfA.bindR (selfR_pending _ _ _ _ _) fun _ => SelfA.pure' ⟨he.1, he.2.1, he.2.2⟩
  -- a system call that goes on (`Libc.Res.next`, `IR/Sem/Libc/Base.lean:893-895`) keeps
  -- its phase in the frame (`EnvFrame.sys`, `IR/Sem/Env.lean:154-159`); the frame's arguments and
  -- exit are unchanged, so it still avoids `A`
  | next c => exact SelfA.bindR (selfR_pending _ _ _ _ _) fun _ => SelfA.pure' ⟨he.1, he.2.1, he.2.2⟩

/-! ## The address table: `envStep`'s built-in arm keeps it (as `UBFreeVCNoHandlers`' `keeps_*`
for `StG.atexit`) -/

theorem ekeeps_natArg (w : Nat) (v : Val) :
    Fixes StG.addrs (Libc.natArg w v : M _) := by
  unfold Libc.natArg ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_allocSucceeds :
    Fixes StG.addrs (Libc.allocSucceeds : M _) := by
  unfold Libc.allocSucceeds ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_heapFits (cfg : SemCfg) (n f : Nat) :
    Fixes StG.addrs (Libc.heapFits cfg n f : M _) := by
  unfold Libc.heapFits ; open Equiv.Ops.AddrsKeep in keeps
attribute [local semwalk] ekeeps_natArg ekeeps_allocSucceeds ekeeps_heapFits
theorem ekeeps_allocOk (cfg : SemCfg) (n f : Nat) :
    Fixes StG.addrs (Libc.allocOk cfg n f : M _) := by
  unfold Libc.allocOk ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_bulkGuard (cfg : SemCfg) (w : String) (n : Nat) :
    Fixes StG.addrs (Libc.bulkGuard cfg w n : M _) := by
  unfold Libc.bulkGuard ; open Equiv.Ops.AddrsKeep in keeps
-- output goes through `outTarget`/`emitTo` and `errnoSet` ends in `errnoStore`
-- (llvm2lean `IR/Sem/Libc/Base.lean:232-268, 366-402`); the walk as upstream's `keepsOs_libc*`
-- (`IR/Spec/KeepsOs/Env.lean:58-118`)
theorem ekeeps_emitTo (to : Libc.OutTo) (out : List UInt8) :
    Fixes StG.addrs (Libc.emitTo to out : M _) := by
  unfold Libc.emitTo ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_outTarget (fd : Nat) :
    Fixes StG.addrs (Libc.outTarget fd : M _) := by
  unfold Libc.outTarget ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_errnoStore (code : Option Nat) :
    Fixes StG.addrs (Libc.errnoStore code : M _) := by
  unfold Libc.errnoStore ; simp only [checkForeign_mem] ; open Equiv.Ops.AddrsKeep in keeps
attribute [local semwalk] ekeeps_emitTo ekeeps_outTarget ekeeps_errnoStore
theorem ekeeps_write (a : Array Char) (to : Libc.OutTo) :
    Fixes StG.addrs (Libc.write a to : M _) := by
  unfold Libc.write ; open Equiv.Ops.AddrsKeep in keeps
attribute [local semwalk] ekeeps_allocOk ekeeps_bulkGuard ekeeps_write
theorem ekeeps_writeOrFail (a : Array Char) (fd : Nat) :
    Fixes StG.addrs (Libc.writeOrFail a fd : M _) := by
  unfold Libc.writeOrFail ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_errnoSet (e : EnvFrame) (dc : Decl) (b : Bool) (code : Option Nat) :
    Fixes StG.addrs (Libc.errnoSet e dc b code : M _) := by
  unfold Libc.errnoSet ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_outEnd (e : EnvFrame) :
    Fixes StG.addrs (Libc.outEnd? e : M _) := by
  unfold Libc.outEnd? ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_cStr (p : PPtr) (mx : Option Nat) (d : Bool) :
    Fixes StG.addrs (Libc.cStr p mx d : M _) := by
  unfold Libc.cStr ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_checkArgs (w : String) (c : _) (pa : List ParamAttrs) (args : List Val) :
    Fixes StG.addrs (checkArgs w c pa args : M _) := by
  unfold checkArgs ; open Equiv.Ops.AddrsKeep in keeps
attribute [local semwalk] ekeeps_writeOrFail ekeeps_errnoSet ekeeps_outEnd ekeeps_cStr ekeeps_checkArgs
theorem ekeeps_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (sz : Option Nat) (fr nr : Bool) :
    Fixes StG.addrs (Libc.freeGuard dc pa p fam sz fr nr : M _) := by
  unfold Libc.freeGuard ; open Equiv.Ops.AddrsKeep in keeps
attribute [local semwalk] ekeeps_freeGuard
theorem ekeeps_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    Fixes StG.addrs (Libc.freeChecked dc fam p nr : M _) := by
  unfold Libc.freeChecked ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_heapAlloc (cfg : SemCfg) (fam : Fam) (n : Nat) :
    Fixes StG.addrs (Libc.heapAlloc cfg fam n : M _) := by
  unfold Libc.heapAlloc ; open Equiv.Ops.AddrsKeep in keeps
attribute [local semwalk] ekeeps_freeChecked ekeeps_heapAlloc
theorem ekeeps_exec_malloc (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes StG.addrs (Libc.exec cfg m .malloc e dc args : M _) := by
  show Fixes _ (Libc.execAlloc cfg .malloc e dc args)
  unfold Libc.execAlloc; split <;> first | (exfalso; simp_all; done) | (open Equiv.Ops.AddrsKeep in keeps)
theorem ekeeps_exec_free (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes StG.addrs (Libc.exec cfg m .free e dc args : M _) := by
  show Fixes _ (Libc.execAlloc cfg .free e dc args)
  unfold Libc.execAlloc; split <;> first | (exfalso; simp_all; done) | (open Equiv.Ops.AddrsKeep in keeps)
theorem ekeeps_exec_puts (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes StG.addrs (Libc.exec cfg m .puts e dc args : M _) := by
  show Fixes _ (Libc.execStdio cfg .puts e dc args)
  unfold Libc.execStdio; split <;> first | (exfalso; simp_all; done) | (open Equiv.Ops.AddrsKeep in keeps)
theorem ekeeps_exec_putchar (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes StG.addrs (Libc.exec cfg m .putchar e dc args : M _) := by
  show Fixes _ (Libc.execStdio cfg .putchar e dc args)
  unfold Libc.execStdio; split <;> first | (exfalso; simp_all; done) | (open Equiv.Ops.AddrsKeep in keeps)
theorem ekeeps_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    Fixes StG.addrs (Libc.prelude f e dc : M _) := by
  unfold Libc.prelude ; open Equiv.Ops.AddrsKeep in keeps
theorem ekeeps_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    Fixes StG.addrs (builtinResult e dc args v : M _) := by
  unfold builtinResult ; open Equiv.Ops.AddrsKeep in keeps
attribute [local semwalk] ekeeps_exec_malloc ekeeps_exec_free ekeeps_exec_puts ekeeps_exec_putchar
  ekeeps_prelude ekeeps_builtinResult
theorem ekeeps_withLimits {α : Type} (e : EnvFrame) (x : M α) (st : α → Bool) (hx :
    Fixes StG.addrs x) : Fixes StG.addrs (withLimits e x st) := by
  unfold withLimits exitLimits ; open Equiv.Ops.AddrsKeep in keeps

theorem ekeeps_beginExit (e : EnvFrame) (how : EnvExit) :
    Fixes StG.addrs (beginExit e how : M StepRes) := by
  unfold beginExit ; open Equiv.Ops.AddrsKeep in keeps
attribute [local semwalk] ekeeps_withLimits ekeeps_beginExit

/-! ## The step -/

/-- **Share E's `EnvStepStmt`**, with no named hypothesis. -/
theorem envStep_selfB : EnvStepStmt := by
  intro cfg m A hm hdyn hdb hattrs e he
  have hP := UBFreeVCNoHandlers.envStep_noHandlersLib cfg hdb e
  cases hx : e.exit with
  | some how =>
    have hE : (envStep cfg m e : M StepRes) = exitStep m e how := by
      unfold envStep; simp only [hx]
    rw [hE]
    exact exitStep_selfB m e how fun v hv => he.2.1 v (by rw [hx, hv])
  | none =>
    cases hd : m.decls[e.decl]? with
    | none =>
      have hD : m.decl? e.decl = (throwIllFormed "call: no such declaration" : M Decl) := by
        unfold Module.decl?; rw [hd]
      unfold envStep
      simp only [hx, hD]
      exact RSI.bind (RSI.throw (Rv := fun (_ _ : Decl) => False) _) fun _ _ h => h.elim
    | some dc =>
      have hD : m.decl? e.decl = (pure dc : M Decl) := by unfold Module.decl?; rw [hd]
      obtain ⟨f, hb, hf⟩ := hdb _ _ hd
      have hmem : dc ∈ m.decls.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
      have hf' : f = .puts ∨ f = .putchar := by
        rcases hf with rfl | rfl | hf
        · exact absurd (name_malloc hb) (he.2.2 hx dc hd).1
        · exact absurd (name_free hb) (he.2.2 hx dc hd).2
        · exact hf
      have hr : m.replaces? f = none := by rcases hf' with rfl | rfl <;> rfl
      have hE : (envStep cfg m e : M StepRes) = (do
          if e.started then return .inl (.env e)
          let args ← Libc.prelude f e dc
          let s ← get
          match ← withLimits e (Libc.exec cfg m f e dc args) Libc.Res.endsRun with
          | .ret v =>
            let v ← builtinResult e dc args v
            let _ ← (match Libc.pending f e dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit)
            return .inr (.inl (.ret v))
          | .exit c =>
            let _ ← (match Libc.pending f e dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit)
            return ← beginExit e (.status c)
          | .trap =>
            let _ ← (match Libc.pending f e dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit)
            return ← (throw .trap : M StepRes)
          | .hang =>
            let _ ← (match Libc.pending f e dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit)
            return .inl (.env { e with started := true })
          | .next c =>
            let _ ← (match Libc.pending f e dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit)
            return .inl (.env { e with sys := some c }) : M StepRes) := by
        have hx' := hx
        unfold envStep
        simp only [hx, hD, hb, hr, pure_bind]
        rcases e with ⟨d1, a1, t1, at1, ex1, st1, el1, sy1⟩
        cases hx'
        rfl
      rw [hE] at hP ⊢
      have hp := (hattrs dc hmem).1
      refine SelfB.ofAA ((selfA_envStep_builtin cfg m e dc f hf' hp he).toAA ?_) hP
      rcases hf' with rfl | rfl <;> (open Equiv.Ops.AddrsKeep in keeps)

end
end Equiv.Whole.UBFreeOracleIndepB
