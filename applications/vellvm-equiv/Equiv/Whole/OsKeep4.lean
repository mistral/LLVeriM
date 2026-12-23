import LLVM2Lean.IR.Spec.KeepsOs
import LLVM2Lean.IR.Spec.Block

/-!
# A block's code keeps the OS state

R_F4 pins its block state with `s.os.started = false` (`RelF4.AtBlockF4Os`/`MidBlockF4Os`).
The walk lemmas carry that fact across a run of a block's code. Upstream proves that a function's
step keeps the OS state (`keepsOs_fnStep`, llvm2lean `IR/Spec/KeepsOs/Fn.lean:904`) for the
interpreter's `fnStep`; R_F4 states its runs with the block-level spec `instsB`/`termB`/`stepI`
(`IR/Spec/Block.lean:157,244,290`) under `FVM.blockStep`, so this module proves the same fact for
those, from the same per-instruction instances:

* `FixB x`: the block computation `x : BMl α` keeps `StG.os` (`Fixes StG.os x.run`);
* `FixB.stepI`, `FixB.termB`, `FixB.instsB`: one instruction, the terminator, and a block's
  instruction list keep the OS state, given that the callee does (`hcall`) and that no `call`/`invoke`
  in them calls an intrinsic that makes a system call (`Call.callsOs = false`). Instances:
  `keepsOs_instExec` (`Fn.lean:430`), `keepsOs_beginCall` (`:891`), `keepsOs_allocaStep`,
  `keepsOs_checkInstEffect`, `keepsOs_padFor` and the other `keepsOs_*` of `IR/Spec/KeepsOs/Fn.lean`;
* `keepsOs_blockStep`: under `FVM.blockStep`;
* `Module.noOsCalls_mem`: a `call` in a block of a module with `Module.noOsCalls` (llvm2lean
  `IR/Syntax/Builtin.lean:625-631`) has `callsOs = false` (from `Module.noOsCalls_call`,
  `Fn.lean:616`);
* `os_of_codeRun`: the consumer form. From `CodeOk4A`'s run equation (`Sim.InstrF4Mem`: the block
  step of `isp ++ rest` at `s` runs as that of `rest` at `s'`, for every callee, terminator and
  rest), `s.os.started = false` gives `s'.os.started = false`. It instantiates the equation at the
  callee `ub ""`, the terminator `unreachable` and `rest = []`, whose right side returns at `s'`.

A leaf module: it imports upstream only, so `RelF4Lock` and the walk files can both use it. The
module premise `m.noOsCalls = true` is a plain hypothesis; `RelF4.noOsCalls_of_setting` supplies it
in the F4 setting.
-/

namespace Equiv.Whole.OsKeep4

open LLVM2Lean.IR FVM LLVM2Lean

set_option linter.unusedSectionVars false

variable [Who]

/-- A block computation keeps the OS state. -/
def FixB {α : Type} (x : BMl α) : Prop := Fixes StG.os (ExceptT.run x)

theorem FixB.lift {α : Type} {x : M α} (h : Fixes StG.os x) : FixB (liftM x : BMl α) := by
  unfold FixB
  show Fixes StG.os (ExceptT.run (ExceptT.lift x))
  rw [ExceptT.run_lift]; exact Fixes.map h

theorem FixB.pure' {α : Type} (a : α) : FixB (pure a : BMl α) := by
  unfold FixB; rw [ExceptT.run_pure]; exact Fixes.pure' _

theorem FixB.throw' {α : Type} (e : Label × Env) : FixB (throw e : BMl α) := by
  unfold FixB; show Fixes StG.os (ExceptT.run (ExceptT.mk (pure (Except.error e)))); exact Fixes.pure' _

theorem FixB.bind {α β : Type} {x : BMl α} {g : α → BMl β} (hx : FixB x) (hg : ∀ a, FixB (g a)) :
    FixB (x >>= g) := by
  unfold FixB at *
  rw [ExceptT.run_bind]
  refine Fixes.bind hx fun r => ?_
  cases r with
  | error e => exact Fixes.pure' _
  | ok a => exact hg a

theorem FixB.ite' {α : Type} {c : Prop} [Decidable c] {x y : BMl α} (hx : FixB x) (hy : FixB y) :
    FixB (if c then x else y) := by split <;> assumption

theorem FixB.jumpB {α : Type} (fn : Func) (ρ : Env) (vis push : List Val) (j : Jump) :
    FixB (jumpB fn ρ vis push j : BMl α) := by
  unfold LLVM2Lean.IR.jumpB
  refine FixB.bind (FixB.lift (keepsOs_block? _ _)) fun tgt => FixB.bind (FixB.lift ?_) fun _ => FixB.throw' _
  keepsOs


theorem FixB.liftU {x : M Unit} (h : Fixes StG.os x) {α : Type} {g : Unit → BMl α} (hg : FixB (g ())) :
    FixB ((liftM x : BMl Unit) >>= g) := FixB.bind (FixB.lift h) fun u => by cases u; exact hg

theorem FixB.stepI (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret)
    (hcall : ∀ ct, Fixes StG.os (call ct)) (f : FnId) (fn : Func) (l : Label) (ρ : Env)
    (k : Val → BMl Ret) (hk : ∀ v, FixB (k v)) (i : Inst)
    (hi : ∀ c, i = .call c → c.callsOs = false) :
    FixB (stepI cfg m call f fn l ρ k i) := by
  have hK : ∀ (fp : FpCfg) (tgt : Target) (i : Inst) (sl : I2PSlice),
      FixB (LLVM2Lean.IR.execK fp tgt ρ i k sl) := fun fp tgt i sl =>
    FixB.bind (FixB.lift (keepsOs_instExec _ _ _ _ _ _)) hk
  have hM : ∀ (fp : FpCfg) (i : Inst), FixB (execMemK fp m ρ i k) := fun fp i => by
    unfold execMemK
    refine FixB.bind (FixB.lift (keepsOs_checkInstEffect _ _)) fun ⟨ur, pz⟩ => ?_
    refine FixB.bind (FixB.lift (keepsOs_instExec _ _ _ _ _ _)) fun v => ?_
    exact FixB.liftU (keepsOs_poisonInits _) (FixB.liftU (keepsOs_nosyncLate _ _) (hk v))
  have hC : ∀ (fp : FpCfg) (i : Inst), FixB (execCasK fp m ρ i k) := fun fp i => by
    unfold execCasK
    refine FixB.bind (FixB.lift (keepsOs_checkInstEffect _ _)) fun ⟨ur, pz⟩ => ?_
    refine FixB.bind (FixB.lift (keepsOs_instExec _ _ _ _ _ _)) fun v => ?_
    exact FixB.liftU (keepsOs_checkCasWrite _ _ _)
      (FixB.liftU (keepsOs_poisonInits _) (FixB.liftU (keepsOs_nosyncLate _ _) (hk v)))
  cases i with
  | call c =>
    obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
    have hc := hi _ rfl
    rw [LLVM2Lean.IR.stepI]
    refine FixB.bind (FixB.lift (keepsOs_beginCall _ _ _ _ _ hc)) fun r => ?_
    rcases r with ⟨code, vs, tys, site⟩ | v
    · dsimp only
      split
      · refine FixB.bind (FixB.lift (keepsOs_hideFrame _ _ _)) fun _ => ?_
        refine FixB.bind (FixB.lift (keepsOs_callTargetRetAttrs _ _)) fun cra => ?_
        refine FixB.bind (FixB.lift (hcall _)) fun r => ?_
        refine FixB.bind (FixB.lift (by unfold resumeI; keepsOs)) fun x => ?_
        rcases x with v | r
        · exact hk v
        · exact FixB.pure' _
      · refine FixB.bind (FixB.lift (keepsOs_callTargetRetAttrs _ _)) fun cra => ?_
        refine FixB.bind (FixB.lift (hcall _)) fun r => ?_
        refine FixB.bind (FixB.lift (by unfold resumeI; keepsOs)) fun x => ?_
        rcases x with v | r
        · exact hk v
        · exact FixB.pure' _
    · exact hk v
  | alloca => rw [LLVM2Lean.IR.stepI]; exact FixB.bind (FixB.lift (keepsOs_allocaStep _ _ _ _ _ _ _ _)) hk
  | load | store | atomicrmw | fence => rw [LLVM2Lean.IR.stepI]; exact hM _ _
  | cmpxchg => rw [LLVM2Lean.IR.stepI]; exact hC _ _
  | _ => rw [LLVM2Lean.IR.stepI]; exact hK _ _ _ _

theorem keepsOs_leaveU (fn : Func) (ρ : Env) (r : Ret) : Fixes StG.os (leaveU fn ρ r) := by
  unfold leaveU; keepsOs

theorem FixB.leaveB (fn : Func) (ρ : Env) (r : Ret) : FixB (leaveB fn ρ r) := by
  unfold LLVM2Lean.IR.leaveB
  exact FixB.bind (FixB.lift (keepsOs_leaveU _ _ _)) fun _ => FixB.pure' _

theorem FixB.termB (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret)
    (hcall : ∀ ct, Fixes StG.os (call ct)) (f : FnId) (fn : Func) (ρ : Env) (t : Term)
    (ht : ∀ c n u, t = .invoke c n u → c.callsOs = false) :
    FixB (termB cfg m call f fn ρ t) := by
  cases t with
  | invoke c n u =>
    have hc := ht _ _ _ rfl
    rw [LLVM2Lean.IR.termB.eq_def]; dsimp only
    refine FixB.bind (FixB.lift (keepsOs_beginCall _ _ _ _ _ hc)) fun r => ?_
    rcases r with ⟨code, vs, tys, site⟩ | v
    · dsimp only
      refine FixB.bind (FixB.lift (keepsOs_callTargetRetAttrs _ _)) fun cra => ?_
      refine FixB.bind (FixB.lift (hcall _)) fun r => ?_
      unfold resumeInvoke
      refine FixB.bind (FixB.lift (keepsOs_releaseCopies _)) fun _ => ?_
      rcases r with v | e
      · exact FixB.bind (FixB.lift (by keepsOs)) fun _ => FixB.jumpB _ _ _ _ _
      · dsimp only
        have hrest : FixB (do
            liftM (unwindArgs c.args vs)
            let pad ← liftM (padFor m fn (RetK.invoke n u) e)
            liftM (unwindCopies c.args vs)
            match pad with
              | some (j, e') => LLVM2Lean.IR.jumpB fn ρ [] [e'] j
              | none => do
                liftM (vaExit fn : M Unit)
                if fn.attrs.nounwind = true then
                  liftM (ub "unwinding out of a nounwind function" : M Unit)
                liftM (do
                  exitParams true true (fun x => ρ[x]?) fn.paramAttrs 0
                  popFrame : M Unit)
                (pure (Ret.unwind e) : BMl Ret)) := by
          refine FixB.bind (FixB.lift (by keepsOs)) fun _ => ?_
          refine FixB.bind (FixB.lift (keepsOs_padFor _ _ _ _)) fun pad => ?_
          refine FixB.bind (FixB.lift (by keepsOs)) fun _ => ?_
          rcases pad with _ | ⟨j, e'⟩
          · refine FixB.bind (FixB.lift (by keepsOs)) fun _ => ?_
            have hX : FixB (do
                liftM (do
                  exitParams true true (fun x => ρ[x]?) fn.paramAttrs 0
                  popFrame : M Unit)
                (pure (Ret.unwind e) : BMl Ret)) :=
              FixB.bind (FixB.lift (by keepsOs)) fun _ => FixB.pure' _
            split
            · exact FixB.bind (FixB.lift (keepsOs_ub _)) fun _ => hX
            · exact hX
          · exact FixB.jumpB _ _ _ _ _
        split
        · exact FixB.bind (FixB.lift (keepsOs_ub _)) fun _ => hrest
        · exact hrest
    · exact FixB.jumpB _ _ _ _ _
  | br j => rw [LLVM2Lean.IR.termB.eq_def]; exact FixB.jumpB _ _ _ _ _
  | condBr c t e =>
    rw [LLVM2Lean.IR.termB.eq_def]; dsimp only
    refine FixB.bind (FixB.lift (by keepsOs)) fun cv => ?_
    split <;> exact FixB.jumpB _ _ _ _ _
  | switch w c dflt cases =>
    rw [LLVM2Lean.IR.termB.eq_def]; dsimp only
    refine FixB.bind (FixB.lift (by keepsOs)) fun cv => ?_
    split <;> exact FixB.jumpB _ _ _ _ _
  | ret o =>
    rcases o with _ | o
    · rw [LLVM2Lean.IR.termB.eq_def]; exact FixB.leaveB _ _ _
    · rw [LLVM2Lean.IR.termB.eq_def]; dsimp only
      exact FixB.bind (FixB.lift (by keepsOs)) fun v => FixB.leaveB _ _ _
  | unreachable => rw [LLVM2Lean.IR.termB.eq_def]; exact FixB.lift (keepsOs_ub _)
  | resume e =>
    rw [LLVM2Lean.IR.termB.eq_def]; dsimp only
    exact FixB.bind (FixB.lift (keepsOs_opdEval _ _)) fun v =>
      FixB.bind (FixB.lift (keepsOs_checkResume _)) fun _ => FixB.leaveB _ _ _
  | indirectbr a targets =>
    rw [LLVM2Lean.IR.termB.eq_def]; dsimp only
    refine FixB.bind (FixB.lift (by keepsOs)) fun pv => ?_
    have hT : ∀ (l' : Label), FixB (match List.find? (fun x => x.target == l') targets with
        | some j => LLVM2Lean.IR.jumpB fn ρ [] [] j
        | none => (liftM (ub "indirectbr to a block not in its target list") : BMl Ret)) := by
      intro l'; split
      · exact FixB.jumpB _ _ _ _ _
      · exact FixB.lift (keepsOs_ub _)
    rcases pv with q | ⟨x, res, sole, st⟩ | _
    · refine FixB.bind (FixB.lift keepsOs_getAddrs) fun ad => ?_
      split
      · split
        · exact FixB.lift (keepsOs_ub _)
        · exact hT _
      · exact FixB.lift (keepsOs_ub _)
    · refine FixB.bind (FixB.lift Fixes.get') fun st0 => ?_
      split
      · exact FixB.lift (keepsOs_ub _)
      · refine FixB.bind (FixB.lift keepsOs_getAddrs) fun ad => ?_
        split
        · split
          · exact FixB.lift (keepsOs_ub _)
          · exact hT _
        · exact FixB.lift (keepsOs_ub _)
      · exact FixB.lift (keepsOs_unsupported _)
      · exact FixB.lift (keepsOs_unsupported _)
    · exact FixB.lift (keepsOs_ub _)

theorem FixB.instsB (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret)
    (hcall : ∀ ct, Fixes StG.os (call ct)) (f : FnId) (fn : Func) (l : Label) (t : Term)
    (ht : ∀ c n u, t = .invoke c n u → c.callsOs = false) :
    ∀ (is : List Inst) (ρ : Env), (∀ c, Inst.call c ∈ is → c.callsOs = false) →
      FixB (instsB cfg m call f fn l t ρ is)
  | [], ρ, _ => by rw [LLVM2Lean.IR.instsB]; exact FixB.termB cfg m call hcall f fn ρ t ht
  | i :: is, ρ, hi => by
    rw [LLVM2Lean.IR.instsB]
    exact FixB.stepI cfg m call hcall f fn l ρ _
      (fun v => FixB.instsB cfg m call hcall f fn l t ht is _ fun c hc => hi c (.tail _ hc)) i
      (fun c hc => hi c (hc ▸ .head _))

theorem keepsOs_blockStep {α : Type} {x : BMl α} (h : FixB x) : Fixes StG.os (blockStep x) := by
  unfold FVM.blockStep
  exact Fixes.bind h fun _ => Fixes.pure' _

theorem unreachable_run (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (ρ : Env)
    (o : Orc) (s : St) :
    ∃ l r, (blockStep (instsB cfg m (fun _ => ub "") f fn lb .unreachable ρ [])).run o s =
      .ret l (r, s) := ⟨_, _, rfl⟩

theorem Module.noOsCalls_mem {m : Module} (hm : m.noOsCalls = true) {f : FnId} {fn : Func}
    (hfn : m.funcs[f]? = some fn) {l : Label} {b : Block} (hb : fn.blocks[l]? = some b)
    {c : Call} (hc : Inst.call c ∈ b.insts) : c.callsOs = false := by
  obtain ⟨pc, hpc⟩ := List.mem_iff_getElem?.mp hc
  exact Module.noOsCalls_call hm hfn hb hpc

theorem os_of_codeRun {cfg : SemCfg} {m : Module} (hm : m.noOsCalls = true) {f : FnId} {fn : Func}
    (hfn : m.funcs[f]? = some fn) {lb : Label} {b : Block} (hb : fn.blocks[lb]? = some b)
    {isp rest0 : List Inst} (hins : b.insts = isp ++ rest0) {o : Orc} {ρ ρ' : Env} {s s' : St}
    (hrun : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s')
    (hos : s.os.started = false) : s'.os.started = false := by
  have h := hrun (fun _ => ub "") .unreachable []
  obtain ⟨l, r, hr⟩ := unreachable_run cfg m f fn lb ρ' o s'
  rw [hr] at h
  have hx := keepsOs_blockStep (FixB.instsB cfg m (fun _ => ub "") (fun _ => keepsOs_ub _) f fn lb
    .unreachable (fun _ _ _ h => by cases h) (isp ++ []) ρ
    (fun c hc => Module.noOsCalls_mem hm hfn hb (by rw [hins]; simp at hc ⊢; exact .inl hc)))
  rw [hx.run h]; exact hos

end Equiv.Whole.OsKeep4
