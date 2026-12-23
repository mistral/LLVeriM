import SvComp.NoHeap

/-!
# The admitted environment steps keep the tracked part

The environment frames of an admitted module (`SvComp.admitModule`) are the start frame, which runs the
exit handlers, and the frames of the admitted declarations: the `__VERIFIER_nondet_*` functions,
which choose an integer, `__VERIFIER_nondet_memory`, which writes chosen data bytes over a range
it checks writable (`nondetMemoryStep`), and the built-ins `free`, `abort`, `exit`, `memcpy`,
`memmove`, `memset`, `memcmp` and `strlen` (`stackBuiltin`). None creates a heap block or
registers an exit handler, so each keeps `Tracked` (`SvComp/NoHeap.lean`). The intrinsics,
`llvm.stacksave` and `llvm.stackrestore` included, run in a defined function's frame
(`tk_intrinsicExec`). `__assert_fail` and the monitored target are admitted too, but never
run: entering the target is the monitor's `unsupported`, and `__assert_fail`, which is
neither a nondet function nor a built-in, is `unsupported` in the adapter's step (`trap` under
no-overflow); neither changes the state.
-/

open Std.WP Lean.Order

namespace SvComp

open LLVM2Lean FVM LLVM2Lean.IR

section Env

variable {α : Type} {w : Who}

theorem tk_exitLimits (stays : Bool) : Fixes Tracked (exitLimits stays : M Unit) := by
  unfold exitLimits; tk_keeps

theorem tk_withLimits (e : EnvFrame) {x : M α} (stays : α → Bool) (hx : Fixes Tracked x) :
    Fixes Tracked (withLimits e x stays) := by
  unfold withLimits; tk_keeps; exact tk_exitLimits _

theorem tk_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    Fixes Tracked (builtinResult e dc args v) := by
  unfold builtinResult; tk_keeps

theorem tk_checkArgs (what : String) (f : ParamAttrs → ParamAttrs) (ps : List ParamAttrs)
    (args : List Val) : Fixes Tracked (checkArgs what f ps args) := by
  unfold checkArgs; tk_keeps

set_option maxHeartbeats 1000000 in
theorem tk_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    Fixes Tracked (Libc.prelude f e dc) := by
  unfold Libc.prelude
  refine Fixes.bind (tk_checkArgs _ _ _ _) fun _ => ?_
  tk_keeps

theorem tk_natArg (w : Nat) (v : Val) : Fixes Tracked (Libc.natArg w v) := by
  unfold Libc.natArg; tk_keeps

theorem tk_cArea (p : Val) (n : Nat) (acc : Mem.Access) : Fixes Tracked (Libc.cArea p n acc) := by
  unfold Libc.cArea; tk_keeps

theorem tk_cStr (p : PPtr) (max : Option Nat) : Fixes Tracked (Libc.cStr p max) := by
  unfold Libc.cStr; tk_keeps

theorem tk_barCheck (p : PPtr) (n : Nat) : Fixes Tracked (Libc.barCheck p n) := by
  unfold Libc.barCheck; tk_keeps

theorem tk_bulkGuard (cfg : SemCfg) (what : String) (n : Nat) :
    Fixes Tracked (Libc.bulkGuard cfg what n) := by
  unfold Libc.bulkGuard; tk_keeps

/-- A free's checks before it (`Libc.freeGuard`): reads, UB and `unsupported`; its continuations
(`do` join points) one at a time, so that the walk does not unfold them at every branch. -/
theorem tk_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (size : Option Nat) (frees noreturn : Bool) :
    Fixes Tracked (Libc.freeGuard dc pa p fam size frees noreturn) := by
  unfold Libc.freeGuard
  split
  · rename_i q
    split
    · rename_i hq
      extract_lets jp
      have hjp : ∀ u, Fixes Tracked (jp u) := fun u => by
        refine Fixes.bind Fixes.get' fun s => ?_
        extract_lets jp₃ jp₂
        have hjp₃ : ∀ u, Fixes Tracked (jp₃ u) := fun _ => Fixes.pure' _
        have hjp₂ : ∀ u, Fixes Tracked (jp₂ u) := fun u => by
          dsimp only [jp₂]
          split
          · split
            · refine Fixes.bind (tk_access (.fixedOf q.blk) rfl) fun k => ?_
              split
              · refine Fixes.bind (tk_access (.liveOf q.blk) rfl) fun l => ?_
                have h₃ := hjp₃ ()
                split <;> split <;> tk_keeps
              · exact hjp₃ ()
            · exact hjp₃ ()
          · exact hjp₃ ()
        split
        · exact Fixes.bind (by tk_keeps) hjp₂
        · exact hjp₂ ()
      split
      · exact Fixes.bind (tk_ub _) hjp
      · exact hjp ()
    · exact Fixes.pure' _
  · exact Fixes.pure' _

theorem tk_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (noreturn : Bool) :
    Fixes Tracked (Libc.freeChecked dc fam p noreturn) := by
  unfold Libc.freeChecked
  refine Fixes.bind (tk_resolveP _ _ _) fun _ => ?_
  refine Fixes.bind (by tk_keeps) fun _ => ?_
  refine Fixes.bind (tk_freeGuard _ _ _ _ _ _ _) fun _ => ?_
  tk_keeps

/-- The built-ins admission allows. -/
def stackFn : Libc.Fn → Bool
  | .free | .abort | .exit | .memcpy | .memmove | .memset | .strlen => true
  | _ => false

theorem stackFn_of_stackBuiltin {d : Decl} {f : Libc.Fn} (hd : stackBuiltin d = true)
    (hf : d.builtin? = some f) : stackFn f = true := by
  unfold stackBuiltin at hd
  rw [hf] at hd
  cases f <;> first | rfl | exact absurd hd (by simp)

/-- The walk of one built-in's branch of `Libc.exec`. -/
macro "tk_libc" : tactic => `(tactic| repeat' (first
  | exact tk_freeChecked _ _ _ _
  | exact tk_natArg _ _
  | exact tk_cArea _ _ _
  | exact tk_cStr _ _
  | exact tk_barCheck _ _
  | exact tk_bulkGuard _ _ _
  | with_reducible tk_leaf
  | tk_mem
  | with_reducible refine Fixes.bind ?_ fun _ => ?_
  | with_reducible refine Fixes.map ?_
  | with_reducible refine Fixes.discard ?_
  | split
  | dsimp only))

/-- An argument list of the wrong shape is ill-formed. -/
theorem tk_libcExec_illFormed (cfg : SemCfg) (m : Module) (f : Libc.Fn) (e : EnvFrame) (dc : Decl)
    (args : List Val)
    (h : Libc.exec cfg m f e dc args =
      throwIllFormed "library call: arguments do not match the prototype") :
    Fixes Tracked (Libc.exec cfg m f e dc args) := h ▸ Fixes.throwThe' _

theorem tk_exec_free (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes Tracked (Libc.exec cfg m .free e dc args) := by
  rcases args with _ | ⟨a, _ | _⟩ <;>
    dsimp only [Libc.exec] <;> unfold Libc.execAlloc <;> tk_libc

theorem tk_exec_abort (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes Tracked (Libc.exec cfg m .abort e dc args) := by
  rcases args with _ | _ <;>
    dsimp only [Libc.exec] <;> unfold Libc.execEnd <;> tk_libc

theorem tk_exec_exit (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes Tracked (Libc.exec cfg m .exit e dc args) := by
  rcases args with _ | ⟨a, _ | _⟩ <;>
    dsimp only [Libc.exec] <;> unfold Libc.execEnd <;> tk_libc

theorem tk_exec_strlen (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes Tracked (Libc.exec cfg m .strlen e dc args) := by
  rcases args with _ | ⟨a, _ | _⟩ <;>
    dsimp only [Libc.exec] <;> unfold Libc.execString <;> tk_libc

set_option maxHeartbeats 800000 in
theorem tk_exec_memcpy (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes Tracked (Libc.exec cfg m .memcpy e dc args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
    dsimp only [Libc.exec] <;> unfold Libc.execString <;> tk_libc

set_option maxHeartbeats 800000 in
theorem tk_exec_memmove (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes Tracked (Libc.exec cfg m .memmove e dc args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
    dsimp only [Libc.exec] <;> unfold Libc.execString <;> tk_libc

theorem tk_exec_memset (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes Tracked (Libc.exec cfg m .memset e dc args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
    dsimp only [Libc.exec] <;> unfold Libc.execString <;> tk_libc

/-- **An admitted built-in keeps the tracked part.** -/
theorem tk_libcExec (cfg : SemCfg) (m : Module) {f : Libc.Fn} (hf : stackFn f = true)
    (e : EnvFrame) (dc : Decl) (args : List Val) : Fixes Tracked (Libc.exec cfg m f e dc args) := by
  cases f <;> simp only [stackFn, Bool.false_eq_true] at hf
  · exact tk_exec_free cfg m e dc args
  · exact tk_exec_exit cfg m e dc args
  · exact tk_exec_abort cfg m e dc args
  · exact tk_exec_memcpy cfg m e dc args
  · exact tk_exec_memmove cfg m e dc args
  · exact tk_exec_memset cfg m e dc args
  · exact tk_exec_strlen cfg m e dc args

/-- **`__VERIFIER_nondet_memory` keeps the tracked part**: it checks its range, chooses the bytes
and writes them into an existing block. -/
theorem tk_nondetMemoryStep (e : EnvFrame) : Fixes Tracked (nondetMemoryStep e) := by
  unfold nondetMemoryStep
  tk_keeps
  all_goals first
    | exact tk_natArg _ _
    | exact tk_cArea _ _ _
    | exact tk_chooseEnvs _
    | exact Mem.hk_writeBytes _ _ _ _

/-- **`memcmp` keeps the tracked part**: it only reads both ranges and draws one environment
answer. -/
theorem tk_memcmpStep (e : EnvFrame) : Fixes Tracked (memcmpStep e) := by
  unfold memcmpStep
  tk_keeps
  all_goals first
    | exact tk_natArg _ _
    | exact tk_cArea _ _ _
    | exact tk_bytesResolveR _

/-- **No heap block and no exit handler**: the tracked part of a state at the start of a run. -/
def Clean (s : St) : Prop := Tracked s = ([], [])
theorem run_get_st (o : Orc) (s : St) : (get : M St).run o s = .ret [] (.ok s, s) := rfl
theorem preserves_get_bind {α : Type} {P : St → Prop} {f : St → M α}
    (hf : ∀ s₀, P s₀ → Preserves P (f s₀)) : Preserves P (get >>= f) := by
  refine ⟨fun o s hs => ?_⟩
  rw [SemM.run_bind, run_get_st, T.ret_bind, T.prepend_nil]
  exact (hf s hs).run o s hs
theorem keeps_clean {α : Type} {x : M α} (h : Fixes Tracked x) : Preserves Clean x :=
  preserves_of_fixes h (· = ([], []))
theorem clean_setAtexit {s : St} {hs : List (Val × Val)} (h : Clean s) (hh : hs = [])
    (b : Bool) : Clean (s.setAtexit { handlers := hs, exiting := b }) := by
  subst hh
  unfold Clean Tracked at *
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, rfl⟩
theorem handlers_of_clean {s : St} (h : Clean s) : s.atexit.handlers = [] := by
  unfold Clean Tracked at h; simp only [Prod.mk.injEq] at h; exact h.2
/-- The walk of a step that may set the exit state's flag, from a `Clean` state. -/
macro "pres_walk" : tactic => `(tactic| repeat' (first
  | exact preserves_pure _
  | exact preserves_throw _
  | exact keeps_clean (Fixes.throwThe' _)
  | with_reducible refine preserves_bind ?_ fun _ => ?_
  | exact keeps_clean (Fixes.modify' fun _ => rfl)
  | exact keeps_clean (tk_access _ rfl)
  | refine preserves_modify fun _ h => clean_setAtexit h ?_ _
  | split
  | dsimp only))
theorem pres_beginExit (e : EnvFrame) (how : EnvExit) : Preserves Clean (beginExit e how) := by
  unfold beginExit
  refine preserves_get_bind fun s₀ h₀ => ?_
  pres_walk
  all_goals exact handlers_of_clean h₀
theorem pres_exitStep (m : Module) (e : EnvFrame) (how : EnvExit) :
    Preserves Clean (exitStep m e how) := by
  refine ⟨fun o s hs => ?_⟩
  obtain ⟨r, hr⟩ := exitStep_noHandlers m e how o (handlers_of_clean hs)
  rw [hr]; exact hs
theorem pres_envResume (e : EnvFrame) (r : Ret) : Preserves Clean (EnvFrame.resume e r) := by
  unfold EnvFrame.resume
  cases r with
  | ret v =>
    dsimp only
    split
    · refine preserves_bind (preserves_modify fun s h => ?_) fun _ => preserves_pure _
      exact clean_setAtexit h (handlers_of_clean h) _
    · exact preserves_pure _
    · simp only [wholeMem_mem]
      refine keeps_clean ?_
      refine Fixes.bind Fixes.get' fun _ => ?_
      refine Fixes.bind (by split <;> tk_keeps) fun _ => ?_
      refine Fixes.bind (Fixes.modify' fun _ => rfl) fun _ => ?_
      refine Fixes.bind (Fixes.modify' fun _ => rfl) fun _ => ?_
      refine Fixes.bind (tk_memWrite fun mm mm' h => ?_) fun _ => Fixes.pure' _
      cases h; exact Mem.hk_escapeVal _ _
  | unwind p =>
    dsimp only
    split
    · exact preserves_bind (keeps_clean (Fixes.emit' _)) fun _ => preserves_throw _
    · exact preserves_throw _

theorem pres_withLimits {α : Type} (e : EnvFrame) {x : M α} (stays : α → Bool)
    (hx : Preserves Clean x) : Preserves Clean (withLimits e x stays) := by
  unfold withLimits
  refine preserves_bind (keeps_clean (tk_access _ rfl)) fun _ => ?_
  refine preserves_bind (keeps_clean (Fixes.modify' fun _ => rfl)) fun _ => ?_
  refine preserves_bind hx fun _ => ?_
  exact preserves_bind (keeps_clean (tk_exitLimits _)) fun _ => preserves_pure _

/-- A throw, then anything: the throw ends the step in the state it started from. -/
theorem preserves_throw_bind {α β : Type} {P : St → Prop} (e : Outcome) (f : α → M β) :
    Preserves P (throw e >>= f) :=
  ⟨fun o s hs => by rw [SemM.run_bind]; exact hs⟩

/-- **The environment step of a stack built-in keeps `Clean`.** -/
theorem pres_envStep_builtin (cfg : SemCfg) (m : Module) (e : EnvFrame) {d : Decl}
    (hd : m.decls[e.decl]? = some d) (hb : stackBuiltin d = true) :
    Preserves Clean (envStep cfg m e) := by
  unfold envStep
  split
  · exact pres_exitStep _ _ _
  · have hdecl : m.decl? e.decl = pure d := by simp [Module.decl?, hd]
    rw [hdecl, pure_bind]
    obtain ⟨f, hf⟩ : ∃ f, d.builtin? = some f := by
      unfold stackBuiltin at hb; split at hb <;> first | exact ⟨_, ‹_›⟩ | cases hb
    rw [hf]
    dsimp only
    -- After the result, a read the call's `memory(...)` excluded is `unsupported`
    -- (`Libc.pending`): a check that changes nothing.
    have hp : ∀ st : St, Preserves Clean (match Libc.pending f e d st.acts m with
        | some why => unsupported why
        | none => pure () : M Unit) := fun _ => by
      split
      · exact preserves_throw _
      · exact preserves_pure _
    split
    · exact preserves_pure _
    refine preserves_bind (keeps_clean (tk_prelude _ _ _)) fun args => ?_
    -- A module that defines a function the built-in's default form calls: its checks, then
    -- `unsupported`, which ends the step.
    split
    · repeat' first
        | exact preserves_throw_bind _ _
        | refine preserves_bind (keeps_clean (tk_ub _)) fun _ => ?_
        | refine preserves_bind (keeps_clean (tk_checkFree _ _ _)) fun _ => ?_
        | split
    refine preserves_bind (keeps_clean Fixes.get') fun st => ?_
    refine preserves_bind (pres_withLimits e _ (keeps_clean
      (tk_libcExec cfg m (stackFn_of_stackBuiltin hb hf) _ _ _))) fun r => ?_
    split
    · exact preserves_bind (keeps_clean (tk_builtinResult _ _ _ _)) fun _ =>
        preserves_bind (hp st) fun _ => preserves_pure _
    · exact preserves_bind (hp st) fun _ => pres_beginExit _ _
    · exact preserves_bind (hp st) fun _ => preserves_throw _
    · exact preserves_bind (hp st) fun _ => preserves_pure _
    · exact preserves_bind (hp st) fun _ => preserves_pure _

/-- A throw, then anything: the throw ends the run in the state it started from. -/
theorem preserves_throwThe_bind {α β : Type} {P : St → Prop} (e : Outcome) (f : α → M β) :
    Preserves P (throwThe Outcome e >>= f) :=
  ⟨fun o s hs => by rw [SemM.run_bind]; exact hs⟩

/-- **The adapter's environment step keeps `Clean`**, whatever the frame: exit processing with no
handler, a nondet function, an admitted built-in, or `unsupported`. -/
theorem pres_fstep_env (cfg : Config) (m : Module) (e : EnvFrame) :
    Preserves Clean ((sem cfg m).fstep (.env e)) := by
  show Preserves Clean (if e.exit.isSome then (IR.sem semCfg m).fstep (.env e) else _)
  split
  · rename_i hx
    show Preserves Clean (envStep semCfg m e)
    unfold envStep
    obtain ⟨how, hhow⟩ := Option.isSome_iff_exists.mp hx
    rw [hhow]
    exact pres_exitStep _ _ _
  · cases hd : m.decls[e.decl]? with
    | none =>
      rw [show m.decl? e.decl = throwIllFormed "call: no such declaration" by
        simp [Module.decl?, hd]]
      exact preserves_throwThe_bind _ _
    | some d =>
      rw [show m.decl? e.decl = pure d by simp [Module.decl?, hd], pure_bind]
      split
      · exact keeps_clean (by tk_keeps; all_goals exact tk_builtinResult _ _ _ _)
      · split
        · exact keeps_clean (Fixes.bind (tk_nondetMemoryStep e) fun _ => Fixes.pure' _)
        · split
          · exact keeps_clean (Fixes.bind (tk_memcmpStep e) fun _ => Fixes.pure' _)
          · split
            · exact pres_envStep_builtin semCfg m e hd ‹_›
            · split
              · exact preserves_throw _
              · exact preserves_throw _

/-- The no-overflow observation changes no state. -/
theorem tk_ovGuard (v : OvVerdict) : Fixes Tracked (ovGuard v) := by
  cases v
  · exact Fixes.pure' _
  all_goals exact Fixes.throw' _

theorem tk_fnStepOv (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Fixes Tracked (fnStepOv cfg m fr) :=
  Fixes.bind (tk_ovGuard _) fun _ => tk_fnStep cfg m fr

theorem pres_fstep (cfg : Config) (m : Module) (fr : CallFrame) :
    Preserves Clean ((sem cfg m).fstep fr) := by
  match fr with
  | .fn fr =>
    show Preserves Clean (if cfg.property == .noOverflow then fnStepOv semCfg m fr
      else fnStep semCfg m fr)
    split
    · exact keeps_clean (tk_fnStepOv semCfg m fr)
    · exact keeps_clean (tk_fnStep semCfg m fr)
  | .env e => exact pres_fstep_env cfg m e

theorem pres_init (cfg : Config) (m : Module) (c : CallTarget) :
    Preserves Clean ((sem cfg m).init c) := by
  show Preserves Clean (do
    if cfg.property == .unreachCall && targetCall m cfg.target c then
      unsupported entryFailure
    IR.init semCfg m c)
  refine keeps_clean ?_
  tk_keeps
  all_goals exact tk_init semCfg m c

theorem pres_resume (cfg : Config) (m : Module) (fr : CallFrame) (r : Ret) :
    Preserves Clean ((sem cfg m).resume fr r) := by
  match fr with
  | .fn fr => exact keeps_clean (tk_fnResume m fr r)
  | .env e => exact pres_envResume e r

theorem pres_map {α β : Type} {P : St → Prop} {x : M α} (g : α → β) (h : Preserves P x) :
    Preserves P (g <$> x) := by
  rw [map_eq_pure_bind]; exact preserves_bind h fun _ => preserves_pure _

/-- **Every machine step keeps `Clean`.** -/
theorem pres_mstep (cfg : Config) (m : Module) :
    ∀ ms : MState CallTarget CallFrame Ret, Preserves Clean (mstep (sem cfg m) ms)
  | .call c _ => pres_map _ (pres_init cfg m c)
  | .exec fr _ => pres_map _ (pres_fstep cfg m fr)
  | .ret _ [] => preserves_pure _
  | .ret r (fr :: _) => pres_map _ (pres_resume cfg m fr r)

/-- **`Clean` at every machine step of the adapter**: a configuration step that continues from a
`Clean` state continues in one. -/
theorem clean_machine_step (cfg : Config) (m : Module) (o : Orc) {x y : MCfg} {es : List Event}
    (h : machine cfg m o x = .ret es (.inl y)) (hx : Clean x.2) : Clean y.2 := by
  obtain ⟨ms, s⟩ := x
  have hk := (pres_mstep cfg m ms).run o s hx
  simp only [machine, SemM.cstep] at h
  cases hr : (mstep (sem cfg m) ms).run o s with
  | ret l p =>
    rw [hr] at h hk
    obtain ⟨res, s'⟩ := p
    rw [T.map_ret] at h
    cases res with
    | ok a =>
      cases a with
      | inl ms' =>
        simp only [route, T.ret.injEq, Sum.inl.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact hk
      | inr r => simp [route] at h
    | error e => simp [route] at h
  | div d =>
    rw [hr, map_eq_pure_bind, T.div_bind] at h
    cases h

theorem clean_of_prefix (cfg : Config) (m : Module) (o : Orc) {x y : MCfg} {t : List Event}
    (hp : TStep.Star (SemM.machineStep (sem cfg m) o) x t y) (hx : Clean x.2) : Clean y.2 :=
  hp.inv (fun z z' es hz hst => by
    rcases machineStep_inl_cases hst with hm | ⟨-, rfl⟩
    · exact clean_machine_step cfg m o hm hz
    · exact hz) hx

theorem clean_init : Clean St.init := rfl

theorem noHeap_of_clean {s : St} (h : Clean s) : NoHeap s := by
  rw [noHeap_iff]
  unfold Clean Tracked at h
  simp only [Prod.mk.injEq] at h
  exact h.1

end Env

end SvComp
