import FVM.Core.Effects.Monad

/-!
# Environment frames (docs: effects layer, "FVM.Core.Effects.EnvFrame")

A call into code outside the program, whose callee the semantics does not define (an external
function, a host call), is an **environment frame** (docs: effects layer, "Environment frames").
Each of its steps does the environment's memory effect, then one **action**, decoded from one
environment answer:

| action | effect |
|---|---|
| `ret` | return a value to the caller |
| `unwind` | an exception leaves the call |
| `exit` | end the program with an environment status, after exit processing |
| `abort` | end the program abnormally |
| `spin` | a silent step of the environment: the frame steps again; forever is divergence |
| `callback` | call a function of the program; the frame is suspended and resumes afterwards |
| `none` | the answer's action is not allowed and there is no fallback: the language decides |

A language removes actions by the guarantees of the callee's declaration (the allowed set) and
names the action taken instead of a disallowed one (the fallback). The decoder (`EnvAct.decode`)
is total and onto the allowed set (`EnvAct.decode_onto`); when the fallback is allowed or `none`,
every action it decodes but `none` is allowed (`EnvAct.decode_allowed`); `none` comes only from
the fallback (`EnvAct.decode_none`). One answer decides the action whatever the allowed set, so two
programs that differ only in their guarantees read the environment oracle at the same indices
(docs: effects layer, "Environment actions").

**The model, the step and the resume.** A language gives its environment frame as hooks
(`EnvModel`): the memory effect, the allowed set and its fallback, the boundary checks of the
arguments, the callback targets, the values the answers stand for (a result, a callback's call),
exit processing, and what a callback's result does to the environment. A step (`EnvModel.step`)
runs the boundary checks on the frame's first step, before anything else: their failures are the
language's to decide, and nothing the step does after them hides one. The memory effect may be
absent, when the state does not give the environment the whole memory: then every step is
`unsupported`, after those checks (`EnvModel.step_unsupported`). Otherwise the step runs the
memory effect and the targets, then reads one answer for its
action (`EnvModel.step_eq`, `EnvModel.step_run`): `spin` keeps the frame, `callback` reads a target
answer and returns the call with the frame suspended (`EnvModel.act_callback`, the target among
the targets: `EnvModel.target_mem`, and every target picked by some answer:
`EnvModel.target_onto`), `exit` reads a status answer and hands over to exit
processing. The resume (`EnvModel.resume`) hands a callback's result to the environment, which
acts again, or goes on with exit processing. Three of the decoder's lemmas hold at every model
(`EnvModel.decode_none`, `_ne`, `_onto`). Once the model's fallback is allowed (`FallbackOk`), the
decoded action is allowed (`EnvModel.decode_allowed`); if moreover a callback needs a target
(`CallNeedsTarget`), a callback has a target (`EnvModel.decode_callback`).
-/

namespace FVM

/-! ## The action protocol -/

/-- What an environment step does after its memory effect. -/
inductive EnvAct where
  /-- Return a value to the caller. -/
  | ret
  /-- An exception leaves the call. -/
  | unwind
  /-- End the program with an environment status, after exit processing. -/
  | exit
  /-- End the program abnormally. -/
  | abort
  /-- A silent step: the frame steps again. -/
  | spin
  /-- Call a function of the program; the frame is suspended until it returns. -/
  | callback
  /-- The answer's action is not allowed, and there is no fallback. -/
  | none
  deriving DecidableEq, Repr

namespace EnvAct

/-- The action answer `k` before the allowed set, by `k % 6`. Never `none`
(`ofAnswer_ne_none`). -/
def ofAnswer (k : Nat) : EnvAct :=
  match k % 6 with
  | 1 => .unwind
  | 2 => .exit
  | 3 => .abort
  | 4 => .spin
  | 5 => .callback
  | _ => .ret

theorem ofAnswer_ne_none (k : Nat) : ofAnswer k ≠ .none := by
  unfold ofAnswer; split <;> simp

/-- An answer for every action but `none`. -/
theorem ofAnswer_onto {act : EnvAct} (h : act ≠ .none) : ∃ k, ofAnswer k = act := by
  cases act with
  | ret => exact ⟨0, rfl⟩
  | unwind => exact ⟨1, rfl⟩
  | exit => exact ⟨2, rfl⟩
  | abort => exact ⟨3, rfl⟩
  | spin => exact ⟨4, rfl⟩
  | callback => exact ⟨5, rfl⟩
  | none => exact absurd rfl h

/-- Decode the action answer `k` onto the actions `allowed` accepts: the answer's action if
allowed, else `fallback`. Total, and onto the allowed actions (`decode_onto`). -/
def decode (allowed : EnvAct → Bool) (fallback : EnvAct) (k : Nat) : EnvAct :=
  if allowed (ofAnswer k) then ofAnswer k else fallback

variable {allowed : EnvAct → Bool} {fallback : EnvAct} {k : Nat}

/-- The decoded action is the answer's, which is allowed, or the fallback, the answer's being
disallowed. -/
theorem decode_cases (allowed : EnvAct → Bool) (fallback : EnvAct) (k : Nat) :
    (decode allowed fallback k = ofAnswer k ∧ allowed (ofAnswer k) = true) ∨
      (decode allowed fallback k = fallback ∧ allowed (ofAnswer k) = false) := by
  unfold decode
  cases h : allowed (ofAnswer k) <;> simp

/-- **The decoded action is allowed** (or `none`), when the fallback is (or is `none`). -/
theorem decode_allowed (hfb : fallback ≠ .none → allowed fallback = true)
    (h : decode allowed fallback k ≠ .none) : allowed (decode allowed fallback k) = true := by
  rcases decode_cases allowed fallback k with ⟨he, ha⟩ | ⟨he, _⟩
  · rw [he]; exact ha
  · rw [he] at h ⊢; exact hfb h

/-- `none` comes only from the fallback, the answer's action being disallowed. -/
theorem decode_none (h : decode allowed fallback k = .none) :
    fallback = .none ∧ allowed (ofAnswer k) = false := by
  rcases decode_cases allowed fallback k with ⟨he, _⟩ | ⟨he, ha⟩
  · exact absurd (he ▸ h) (ofAnswer_ne_none k)
  · exact ⟨he ▸ h, ha⟩

/-- A disallowed action other than the fallback is never decoded. -/
theorem decode_ne {act : EnvAct} (h : allowed act = false) (hfb : fallback ≠ act) :
    decode allowed fallback k ≠ act := by
  rcases decode_cases allowed fallback k with ⟨he, ha⟩ | ⟨he, _⟩
  · intro hk; rw [he] at hk; rw [hk] at ha; rw [h] at ha; cases ha
  · rw [he]; exact hfb

/-- **Every allowed action is reachable**: the decoder is onto the allowed set (`none` aside),
whatever the fallback. -/
theorem decode_onto {act : EnvAct} (h : allowed act = true) (hn : act ≠ .none) :
    ∃ k, decode allowed fallback k = act := by
  obtain ⟨k, hk⟩ := ofAnswer_onto hn
  exact ⟨k, by unfold decode; rw [hk, h]; rfl⟩

end EnvAct

/-! ## The environment model -/

/-- A language's environment frame as hooks, in the semantic monad `SemM ε σ E`.
`F` is an environment frame (the call, its arguments, its guarantees), `Fr` a frame of the
language (`frame` embeds `F`), `C` a call, `R` a frame's result, `T` a callback target. The step
(`EnvModel.step`) and the resume (`EnvModel.resume`) are FVM's; the hooks are the language's:
what the environment does to memory, which actions the frame's guarantees allow, the values its
answers stand for, the boundary checks, the callback targets and exit processing. -/
structure EnvModel (ε σ E F Fr C R T : Type) where
  /-- The environment frame as a frame of the language. -/
  frame : F → Fr
  /-- The environment's memory effect in one step (`first`: the frame's first step), which may
  also judge what the environment did; `none` when the state does not give the environment the
  whole memory, and then every step is `unsupported`, after the first step's boundary checks
  (`EnvModel.step_unsupported`). -/
  effect : Option (Bool → F → SemM ε σ E Unit)
  /-- The outcome of a step whose memory effect is not modelled, after its boundary checks. -/
  unsupported : F → ε
  /-- The frame has taken its first step. -/
  started : F → Bool
  /-- The boundary checks of the arguments, on the first step: the frame with its checked
  arguments, marked started. -/
  checks : F → SemM ε σ E F
  /-- The functions the environment may call back, after the memory effect. -/
  targets : F → SemM ε σ E (List T)
  /-- The actions the frame's guarantees allow; `canCall`: some callback target exists. -/
  allowed : F → Bool → EnvAct → Bool
  /-- The action taken instead of a disallowed one. -/
  fallback : F → EnvAct
  /-- `ret`: the frame's result, from the environment's answers. -/
  ret : F → SemM ε σ E R
  /-- `unwind`: the frame's result when an exception leaves the call. -/
  unwind : F → SemM ε σ E R
  /-- `exit` with the status answer: exit processing begins, or the run ends. -/
  exit : F → Nat → SemM ε σ E (Fr ⊕ (R ⊕ (C × Fr)))
  /-- `abort`: the outcome of an abnormal end. -/
  abort : ε
  /-- `callback`: the call of a target, its arguments from the environment's answers. -/
  call : F → T → SemM ε σ E C
  /-- `none`: the outcome when the answer's action is not allowed and there is no fallback (other
  actions may still be allowed). -/
  noAction : F → ε
  /-- The frame is in exit processing, so a result resumes it through `exitResume`. -/
  exiting : F → Bool
  /-- Exit processing goes on after a callee's result. -/
  exitResume : F → R → SemM ε σ E (Fr ⊕ R)
  /-- A callback's result handed to the environment. -/
  receive : F → R → SemM ε σ E Unit

namespace EnvModel

variable {ε σ E F Fr C R T : Type} (M : EnvModel ε σ E F Fr C R T)

/-- The action decoded from answer `k` for frame `e` with callback targets `ts`. -/
def decode (e : F) (ts : List T) (k : Nat) : EnvAct :=
  EnvAct.decode (M.allowed e (!ts.isEmpty)) (M.fallback e) k

/-- The fallback is allowed whenever it is an action. -/
def FallbackOk : Prop := ∀ e c, M.fallback e ≠ .none → M.allowed e c (M.fallback e) = true

/-- No callback without a target. -/
def CallNeedsTarget : Prop := ∀ e, M.allowed e false .callback = false

/-- **A callee ended into the environment frame**: in exit processing, exit processing goes on;
otherwise the result is handed to the environment, which acts again. -/
def resume (e : F) (r : R) : SemM ε σ E (Fr ⊕ R) :=
  if M.exiting e then M.exitResume e r else do
    M.receive e r
    return .inl (M.frame e)

/-! ### The resume -/

/-- The resume outside exit processing: the result is handed to the environment, and the frame
acts again. -/
theorem resume_of_not_exiting {e : F} (h : M.exiting e = false) (r : R) :
    M.resume e r = (M.receive e r >>= fun _ => pure (.inl (M.frame e))) := by
  simp [resume, h]

/-- The resume in exit processing. -/
theorem resume_of_exiting {e : F} (h : M.exiting e = true) (r : R) :
    M.resume e r = M.exitResume e r := by
  simp [resume, h]

/-! ### The decoder's lemmas, at a model -/

/-- The decoded action is allowed (or `none`). -/
theorem decode_allowed (hM : M.FallbackOk) {e : F} {ts : List T} {k : Nat}
    (h : M.decode e ts k ≠ .none) : M.allowed e (!ts.isEmpty) (M.decode e ts k) = true :=
  EnvAct.decode_allowed (hM e _) h

/-- `none` comes only from the fallback. -/
theorem decode_none {e : F} {ts : List T} {k : Nat} (h : M.decode e ts k = .none) :
    M.fallback e = .none :=
  (EnvAct.decode_none h).1

/-- A disallowed action other than the fallback is never taken. -/
theorem decode_ne {e : F} {ts : List T} {k : Nat} {a : EnvAct}
    (h : M.allowed e (!ts.isEmpty) a = false) (hfb : M.fallback e ≠ a) : M.decode e ts k ≠ a :=
  EnvAct.decode_ne h hfb

/-- Every allowed action is taken for some answer. -/
theorem decode_onto {e : F} {ts : List T} {a : EnvAct} (h : M.allowed e (!ts.isEmpty) a = true)
    (hn : a ≠ .none) : ∃ k, M.decode e ts k = a :=
  EnvAct.decode_onto h hn

/-- A callback has a target. -/
theorem decode_callback (hM : M.FallbackOk) (hC : M.CallNeedsTarget) {e : F} {ts : List T}
    {k : Nat} (h : M.decode e ts k = .callback) : ts ≠ [] := by
  intro hts
  subst hts
  have ha := M.decode_allowed hM (e := e) (ts := []) (k := k) (by rw [h]; decide)
  rw [h] at ha
  simp [hC e] at ha

/-- The callback target that answer `k` picks among `ts`: the answer modulo the number of targets
indexes them, so an answer below that number picks its own index (`target_of_lt`) and every target
is picked by some answer (`target_onto`). -/
def target [Inhabited T] (ts : List T) (k : Nat) : T := ts.getD (k % ts.length) default

/-- The target a callback calls is one of the targets. -/
theorem target_mem [Inhabited T] {ts : List T} (h : ts ≠ []) (k : Nat) : target ts k ∈ ts := by
  have hl : 0 < ts.length := by cases ts with | nil => exact absurd rfl h | cons _ _ => simp
  rw [target, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hl),
    Option.getD_some]
  exact List.getElem_mem _

/-- An answer below the number of targets picks the target at its index. -/
theorem target_of_lt [Inhabited T] {ts : List T} {k : Nat} (h : k < ts.length) :
    target ts k = ts[k] := by
  rw [target, Nat.mod_eq_of_lt h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]

/-- **Every target is called back for some answer**: the pick is onto the targets, by an answer
below their number. -/
theorem target_onto [Inhabited T] {ts : List T} {t : T} (h : t ∈ ts) :
    ∃ k < ts.length, target ts k = t := by
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem h
  exact ⟨k, hk, (target_of_lt hk).trans he⟩

variable [HasTicks σ] [Inhabited T]

/-- The step after its action is decoded: `ret` and `unwind` end the frame with a result; `exit`
reads a status answer and hands over to exit processing; `abort` and `none` are outcomes; `spin`
keeps the frame; `callback` reads a target answer, and returns the call with the environment frame
suspended. -/
def act (e : F) (ts : List T) : EnvAct → SemM ε σ E (Fr ⊕ (R ⊕ (C × Fr)))
  | .ret => do return .inr (.inl (← M.ret e))
  | .unwind => do return .inr (.inl (← M.unwind e))
  | .exit => do M.exit e (← chooseEnv)
  | .abort => throw M.abort
  | .spin => pure (.inl (M.frame e))
  | .callback => do
    let t := target ts (← chooseEnv)
    return .inr (.inr (← M.call e t, M.frame e))
  | .none => throw (M.noAction e)

/-- **One step of an environment frame**: the boundary checks on the first step; then
`unsupported` without a memory effect; otherwise the memory effect, the callback targets, then one
action, decoded from one environment answer (`step_eq`). The checks come first, so that a refusal
of the step never hides what they decide. -/
def step (e : F) : SemM ε σ E (Fr ⊕ (R ⊕ (C × Fr))) := do
  let first := !M.started e
  let e ← if !first then pure e else M.checks e
  match M.effect with
  | none => throw (M.unsupported e)
  | some eff => do
    eff first e
    let ts ← M.targets e
    M.act e ts (M.decode e ts (← chooseEnv))

/-- The step before its action: the boundary checks on the first step, the memory effect `eff`,
the callback targets. -/
def prepare (eff : Bool → F → SemM ε σ E Unit) (e : F) : SemM ε σ E (F × List T) := do
  let first := !M.started e
  let e ← if !first then pure e else M.checks e
  eff first e
  return (e, ← M.targets e)

/-! ### The step's equations -/

@[simp] theorem act_ret (e : F) (ts : List T) :
    M.act e ts .ret = (M.ret e >>= fun r => pure (.inr (.inl r))) := rfl
@[simp] theorem act_unwind (e : F) (ts : List T) :
    M.act e ts .unwind = (M.unwind e >>= fun r => pure (.inr (.inl r))) := rfl
@[simp] theorem act_exit (e : F) (ts : List T) :
    M.act e ts .exit = (chooseEnv >>= M.exit e) := rfl
@[simp] theorem act_abort (e : F) (ts : List T) : M.act e ts .abort = throw M.abort := rfl
/-- **`spin` keeps the frame.** -/
@[simp] theorem act_spin (e : F) (ts : List T) :
    M.act e ts .spin = pure (.inl (M.frame e)) := rfl
/-- **`callback` suspends the environment frame and returns a call** of a target chosen by one
answer. -/
@[simp] theorem act_callback (e : F) (ts : List T) :
    M.act e ts .callback = (chooseEnv >>= fun k =>
      M.call e (target ts k) >>= fun c => pure (.inr (.inr (c, M.frame e)))) :=
  rfl
@[simp] theorem act_none (e : F) (ts : List T) : M.act e ts .none = throw (M.noAction e) := rfl

/-- **An unsupported memory hook makes the step unsupported**, after the boundary checks of the
frame's first step. -/
theorem step_unsupported (h : M.effect = none) (e : F) :
    M.step e =
      ((if M.started e then pure e else M.checks e) >>= fun e => throw (M.unsupported e)) := by
  unfold step; rw [h]; cases M.started e <;> rfl

/-- **The step of a started frame without a memory effect is unsupported at once.** -/
theorem step_unsupported_started (h : M.effect = none) {e : F} (hs : M.started e = true) :
    M.step e = throw (M.unsupported e) := by
  rw [step_unsupported M h, hs]; rfl

/-- **The step reads one answer for its action, after the effect**: the step is its preparation
(`prepare`), then one environment answer, decoded into the action. -/
theorem step_eq {eff : Bool → F → SemM ε σ E Unit} (h : M.effect = some eff) (e : F) :
    M.step e = (M.prepare eff e >>= fun p => chooseEnv >>= fun k =>
      M.act p.1 p.2 (M.decode p.1 p.2 k)) := by
  unfold step prepare; rw [h]
  cases M.started e <;> simp

/-- The step's run: after the preparation ends in state `s'`, the action is decoded from the
environment oracle at its counter in `s'`, and the counter advances. -/
theorem step_run {eff : Bool → F → SemM ε σ E Unit} (h : M.effect = some eff) (e : F)
    (o : Orc) (s : σ) :
    (M.step e).run o s = ((M.prepare eff e).run o s >>= fun q => match q with
      | (.ok p, s') =>
        (M.act p.1 p.2 (M.decode p.1 p.2 (o.get .env (HasTicks.tick s' .env)))).run o
          (HasTicks.bump s' .env)
      | (.error x, s') => pure (.error x, s')) := by
  rw [step_eq M h, SemM.run_bind]
  congr 1; funext q; obtain ⟨r, s'⟩ := q
  cases r with
  | error x => rfl
  | ok p =>
    simp only [SemM.run_bind]
    exact pure_bind _ _

end EnvModel

end FVM
