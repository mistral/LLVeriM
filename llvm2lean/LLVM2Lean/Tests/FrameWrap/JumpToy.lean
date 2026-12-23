import LLVM2Lean.FrameWrap.Jump
import LLVM2Lean.FrameWrap.StepConj

/-!
# A toy that jumps: the wrapper's hooks carry a jump across a frame

The wrapper is not vacuous: in a two-function toy, `main` saves, then calls `g`, which jumps with
4; `g`'s frame ends with the jump, `main`'s `resume` sees it first, `arrive` finds the record and
resumes `main` at its saving call with 4, and `main` returns 40. A fuel-bounded run of the wrapped
machine at a fixed oracle computes it by `rfl` (`toy_run`), and a jump whose activation has
returned reaches the root instead (`toy_stale`).

The jump-free hypothesis is not vacuous either (`toy_jumpFreeOn`): in the same toy, where `main`
reaches a primitive, the functions `k` and `h` (`k` calls `h`, neither reaches a primitive) satisfy
`JumpFreeOn F H QT PT` with `QT` the calls of `k` and `h` and `PT` their frames, so the refinements
of `LLVM2Lean.FrameWrap.Jump` apply to those calls. The form quantified over every call that names
no primitive holds of no frame predicate here (`toy_noPrim_vacuous`). With no primitive at all
(`H0`), the equation and the event-step simulation apply as they are.
-/

namespace FrameWrapTests.JumpToy

open FVM FVM.SemM FrameWrap

/-- The toy's calls: a function, the saving call, a jump with the value `v`. -/
inductive TCall where
  | fn (f : Nat)
  | save
  | jump (v : Nat)

/-- A frame: the function, the position, the last call's result. -/
structure TFr where
  f : Nat
  pc : Nat
  acc : Nat

/-- The state: the next token, and the buffer (the token the saving call wrote). -/
abbrev TSt := Nat × Nat

abbrev TM := SemM Unit TSt Nat

/-- The plain toy. `main` (0): save; if it returned 0, call `g`, else return 10 times its
value. `g` (1): jump with 4. `stale` (2): save, then return. `main2` (3): call `stale`, then
call `g`. `k` (4): call `h`, then return its result plus 1. `h` (5): return 7. -/
def F : FrameSem TM TCall TFr Nat where
  init
    | .fn f => pure ⟨f, 0, 0⟩
    | _ => pure ⟨99, 0, 0⟩
  fstep fr := match fr.f, fr.pc with
    | 0, 0 => pure (.inr (.inr (.save, fr)))
    | 0, _ => if fr.acc = 0 then pure (.inr (.inr (.fn 1, fr))) else pure (.inr (.inl (fr.acc * 10)))
    | 1, _ => pure (.inr (.inr (.jump 4, fr)))
    | 2, 0 => pure (.inr (.inr (.save, fr)))
    | 2, _ => pure (.inr (.inl 0))
    | 3, 0 => pure (.inr (.inr (.fn 2, fr)))
    | 3, _ => pure (.inr (.inr (.fn 1, fr)))
    | 4, 0 => pure (.inr (.inr (.fn 5, fr)))
    | 4, _ => pure (.inr (.inl (fr.acc + 1)))
    | 5, _ => pure (.inr (.inl 7))
    | _, _ => pure (.inr (.inl 0))
  resume fr r := pure (.inl ⟨fr.f, fr.pc + 1, r⟩)

/-- Land in `susp` (suspended at its saving call) with `v`, keeping the records `a`. -/
def land (susp : TFr) (a : List (Nat × TFr)) (v : Nat) : TM (TFr × List (Nat × TFr)) := do
  match ← F.resume susp v with
  | .inl fr => pure (fr, a)
  | .inr _ => pure (susp, a)

/-- The toy's hooks: an activation's records are `(token, suspended frame)` pairs. -/
def H : JumpHooks TM TCall TFr Nat (Nat × Nat) (List (Nat × TFr)) where
  fresh := []
  prim
    | .save => some fun susp a => do
        let (n, _) ← get
        set ((n + 1, n) : TSt)
        return .inl (← land susp ((n, susp) :: a) 0)
    | .jump v => some fun _ a => do
        let (_, tok) ← get
        match a.find? (·.1 == tok) with
        | some (_, rec) => return .inl (← land rec a v)
        | none => return .inr (.inr (tok, v))
    | .fn _ => none
  arrive _ a j := match a.find? (·.1 == j.1) with
    | some (_, rec) => .inl <$> land rec a j.2
    | none => pure (.inr j)
  pre _ a := pure a

/-- The wrapped machine at a fixed oracle, for at most `n` steps. -/
def runFuel {ε σ E C Fr R : Type} (G : FrameSem (SemM ε σ E) C Fr R) (o : Orc) :
    Nat → MState C Fr R → σ → Option (Except ε R × σ)
  | 0, _, _ => none
  | n + 1, s, st => match (mstep G s).run o st with
    | .ret _ (.ok (.inl s'), st') => runFuel G o n s' st'
    | .ret _ (.ok (.inr r), st') => some (.ok r, st')
    | .ret _ (.error e, st') => some (.error e, st')
    | .div _ => none

/-- An oracle (the toy reads none). -/
def o₀ : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- **The jump lands**: `main` returns 40 (the saving call's second return gives 4), one token
used. -/
theorem toy_run : runFuel (withJump F H) o₀ 20 (.call (.fn 0) []) (0, 0) =
    some (.ok (.inl 40), (1, 0)) := by
  rfl

/-- **A stale jump** (the activation that saved has returned) passes every frame and leaves the
call as a jump, which a language's root makes an error. -/
theorem toy_stale : runFuel (withJump F H) o₀ 20 (.call (.fn 3) []) (0, 0) =
    some (.ok (.inr (0, 4)), (1, 0)) := by
  rfl

/-! ## The hypothesis holds where a primitive is reachable elsewhere -/

/-- The calls of the jump-free part: `k` and `h`, a set closed under the call graph (`k` calls `h`,
`h` calls nothing) that holds no primitive. -/
def QT (c : TCall) : Prop := c = .fn 4 ∨ c = .fn 5

/-- The frames of `k` and `h`. -/
def PT (fr : TFr) : Prop := fr.f = 4 ∨ fr.f = 5

/-- **The jump-free hypothesis holds on `k` and `h`** although `main` reaches a primitive
(`toy_run`):
`withJump_frameRefinedBy` and its corollaries apply to the calls `QT`. -/
theorem toy_jumpFreeOn : JumpFreeOn F H QT PT where
  prim c hc := by rcases hc with rfl | rfl <;> rfl
  pre _ _ := rfl
  init c hc := by
    rcases hc with rfl | rfl
    · exact ensures_pure (Or.inl rfl)
    · exact ensures_pure (Or.inr rfl)
  fstep fr hP := by
    obtain ⟨f, pc, acc⟩ := fr
    rcases hP with hf | hf <;> simp only at hf <;> subst hf
    · cases pc
      · exact ensures_pure ⟨Or.inr rfl, Or.inl rfl⟩
      · exact ensures_pure trivial
    · exact ensures_pure trivial
  resume _ _ hP := ensures_pure hP

/-- **The earlier hypothesis is vacuous here**: over every call that names no primitive, `main`'s
first frame must qualify, and its first step names the saving call. -/
theorem toy_noPrim_vacuous (P : TFr → Prop) : ¬ JumpFreeOn F H (fun c => H.prim c = none) P := by
  intro h
  have h0 : P ⟨0, 0, 0⟩ := h.init (.fn 0) rfl o₀ (0, 0) [] ⟨0, 0, 0⟩ (0, 0) rfl
  have h1 := h.fstep ⟨0, 0, 0⟩ h0 o₀ (0, 0) [] (.inr (.inr (.save, ⟨0, 0, 0⟩))) (0, 0) rfl
  exact nomatch h1.1

/-- `k` runs through the wrapper as through the plain toy: `8`, the state untouched. -/
theorem toy_free_run : runFuel (withJump F H) o₀ 20 (.call (.fn 4) []) (0, 0) =
    some (.ok (.inl 8), (0, 0)) := by
  rfl

/-! ## No primitive: the equation and the event-step simulation -/

/-- Hooks that name no primitive and keep no state. -/
def H0 : JumpHooks TM TCall TFr Nat Unit Unit where
  fresh := ()
  prim _ := none
  arrive _ _ j := pure (.inr j)
  pre _ a := pure a

/-- Transparency as an equation on the toy: `k`'s wrapped call is its plain call. -/
example : callBig (withJump F H0) (.fn 4) = Sum.inl <$> callBig F (.fn 4) :=
  callBig_withJump_noPrim F H0 (fun _ => rfl) (fun _ => rfl) _

/-- The event step of the wrapped toy simulates the plain one at every oracle. -/
example (o : Orc) :
    StepConj (SemM.machineStep F o) (SemM.machineStep (withJump F H0) o) (liftCfg H0.fresh)
      liftEnd :=
  machineStep_withJump_noPrim F H0 (fun _ => rfl) (fun _ => rfl) o

end FrameWrapTests.JumpToy
