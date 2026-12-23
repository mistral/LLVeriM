import Equiv.Whole.ArgvStrAccessFreeEnter

/-!
# `leave` and `vaNoteCall` keep the fast path

Two pieces of `FreeArms.fnStep` for `AccessFreeStmt` (ArgvStrAccessFree.lean):
`keepsFree_leave` (a function's return: `vaExit`, the return checks, `exitParams`
through `checkFinalize`, and `popFrame`) and `keepsFree_vaNoteCall` (a variadic call notes its
extra arguments on the caller's activation).

Both hold with no premise, for any function, scope, result, type, code and arguments:
- `Act.vaSetCall` changes only `vaCall`, so the activations' `mem` stays `readwrite`;
- `popFrame` drops the innermost activation (`setActs acts.tail`);
- `checkFinalize` sets the outer activations to their exit view (`readwrite`) and puts the
  innermost one back with `Act.unexit`, which restores the rights of the original list, so it
  keeps the fast path from a state on it (`FixesFrom.get_bind`), though it does not `Fixes afProj`;
- `vaExit` and the return checks only read.

Rule 6 is in `ArgvStrAccessFreeLeaveExamples.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Ops

/-- `FixesFrom f v` is closed under the monad's structure. -/
instance fixesFrom_closed {ε σ E β : Type} (f : σ → β) (v : β) :
    SemM.Closed (ε := ε) (E := E) (fun _ x => FixesFrom f v x) where
  pure _ := FixesFrom.of_fixes (Fixes.pure' _)
  bind hx hf := FixesFrom.bind hx hf

theorem keepsFree_forIn {α β : Type} {xs : List α} {b : β} {g : α → β → M (ForInStep β)}
    (hg : ∀ x b, KeepsFree (g x b)) : KeepsFree (forIn xs b g) :=
  SemM.Closed.forIn (Φ := fun _ x => KeepsFree x) hg xs b

/-- An update of the activations alone keeps the fast path when every new activation is
`readwrite`, and, when the state has an `errno` object, `readwrite` on it too (LLVM2Lean
`IR/Sem/State.lean`). -/
theorem accessFree_setActs {s : St} {l : List Act} (h : s.accessFree = true)
    (hl : ∀ a ∈ l, a.mem = .readwrite)
    (he : s.addrs.errno = none ∨ ∀ a ∈ l, a.errnomem = .readwrite) :
    (s.setActs l).accessFree = true := by
  rw [accessFree_iff] at h ⊢
  exact ⟨h.1, hl, he⟩

/-- `Act.vaSetCall` writes only `vaCall`: any property of the activations' other fields stays. -/
theorem vaSetCall_all {v : Option (List (Ty × Option (Nat × Nat)))} (P : Act → Prop)
    (hP : ∀ a : Act, P a → P { a with vaCall := v }) :
    ∀ {l : List Act}, (∀ a ∈ l, P a) → ∀ a ∈ Act.vaSetCall v l, P a
  | [], _, _, h => by simp [Act.vaSetCall] at h
  | b :: l, hl, a, h => by
    simp only [Act.vaSetCall, List.mem_cons] at h
    rcases h with rfl | h
    · exact hP b (hl b List.mem_cons_self)
    · exact hl a (List.mem_cons_of_mem _ h)

theorem vaSetCall_mem {v : Option (List (Ty × Option (Nat × Nat)))} {l : List Act}
    (hl : ∀ a ∈ l, a.mem = .readwrite) : ∀ a ∈ Act.vaSetCall v l, a.mem = .readwrite :=
  vaSetCall_all (fun a => a.mem = .readwrite) (fun _ h => h) hl

theorem vaSetCall_errnomem {v : Option (List (Ty × Option (Nat × Nat)))} {l : List Act}
    (hl : ∀ a ∈ l, a.errnomem = .readwrite) :
    ∀ a ∈ Act.vaSetCall v l, a.errnomem = .readwrite :=
  vaSetCall_all (fun a => a.errnomem = .readwrite) (fun _ h => h) hl

theorem unexit_mem :
    ∀ {l l' : List Act}, (∀ a ∈ l, a.mem = .readwrite) → (∀ a ∈ l', a.mem = .readwrite) →
      ∀ a ∈ Act.unexit l l', a.mem = .readwrite
  | b :: l, b' :: l', hl, hl', a, h => by
    simp only [Act.unexit, List.mem_cons] at h
    rcases h with rfl | h
    · exact hl b List.mem_cons_self
    · exact unexit_mem (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (fun x hx => hl' x (List.mem_cons_of_mem _ hx)) a h
  | [], l', _, hl', a, h => by simp only [Act.unexit] at h; exact hl' a h
  | _ :: _, [], _, hl', a, h => by simp only [Act.unexit] at h; exact hl' a h

/-- `Act.unexit` restores `errnomem` as it restores `mem` (LLVM2Lean
`IR/Sem/State.lean`). -/
theorem unexit_errnomem :
    ∀ {l l' : List Act}, (∀ a ∈ l, a.errnomem = .readwrite) →
      (∀ a ∈ l', a.errnomem = .readwrite) → ∀ a ∈ Act.unexit l l', a.errnomem = .readwrite
  | b :: l, b' :: l', hl, hl', a, h => by
    simp only [Act.unexit, List.mem_cons] at h
    rcases h with rfl | h
    · exact hl b List.mem_cons_self
    · exact unexit_errnomem (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (fun x hx => hl' x (List.mem_cons_of_mem _ hx)) a h
  | [], l', _, hl', a, h => by simp only [Act.unexit] at h; exact hl' a h
  | _ :: _, [], _, hl', a, h => by simp only [Act.unexit] at h; exact hl' a h

variable [Who]

omit [Who] in
/-- **`vaNoteCall` keeps the fast path**: it writes only `vaCall` of the innermost activation. -/
theorem keepsFree_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    KeepsFree (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall
  split
  · split
    · exact keepsFree_modify fun s h => accessFree_setActs h
        (vaSetCall_mem ((accessFree_iff s).1 h).2.1)
        ((accessFree_errno h).imp_right vaSetCall_errnomem)
    · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.pure' _)

omit [Who] in
theorem keepsFree_vaExit (fn : Func) : KeepsFree (vaExit fn : M Unit) := by
  unfold vaExit; kf_steps

/-- `accessFree` together with the `errno` object: what `checkFinalize`'s steps keep, so that its
last step, which restores the activations' rights, sees the `errno` object of the state it read. -/
def afE (s : St) : Bool × Option Ptr := (s.accessFree, s.addrs.errno)

omit [Who] in
/-- A `get` whose continuation keeps `accessFree` and the `errno` object it read keeps the fast
path. -/
theorem keepsFree_get_bind_errno {α : Type} {g : St → M α}
    (hg : ∀ s, s.accessFree = true → FixesFrom afE (true, s.addrs.errno) (g s)) :
    KeepsFree (get >>= g) := by
  intro o s l r s' hv h
  rw [SemM.run_bind] at h
  have : (get : M St).run o s = .ret [] (.ok s, s) := rfl
  rw [this] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact congrArg Prod.fst (hg s hv o s l r s' (by simp [afE, hv]) h)

omit [Who] in
theorem afE_checkEffect {e : Option Ptr} {p : PPtr} {n : Nat} {write defer : Bool} :
    FixesFrom afE (true, e) (checkEffect p n write defer : M (List Nat)) := by
  intro o s l r s' hv hr
  have hf : s.accessFree = true := congrArg Prod.fst hv
  rw [run_checkEffect_free hf] at hr
  cases hr; exact hv

omit [Who] in
theorem afE_modify {e : Option Ptr} {g : St → St}
    (hg : ∀ s, s.accessFree = true → s.addrs.errno = e → (g s).accessFree = true ∧
      (g s).addrs.errno = e) :
    FixesFrom afE (true, e) (modify g : M Unit) := by
  intro o s l r s' hv hr
  have : (modify g : M Unit).run o s = .ret [] (.ok (), g s) := rfl
  rw [this] at hr
  simp only [T.ret.injEq, Prod.mk.injEq] at hr
  simp only [afE, Prod.mk.injEq] at hv
  rw [← hr.2.2]
  obtain ⟨h1, h2⟩ := hg s hv.1 hv.2
  simp [afE, h1, h2]

omit [Who] in
/-- **`checkFinalize` keeps the fast path**: it sets the activations below the innermost one to
their exit view (`readwrite`), judges the exit write (`checkEffect`, the fast path's, a no-op), and
puts the innermost one back on top of the rest's rights (`Act.unexit`, LLVM2Lean
`IR/Sem/Frame.lean`). No step writes `addrs`, so the last one sees the `errno` object
of the state `get` read (`IR/Sem/State.lean:1365-1367`). -/
theorem keepsFree_checkFinalize (pr : ParamShadow) (x : Option Val) :
    KeepsFree (checkFinalize pr x : M Unit) := by
  unfold checkFinalize
  split
  · refine keepsFree_get_bind_errno fun s hs => ?_
    split
    · rename_i a rest hacts
      have hrw := ((accessFree_iff s).1 hs).2.1
      have hew := accessFree_errno hs
      rw [hacts] at hrw hew
      repeat' (first
        | exact FixesFrom.of_fixes (Fixes.pure' _)
        | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
        | (dsimp only; done)
        | (dsimp only)
        | split)
      · refine afE_modify fun t h he => ⟨accessFree_setActs h (fun b hb => by
          simp only [List.mem_map] at hb
          obtain ⟨c, -, rfl⟩ := hb
          rfl) (.inr fun b hb => by
          simp only [List.mem_map] at hb
          obtain ⟨c, -, rfl⟩ := hb
          rfl), he⟩
      · exact SemM.Closed.forIn (Φ := fun _ x => FixesFrom afE (true, s.addrs.errno) x)
          (fun _ _ => by
            rw [show ∀ {α : Type} (y : M α), Functor.discard y = y >>= fun _ => pure () from
              fun y => map_eq_pure_bind _ y, bind_assoc]
            exact FixesFrom.bind afE_checkEffect fun _ => FixesFrom.of_fixes (Fixes.pure' _)) _ _
      · refine afE_modify fun t h he => ⟨accessFree_setActs h (fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hrw _ List.mem_cons_self
          · exact unexit_mem (fun c hc => hrw c (List.mem_cons_of_mem _ hc))
              ((accessFree_iff t).1 h).2.1 b hb) (by
          rcases hew with hn | hew
          · exact .inl (he.trans hn)
          · rcases accessFree_errno h with ht | ht
            · exact .inl ht
            · exact .inr fun b hb => by
                rcases List.mem_cons.mp hb with rfl | hb
                · exact hew _ List.mem_cons_self
                · exact unexit_errnomem (fun c hc => hew c (List.mem_cons_of_mem _ hc)) ht b hb),
          he⟩
    · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.pure' _)

theorem keepsFree_finalizeInit (i : Nat) (x : Option Val) :
    KeepsFree (finalizeInit i x : M Unit) := by
  unfold finalizeInit
  refine FixesFrom.get_bind fun s _ => ?_
  kf_steps
  exact keepsFree_checkFinalize _ _

theorem keepsFree_poisonRecorded (i : Nat) (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    KeepsFree (poisonRecorded i a unwind x : M Unit) := by
  unfold poisonRecorded poisonArg
  refine KeepsFree.of_afProj ?_
  refine Fixes.bind (Fixes.afProj_of_nonHeap Fixes.get') fun _ => ?_
  split
  · exact Fixes.afProj_of_nonHeap (fixes_unsupported _)
  · refine Fixes.bind (Fixes.forIn_list fun _ _ => ?_) fun _ => Fixes.pure' _
    dsimp only
    af_fixes

/-- `kf_steps` with this file's lemmas, through `do`'s join points. -/
local macro "kf_leave" : tactic => `(tactic| repeat' (first
    | exact keepsFree_poisonRecorded _ _ _ _
    | exact keepsFree_finalizeInit _ _
    | exact keepsFree_popFrame
    | exact keepsFree_vaExit _
    | with_reducible exact keepsFree_checkEffect
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsFree.map ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsFree.of_afProj ?_; af_fixes; done)))

theorem keepsFree_exitParams (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), KeepsFree (exitParams fin unwind arg ps i : M Unit)
  | [], _ => FixesFrom.of_fixes (Fixes.pure' _)
  | a :: as, i => by
    have ih := keepsFree_exitParams fin unwind arg as (i + 1)
    unfold exitParams poisonParam
    kf_leave
    all_goals exact ih

/-- **`leave` keeps the fast path**, for any function, scope and result: `vaExit` and the
return checks only read; `exitParams` writes the heap, or the activations through
`checkFinalize`, which restores their rights; `popFrame` drops the innermost activation. -/
theorem keepsFree_leave (fn : Func) (ρ : Env) (r : Ret) :
    KeepsFree (leave fn ρ r : M StepRes) := by
  unfold leave
  kf_leave
  all_goals exact keepsFree_exitParams _ _ _ _ _

end Equiv.Whole.ArgvStrEq
