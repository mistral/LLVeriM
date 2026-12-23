import Equiv.Whole.ArgvStrChainCallExamples
import Equiv.Whole.ArgvStrLockExamples

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# argc-drop C, case 4: rule 6 at mainargs.ll's start step

`machineT_init_fn` (ChainCase4's `.call c st, c.code = .fn g` arm)
at the **start** configuration of a real argc run, `st = rootStack`. The program is corpus
`stage0/fidelity/mainargs.ll` (`@main(i32 %argc, ptr %argv)`, `ret i32 %argc`), the oracle is
`ArgvStrSimExamples.oM` (`oracleOf6`'s shape: `initModule`'s two answers, then `argv`'s two answers
`argvLow` and `argvLow + 2^33`), and the set-up is `mainSetupG mainargsM 0 (argcArgsL "todo")`
(`LockEx.start?`). Every run fact is checked by kernel evaluation (`startFnB`, `derefB`,
`startInlB`).

**Instance**
* `ma_start_fn`: the start configuration is `.call ⟨.fn g, vs, tys, {}⟩ rootStack` at `s` (so it
  is `ReachL` and in `ChainCase4`), and `machineT_init_fn`'s premises hold there: `entryOKr`,
  `rootsNeeded … = false`, `ArgsOKrP6 … true` (`%argc` an integer, `%argv` a pointer into the live
  `argv` block, no attributes) and `NorecOK`. The machine enters `@main`'s block 0 with
  `runFr g 0 0 vs.toArray` above `rootStack`, at `enterSt`.

**Mutation**
* `maDeref_not_entered` (`hA : ArgsOKrP6 …` is load-bearing): with `%argv` made
  `dereferenceable(17)` (the `argv` block holds 2 pointers, 16 bytes), the same start configuration
  is reached, but its argument pair fails `PtrArgOK`'s dereference check, and the machine's step is
  an error, not a continuing `.inl` step. The control `maDeref16_enters` (`dereferenceable(16)`, the
  block's size) still continues, so the bound is exact.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.ChainCallStartExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (start? reach_start)
open Equiv.Whole.ExamplesRunF1 (mainargsM)
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6ArgsW (ArgsOKrP6)

/-! ## Entry checks by evaluation -/

/-- A pointer argument with provenance under `ptrOK` attributes and none of `nonnull`, `align`
and `dereferenceable(_or_null)`, into a block of `m`: `PtrArgOK`'s checks are vacuous there. -/
def ptrArgB (m : Mem) (v : Val) (a : ParamAttrs) : Bool :=
  a.ptrOK && !a.nonnull && a.align.isNone && max a.deref a.derefOrNull == 0 &&
  match v with
  | .ptr (.val p) => (m.addrOf p).isSome
  | _ => false

theorem argOK_of_ptrArgB {m : Mem} {v : Val} {a : ParamAttrs} (h : ptrArgB m v a = true) :
    ArgOK m v a := by
  unfold ptrArgB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hok, hnn⟩, hal⟩, hd⟩, hv⟩ := h
  split at hv
  · rename_i p
    obtain ⟨ad, had⟩ := Option.isSome_iff_exists.1 hv
    have hn : a.nonnull = true → ad ≠ 0 := fun h => by rw [hnn] at h; cases h
    have ha : ∀ k, a.align = some k → m.alignedAt (.val p) k = true := fun k hk => by
      rw [hal] at hk; cases hk
    exact Or.inr ⟨hok, p, rfl, ⟨ad, had, hn, ha⟩, Or.inl hd⟩
  · cases hv

/-- Every argument passes its entry check: an integer by `argOK`, a pointer by `ptrArgB`. -/
def argsEntryB (m : Mem) (ps : List (Val × ParamAttrs)) : Bool :=
  ps.all fun x => argOK x.1 x.2.forEntry || ptrArgB m x.1 x.2.forEntry

theorem argsOKrP6_of_argsEntryB {m : Mem} {ps : List (Val × ParamAttrs)}
    (h : argsEntryB m ps = true) : ArgsOKrP6 m ps true := by
  intro x hx
  have hx' := List.all_eq_true.1 h x hx
  simp only [Bool.or_eq_true] at hx'
  rcases hx' with h1 | h1
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (argOK_of_ptrArgB h1)

/-- The start configuration of the argc run of `@main` is a pending call of a defined function at
the empty site above `rootStack`, and `machineT_init_fn`'s premises hold there. -/
def startFnB (m : Module) (file : String) (o : Orc) : Bool :=
  match start? m file o with
  | some (.call t [.env e], s) =>
    decide (e = EnvFrame.start) &&
    match t.code with
    | .fn g => match m.funcs[g]? with
      | some fng => decide (t.site = ({} : FnAttrs)) && entryOKr {} fng t.args {} &&
          !rootsNeeded {} fng {} t.args &&
          argsEntryB s.mem (argPairs fng.paramAttrs t.args) && decide (g ∉ s.active)
      | none => false
    | _ => false
  | _ => false

theorem ma_startFnB : startFnB mainargsM "todo" oM = true := by decide +kernel

/-! ## Instance: the start step enters `@main` -/

/-- **Instance** (`machineT_init_fn` at mainargs.ll's start, `st = rootStack`): the argc set-up at
`oM` returns `@main`'s pending call above `rootStack`. That configuration is reached and in
`ChainCase4`'s `.fn` arm. `entryOKr`, `rootsNeeded … = false`, `ArgsOKrP6 … true` and `NorecOK`
hold there, and `machineT_init_fn` gives the machine's next configuration: `@main` at block 0 with
its arguments as registers, above `rootStack`, at `enterSt {} g (fng.attrs.meet {}) s`. -/
theorem ma_start_fn : ∃ g vs tys s fng,
    start? mainargsM "todo" oM = some (.call ⟨.fn g, vs, tys, {}⟩ rootStack, s) ∧
    ReachL mainargsM 0 (argcArgsL "todo") oM (.call ⟨.fn g, vs, tys, {}⟩ rootStack, s) ∧
    ChainCase4 mainargsM (.call ⟨.fn g, vs, tys, {}⟩ rootStack, s) ∧
    mainargsM.funcs[g]? = some fng ∧ entryOKr {} fng vs {} = true ∧
    rootsNeeded {} fng {} vs = false ∧ ArgsOKrP6 s.mem (argPairs fng.paramAttrs vs) true ∧
    NorecOK mainargsM g s ∧
    machineT {} mainargsM oM (.call ⟨.fn g, vs, tys, {}⟩ rootStack, s) =
      .ret [] (.inl (.exec (.fn (runFr g 0 0 vs.toArray)) rootStack,
        (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s))) := by
  have h := ma_startFnB
  unfold startFnB at h
  split at h
  · rename_i t e s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨he, h⟩ := h
    subst he
    split at h
    · rename_i g hc
      split at h
      · rename_i fng hg
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hsite, hok⟩, hrn⟩, hA⟩, hna⟩ := h
        obtain ⟨code, vs, tys, site⟩ := t
        simp only at hc hsite hok hrn hA
        subst hc hsite
        have hst : start? mainargsM "todo" oM = some (.call ⟨.fn g, vs, tys, {}⟩ rootStack, s) :=
          hs
        have hA' := argsOKrP6_of_argsEntryB hA
        have hnr : NorecOK mainargsM g s := NorecOK.of_not_mem hna
        exact ⟨g, vs, tys, s, fng, hst, reach_start hst, Or.inr ⟨_, _, g, rfl, rfl⟩, hg, hok,
          hrn, hA', hnr, machineT_init_fn hg hok hrn hA' hnr⟩
      · cases h
    · cases h
  · cases h

/-! ## Mutation: `%argv` made `dereferenceable(17)` -/

/-- mainargs.ll with `@main`'s (function 0) second parameter `%argv` made `dereferenceable(n)`. -/
def maDerefM (n : Nat) : Module :=
  { mainargsM with funcs := mainargsM.funcs.modify 0 (fun fn =>
      { fn with paramAttrs := fn.paramAttrs.modify 1 (fun a => { a with deref := n }) }) }

/-- The start configuration is `@main`'s pending call above `rootStack`, `%argv`'s pair fails the
dereference check, and the machine's step is an error. -/
def derefB (m : Module) (file : String) (o : Orc) : Bool :=
  match start? m file o with
  | some (.call t st, s) =>
    (match t.code with
     | .fn g => match m.funcs[g]? with
       | some fng => match (argPairs fng.paramAttrs t.args)[1]? with
         | some (Val.ptr (PPtr.val p), a) =>
           decide (max a.forEntry.deref a.forEntry.derefOrNull = 17) &&
           (match s.mem.check p 17 1 .read with
            | .ok _ => false
            | .error _ => true)
         | _ => false
       | none => false
     | _ => false) &&
    (match machineT {} m o (.call t st, s) with
     | .ret _ (.inr (.error _, _)) => true
     | _ => false)
  | _ => false

theorem maDeref_derefB : derefB (maDerefM 17) "todo" oM = true := by decide +kernel

/-- **Mutation** (`machineT_init_fn`'s `hA : ArgsOKrP6 …` is load-bearing): in mainargs.ll with
`%argv` made `dereferenceable(17)`, the argc set-up still reaches `@main`'s pending call, but the
check `PtrArgOK` makes of `%argv` (17 readable bytes) fails on the 16-byte `argv` block, and the
machine's step is not a continuing one: entering `@main` is refused. -/
theorem maDeref_not_entered : ∃ t st s g fng, ∃ (p : Ptr) (a : ParamAttrs),
    start? (maDerefM 17) "todo" oM = some (.call t st, s) ∧ t.code = .fn g ∧
    (maDerefM 17).funcs[g]? = some fng ∧
    (argPairs fng.paramAttrs t.args)[1]? = some (.ptr (.val p), a) ∧
    max a.forEntry.deref a.forEntry.derefOrNull = 17 ∧
    (∀ k, s.mem.check p 17 1 .read ≠ .ok k) ∧
    ∀ l x', machineT {} (maDerefM 17) oM (.call t st, s) ≠ .ret l (.inl x') := by
  have h := maDeref_derefB
  unfold derefB at h
  split at h
  · rename_i t st s hs
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i g hcode
      split at h1
      · rename_i fng hg
        split at h1
        · rename_i p a hpa
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨hd, hc⟩ := h1
          refine ⟨t, st, s, g, fng, p, a, hs, hcode, hg, hpa, hd, fun k hk => ?_,
            fun l x' he => ?_⟩
          · rw [hk] at hc; cases hc
          · rw [he] at h2; cases h2
        · cases h1
      · cases h1
    · cases h1
  · cases h

/-- The machine's step from the start configuration continues (`.inl`). -/
def startInlB (m : Module) (file : String) (o : Orc) : Bool :=
  match start? m file o with
  | some x => match machineT {} m o x with
    | .ret _ (.inl _) => true
    | _ => false
  | none => false

theorem maDeref16_startInlB : startInlB (maDerefM 16) "todo" oM = true := by decide +kernel

/-- **Control** (the mutation's bound is exact): with `%argv` made `dereferenceable(16)`, the size
of the `argv` block, the machine's step from the start configuration continues. -/
theorem maDeref16_enters : ∃ x l y, start? (maDerefM 16) "todo" oM = some x ∧
    machineT {} (maDerefM 16) oM x = .ret l (.inl y) := by
  have h := maDeref16_startInlB
  unfold startInlB at h
  split at h
  · rename_i x hx
    split at h
    · rename_i l y he
      exact ⟨x, l, y, hx, he⟩
    · cases h
  · cases h

end Equiv.Whole.ArgvStrEq.ChainCallStartExamples
