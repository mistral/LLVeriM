import LLVM2Lean.Tests.IR.Own.Body.OneBlock
import LLVM2Lean.IR.Spec.Run
import LLVM2Lean.IR.CallKept.Local
import LLVM2Lean.Tests.IR.Own.Programs.Loop

/-!
# A loop in body mode, total correctness: `sum n = 0 + 1 + … + (n - 1)`

The summation loop of `LLVM2Lean/Tests/IR/Own/Programs/Loop.lean` (block parameters, no memory access), each
block walked by `llvm_bwalk` in body mode (no atom; the facts "inside the call from `s₀`, an
innermost frame owning no block"), the body by `LTriple.runBM_body` over the cut map
`cutBody stL (envL n)` and a measure that every edge decreases (twice the iterations left, plus one at
the header), the call by `ltripleL_call_of_body`. The whole-state statement (`sum_total`) is read
back with `Mem.Wf` at the call, and the whole program of `LLVM2Lean/Tests/IR/Logic/Run.lean` (`sum_run`:
initialisation, the call above the start frame, the exit processing) follows from it with `Mem.Wf`
at the start (`CallKept.wfK_initModule` carries it through initialisation). The body and the call apply at a concrete state (`Applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.Body.Loop

open LLVM2Lean.Tests.IR.Logic.Loop
open OneBlock (Fr fr_enter)

/-- The loop counter of a header or body environment. -/
def iOf (ρ : Env) : Nat :=
  match (ρ[1]? : Option Val) with
  | some (Val.int 32 (PVal.val i)) => i.toNat
  | _ => 0

/-- The measure: twice the iterations left, plus one at the header. -/
def μ (n : BitVec 32) : Label × Env → Nat
  | (0, _) => 2 * n.toNat + 2
  | (1, ρ) => 2 * (n.toNat - iOf ρ) + 1
  | (3, ρ) => 2 * (n.toNat - iOf ρ)
  | _ => 0

/-- **The functional part of the cut map**; labels (`sumMod.labels_f0`): 0 `%entry`, 1 `%loop`
(the invariant on its parameters), 2 `%done`, 3 `%body`. -/
def envL (n : BitVec 32) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.int 32 (.val n)] ∧ K
  | (1, ρ), K => ∃ i s, ρ = #[.int 32 (.val n), .int 32 (.val i), .int 32 (.val s)] ∧
      Inv n i s ∧ K
  | (2, ρ), K => ∃ c, ρ = #[.int 32 (.val n), .int 32 (.val n),
      .int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat))), c] ∧ K
  | (3, ρ), K => ∃ i s c, ρ = #[.int 32 (.val n), .int 32 (.val i), .int 32 (.val s), c] ∧
      Inv n i s ∧ i.toNat < n.toNat ∧ K
  | _, _ => False

/-- The result of `sum n`. -/
abbrev res (n : BitVec 32) : Val := .int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat)))

section
variable [Who]

/-- **`sum`'s block `l` in body mode**, at the frame `R`: from the body's state with no atom,
inside the call from `s₀`, to the return of the sum (the caller its state back) or a jump into the
cut map with the measure down. -/
abbrev BB (n : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) (R : LProp) (l : Label)
    (ρ : Env) : Prop :=
  ⦃fun _ s _ => Body stL R [] (Fr s₀) s⦄ fnBody {} sumMod call 0 sumMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (res n) ∧ St.Kept s₀ s) ∧ sepList [] r) (stL.get s);
    (fun j' => ⌜μ n j' < μ n (l, ρ)⌝ ⊓ cutBody stL (envL n) (Fr s₀) [] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}
variable (n : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) (R : LProp)

/-- The entry: the jump into the header with `i = s = 0`. -/
theorem blk0 : BB n s₀ call R 0 #[.int 32 (.val n)] := by
  llvm_bwalk
  case vc1 => simp [μ, iOf, Env.jump]
  case vc2 =>
    rename_i hb
    simp only [cutBody, envL]
    exact ⟨0, 0, by simp [Env.jump], by simp [Logic.Loop.Inv, sumTo], hb⟩

/-- The header: the test `i < n`, into the body or out of the loop (where `i = n`). -/
theorem blk1 (i s : BitVec 32) (hinv : Inv n i s) :
    BB n s₀ call R 1 #[.int 32 (.val n), .int 32 (.val i), .int 32 (.val s)] := by
  llvm_bwalk
  case vc1 => simp [μ, iOf, Env.jump]
  case vc2 =>
    rename_i hb hc
    simp only [cutBody, envL]
    exact ⟨i, s, .int 1 (ICmpPred.ult.eval false (.val i) (.val n)), by simp [Env.jump], hinv,
      by simpa [BitVec.ult] using hc, hb⟩
  case vc3 => simp [μ]
  case vc4 =>
    rename_i hb hc
    have hi : i = n := BitVec.eq_of_toNat_eq (by
      have := hinv.1; simp only [BitVec.ult, decide_eq_true_eq] at hc; omega)
    subst hi
    obtain ⟨-, rfl⟩ := hinv
    simp only [cutBody, envL]
    exact ⟨.int 1 (ICmpPred.ult.eval false (.val i) (.val i)), by simp [Env.jump], hb⟩

/-- The body: one step of the sum, back to the header. -/
theorem blk3 (i s : BitVec 32) (c : Val) (hinv : Inv n i s) (hlt : i.toNat < n.toNat) :
    BB n s₀ call R 3 #[.int 32 (.val n), .int 32 (.val i), .int 32 (.val s), c] := by
  have h1 : (i + 1#32).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add]; have := n.isLt; simp; omega
  llvm_bwalk
  case vc1 => simp [μ, iOf, Env.jump, h1]; omega
  case vc2 =>
    rename_i hb
    simp only [cutBody, envL]
    exact ⟨i + 1#32, s + i, by simp [Env.jump], step n i s hinv hlt, hb⟩

/-- The exit: `ret` of the sum, the frame popped. -/
theorem blk2 (c : Val) :
    BB n s₀ call R 2 #[.int 32 (.val n), .int 32 (.val n),
      .int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat))), c] := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (Fr s₀) (fun _ h => h) DivPost.total)
    R []]
  rename_i hb
  exact hb.toPost rfl

end

section
variable {w : Who}

/-- **`sum`'s body inside the call from `s₀`**, in body mode, total correctness: it returns
`0 + 1 + … + (n - 1)` and gives the caller its state back; no error, no divergence. -/
theorem sum_body (n : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} sumMod call 0 sumMod.f0) (0, #[.int 32 (.val n)]))
      (fun _ s _ r => Fr s₀ s ∧ sepList [] r)
      (fun v _ s _ r => (v = .ret (res n) ∧ St.Kept s₀ s) ∧ sepList [] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envL n) (Fr s₀) [] R) (μ n) _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
  match l, hI with
  | 0, ⟨hρ, hb⟩ => subst hρ; exact (blk0 n s₀ call R).le_wp o s hi hb
  | 1, ⟨i, s', hρ, hinv, hb⟩ => subst hρ; exact (blk1 n s₀ call R i s' hinv).le_wp o s hi hb
  | 2, ⟨c, hρ, hb⟩ => subst hρ; exact (blk2 n s₀ call R c).le_wp o s hi hb
  | 3, ⟨i, s', c, hρ, hinv, hlt, hb⟩ =>
    subst hρ; exact (blk3 n s₀ call R i s' c hinv hlt).le_wp o s hi hb
  | _ + 4, hI => exact hI.elim

/-- **`sum` over owned memory, total correctness**: from a caller state `s₀` whose active
functions are the module's, the call returns `0 + 1 + … + (n - 1)` (mod 2³²) and gives the caller
its state back; any owned memory passes it. -/
theorem sum_call (n : BitVec 32) (tys : List Ty) :
    CallSpec (Module.call {} sumMod ⟨.fn 0, [.int 32 (.val n)], tys, {}⟩)
      (fun s => activeOK sumMod s) (fun v => v = .ret (res n)) St.Kept MProp.emp
      (fun _ => MProp.emp) DivPost.total := fun s₀ =>
  ltripleL_call_of_body (cfg := {}) (f := 0) (fn := sumMod.f0) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK sumMod s)
    (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (sum_body n s₁ _).pre fun _ _ _ _ ⟨hs, he⟩ => ⟨hs ▸ fr_enter 0 {} s₁, he⟩

/-- **`sum` terminates** with `0 + 1 + … + (n - 1)` and no UB (the whole-state statement, with
`Mem.Wf` at the call), from the native contract. -/
theorem sum_total (n : BitVec 32) :
    ⦃fun _ st _ => st.active = [] ∧ st.mem.Wf⦄
      Module.call {} sumMod ⟨.fn 0, [.int 32 (.val n)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat)))); ET⦄ :=
  triple_of_ltripleL_at (sum_call n []) fun _ s _ ⟨ha, hw⟩ =>
    ⟨s, ⟨hw, ⟨rfl, fun _ hg => by simp [ha] at hg⟩, own_emp _⟩, fun _ _ _ _ h => h.1⟩

/-- `sum_body` applies at the state entering `sum(3)` from the empty memory. -/
example (call : CallTarget → M Ret) :
    Applies (sum_body (w := w) 3#32 { mem := Mem.empty } call)
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨fr_enter .., h⟩) (own_emp _)⟩

/-- `sum_call`'s precondition holds at the empty memory with nothing active. -/
example (tys : List Ty) :
    Applies (sum_call (w := w) 3#32 tys { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

end

section Run

/-- The whole-program run is of the main thread. -/
local instance : Who := Who.main

/-- `sum`'s module initialises without failing and activates nothing
(`TST.initModule_of_globals`). -/
theorem sum_init :
    TST (fun s => s.active = [] ∧ s.atexit.handlers = []) (initModule sumMod)
      (fun _ s => s.active = [] ∧ s.atexit.handlers = []) :=
  TST.initModule_of_globals rfl rfl (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)

/-- **The whole program `sum n`** (`LLVM2Lean/Tests/IR/Logic/Run.lean`'s `sum_run`, with `Mem.Wf` at the
start): the run returns `0 + 1 + … + (n - 1)`, at every oracle; total correctness, no UB
(`run_of_call`, from the native `sum_total`). -/
theorem sum_run (n : BitVec 32) :
    ⦃fun _ s _ => (s.active = [] ∧ s.atexit.handlers = []) ∧ s.mem.Wf⦄
      IR.run {} sumMod 0 [.int 32 (.val n)]
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat)))); ET⦄ := by
  have hA : Triple (initModule sumMod)
      (fun _ s _ => (s.active = [] ∧ s.atexit.handlers = []) ∧ s.mem.Wf)
      (fun _ _ s _ => s.active = []) ET :=
    ⟨fun o s hh hs => Triple.entails_wp_of_post sum_init (fun _ _ _ _ h => h.1) o s hh hs.1⟩
  have hw : Triple (initModule sumMod)
      (fun _ s _ => (s.active = [] ∧ s.atexit.handlers = []) ∧ s.mem.Wf)
      (fun _ _ s _ => s.mem.Wf) anyE :=
    ⟨fun o s hh hs => (CallKept.wfK_initModule sumMod).le_wp o s hh hs.2⟩
  have hH : Triple (initModule sumMod)
      (fun _ s _ => (s.active = [] ∧ s.atexit.handlers = []) ∧ s.mem.Wf)
      (fun _ _ s _ => s.atexit.handlers = []) anyE :=
    ⟨fun o s hh hs =>
      (preserves_of_fixes (keeps_initModule sumMod) (·.handlers = [])).triple.le_wp
        o s hh hs.1.2⟩
  have hc : Triple (Module.call {} sumMod ⟨.fn 0, [.int 32 (.val n)], [], {}⟩)
      (fun _ s _ => s.active = [] ∧ s.mem.Wf)
      (fun r _ _ _ => ∃ v, r = .ret v ∧ v = .int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat))))
      ET :=
    ⟨fun o s hh hs => Triple.entails_wp_of_post (sum_total n) (fun r _ _ _ h => ⟨_, h, rfl⟩)
      o s hh hs⟩
  have hi : Triple (initModule sumMod)
      (fun _ s _ => (s.active = [] ∧ s.atexit.handlers = []) ∧ s.mem.Wf)
      (fun _ o s h => (fun (_ : Orc) (s : St) (_ : List Event) => s.active = [] ∧ s.mem.Wf) o s h ∧
        s.atexit.handlers = []) ET :=
    triple_and_anyE (triple_and_anyE hA hw) hH
  exact ⟨fun o s hh hs => Triple.entails_wp_of_post (run_of_call rfl hi hc)
    (fun r _ _ _ ⟨v, hv, h⟩ => by rw [hv, h]) o s hh hs⟩

end Run

end LLVM2Lean.Tests.IR.Own.Body.Loop
