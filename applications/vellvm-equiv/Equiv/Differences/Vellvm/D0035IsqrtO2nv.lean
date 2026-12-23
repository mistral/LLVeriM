import Equiv.Corr.Literal
import Equiv.Sim.VCallDiv
import Equiv.Sim.VCfg
open ITree Vellvm.Numeric Vellvm.Syntax.CFG Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Attributes Vellvm.Semantics.TopLevel Vellvm.Utils.IntMaps Equiv.Sim Equiv.Sim.VInstr

/-!
# D-0035, `isqrt_newton_osc.O2nv`, Vellvm side: `isqrt(3)` spins

`@isqrt`'s body at `n = 3`: `entry` (`3 ult 2` is false), `while.body.preheader` (`y = 3 - 1 = 2`),
then `while.body` forever, with `y` oscillating 2 → 1 → 2 (`cmp1.not` is `0` at both).
The locals are computed by the kernel (`Lk`; `Lk_5 : Lk 5 = Lk 3`, so period 2 from step 3).

* `isqrt_bodySpins`: `@isqrt`'s body, entered with the argument `3`, spins (`BodySpins`, under any
  runner with the call-spin law), via `VCallDiv.bodySpins_of_blocks`.
* `isqrt_callSpins`: a call of `@isqrt` with `3`, when `fv` names its definition, spins
  (`VCallDiv.callSpins_of_body`; `@isqrt`'s parameter attributes are `[noundef]`).

Not here: `@main`'s prefix to the call (`%add = argc + 2`), the entry with the `@.str` `GInit`, and
`obs_main_spins`. At O2nv `@main`'s `argv` parameter carries `nofree readnone captures(none)`; these
are among `VCallDiv.inertAttrs`, so they do not block `callSpins_of_body`.

The axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Differences.Vellvm.D0035IsqrtO2nv
attribute [local instance] IPZ IPZTheory
set_option warn.classDefReducibility false
attribute [local instance] dvalue_eq_dec

/-- `isqrt_newton_osc.O2nv`, Vellvm's AST. -/
def prog : Equiv.Corr.VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/bench/cases/f5/ll/isqrt_newton_osc.O2nv.ll.v.ast"
/-- Its `@isqrt`. -/
def dfI : definition dtyp (cfg dtyp) := prog.m_definitions[0]!
/-- An `i32` value. -/
def i32v (n : Z) : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 n))
/-- A named local or block. -/
def nm (s : String) : raw_id := Name (string.ofString s)
/-- The block map of `@isqrt`. -/
abbrev bmap : rmap (block dtyp) := ocfg_map (blks (df_instrs dfI))
/-- The block named `s`. -/
def bAt (s : String) : Option (block dtyp) := RM.find (nm s) bmap
/-- The block named `s`, as a block. -/
def blk (s : String) : block dtyp := (bAt s).getD default

/-- The block run at step `i`: `entry`, `while.body.preheader`, then `while.body`. -/
def sN : Nat → String
  | 0 => "entry"
  | 1 => "while.body.preheader"
  | _ => "while.body"
/-- The block it is entered from. -/
def fN : Nat → String
  | 0 => "entry"
  | 1 => "entry"
  | 2 => "while.body.preheader"
  | _ => "while.body"

/-- One block's phis and code from `l`, entered from `f`. -/
def stepL (l : local_env) (f s : String) : local_env :=
  match phiVals l (nm f) (blk_phis (blk s)) with
  | some vs => (codeLocals (addAll l vs) (blk_code (blk s))).getD l
  | none => l

/-- The arguments of the call `isqrt(3)`. -/
def args3 : List (dtyp × dvalue) := [(DTYPE_Base (DTYPE_I 32), i32v 3)]
/-- The locals on entry: `%n = 3`. -/
def L0 : local_env := (argFrame dfI args3).stack_vars
/-- The locals before step `i`. -/
def Lk : Nat → local_env
  | 0 => L0
  | i + 1 => stepL (Lk i) (fN i) (sN i)

section Beq
open Std.DTreeMap.Internal
/-- Structural equality of local-environment trees. -/
def implBeq : Impl raw_id (fun _ => dvalue) → Impl raw_id (fun _ => dvalue) → Bool
  | .leaf, .leaf => true
  | .inner n k v l r, .inner n' k' v' l' r' =>
      n == n' && decide (k = k') && decide (v = v') && implBeq l l' && implBeq r r'
  | _, _ => false
theorem implBeq_eq : ∀ a b, implBeq a b = true → a = b
  | .leaf, .leaf, _ => rfl
  | .inner n k v l r, .inner n' k' v' l' r', h => by
      simp only [implBeq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      subst h1 h2 h3; rw [implBeq_eq l l' h4, implBeq_eq r r' h5]
  | .leaf, .inner .., h => by simp [implBeq] at h
  | .inner .., .leaf, h => by simp [implBeq] at h
theorem rmap_eq_of_beq (a b : local_env) (h : implBeq a.inner.inner b.inner.inner = true) : a = b := by
  obtain ⟨⟨a, ha⟩⟩ := a; obtain ⟨⟨b, hb⟩⟩ := b
  have := implBeq_eq a b h; subst this; rfl
end Beq

/-- **The period**: after two `while.body` rounds from step 3 the locals are back. -/
theorem Lk_5 : Lk 5 = Lk 3 := rmap_eq_of_beq _ _ (by decide +kernel)

theorem Lk_period (j : Nat) : Lk (j + 5) = Lk (j + 3) := by
  induction j with
  | zero => exact Lk_5
  | succ j ih =>
    show stepL (Lk (j + 5)) (fN (j + 5)) (sN (j + 5)) = stepL (Lk (j + 3)) (fN (j + 3)) (sN (j + 3))
    rw [ih]; rfl

theorem Lk_mod (i : Nat) : Lk (i + 3) = Lk (i % 2 + 3) ∧ Lk (i + 4) = Lk ((i + 1) % 2 + 3) := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    refine ⟨by rw [show i + 1 + 3 = i + 4 by omega]; exact ih.2, ?_⟩
    rw [show i + 1 + 4 = i + 5 by omega, Lk_period, ih.1]
    congr 1; omega

/-- A condition `o` is an `i1` whose `equ … one` is `b`. -/
def condOK (o : Option dvalue) (b : Bool) : Bool :=
  match o with
  | some (DVALUE_Base (DVALUE_I xH c)) => Vellvm.Semantics.VellvmIntegers.equ c Vellvm.Semantics.VellvmIntegers.one == b
  | _ => false
theorem condOK_spec {o : Option dvalue} {b : Bool} (h : condOK o b = true) :
    ∃ c, o = some (DVALUE_Base (DVALUE_I 1 c)) ∧ Vellvm.Semantics.VellvmIntegers.equ c Vellvm.Semantics.VellvmIntegers.one = b := by
  unfold condOK at h
  split at h
  · exact ⟨_, rfl, beq_iff_eq.mp h⟩
  · cases h

/-- The kernel-checked facts of steps `0..4`: phis and code evaluate, and the branch condition
(`cmp` at `entry`, `cmp1.not` at `while.body`) is false. -/
theorem steps_ok : ∀ i, i < 5 →
    (phiVals (Lk i) (nm (fN i)) (blk_phis (blk (sN i)))).isSome = true ∧
    (codeLocals (addAll (Lk i) ((phiVals (Lk i) (nm (fN i)) (blk_phis (blk (sN i)))).getD []))
      (blk_code (blk (sN i)))).isSome = true ∧
    (sN i = "while.body.preheader" ∨
      condOK (Maps.lookup (nm (if sN i = "entry" then "cmp" else "cmp1.not")) (Lk (i + 1))) false = true) := by
  decide +kernel

theorem bAt_some : (bAt "entry").isSome = true ∧ (bAt "while.body.preheader").isSome = true ∧
    (bAt "while.body").isSome = true := by decide +kernel

theorem init_eq : init (df_instrs dfI) = nm "entry" := by decide +kernel

/-- A conditional branch on a local: its condition and targets. -/
def brOf : (instr_id × terminator dtyp) × List (metadata dtyp) → Option (raw_id × block_id × block_id)
  | ((_, TERM_Br (_, EXP_Ident (ID_Local x)) b1 b2), _) => some (x, b1, b2)
  | _ => none
theorem brOf_spec {t : (instr_id × terminator dtyp) × List (metadata dtyp)} {x b1 b2 : raw_id}
    (h : brOf t = some (x, b1, b2)) :
    ∃ iid dt md, t = ((iid, TERM_Br (dt, EXP_Ident (ID_Local x)) b1 b2), md) := by
  unfold brOf at h
  split at h
  · cases h; exact ⟨_, _, _, rfl⟩
  · cases h
/-- An unconditional branch: its target. -/
def br1Of : (instr_id × terminator dtyp) × List (metadata dtyp) → Option block_id
  | ((_, TERM_Br_1 b), _) => some b
  | _ => none
theorem br1Of_spec {t : (instr_id × terminator dtyp) × List (metadata dtyp)} {b : raw_id}
    (h : br1Of t = some b) : ∃ iid md, t = ((iid, TERM_Br_1 b), md) := by
  unfold br1Of at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem term_entry : brOf (blk_term (blk (sN 0))) = some (nm "cmp", nm "return", nm "while.body.preheader") := by
  decide +kernel
theorem term_pre : br1Of (blk_term (blk (sN 1))) = some (nm "while.body") := by decide +kernel
theorem term_body : brOf (blk_term (blk "while.body")) = some (nm "cmp1.not", nm "return", nm "while.body") := by
  decide +kernel

theorem find_blk (x : String) (h : (bAt x).isSome = true) : RM.find (nm x) bmap = some (blk x) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  show bAt x = _
  simp only [blk, hv, Option.getD_some]

section Run
variable (S : FusedS) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)

/-- A step's phis and code, from the kernel facts, leave `Lk (i + 1)`. -/
theorem stepBlk (i : Nat) (hi : i < 5) {R O : Type} (r : Runner R O) (k : block_id ⊕ dvalue → CFGtop R)
    (res : block_id ⊕ dvalue) (s' : FusedS)
    (ht : ∀ k : block_id ⊕ dvalue → CFGtop R,
      TauTo (r.run (ITree.bind (denote_terminator (blk_term (blk (sN i)))) k) (withLocals S (Lk (i + 1))))
        (r.run (k res) s')) :
    TauTo (r.run (ITree.bind (denote_block (blk (sN i)) (nm (fN i)) va) k) (withLocals S (Lk i)))
      (r.run (k res) s') := by
  obtain ⟨h1, h2, -⟩ := steps_ok i hi
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp h1
  rw [hvs, Option.getD_some] at h2
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp h2
  have hL : Lk (i + 1) = l' := by
    show stepL (Lk i) (fN i) (sN i) = l'
    simp only [stepL, hvs, hl', Option.getD_some]
  subst hL
  exact block_step r _ _ va (withLocals S (Lk i)) vs (Lk (i + 1)) res s' hvs hl' ht k

/-- A `while.body` round (steps 2, 3, 4): `cmp1.not` is false, so it jumps back to `while.body`. -/
theorem stepBody (i : Nat) (hi : i < 5) (h2 : 2 ≤ i) {R O : Type} (r : Runner R O)
    (k : block_id ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_block (blk (sN i)) (nm (fN i)) va) k) (withLocals S (Lk i)))
      (r.run (k (.inl (nm (sN (i + 1))))) (withLocals S (Lk (i + 1)))) := by
  have hs : sN i = "while.body" := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩; rfl
  have hs1 : sN (i + 1) = "while.body" := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩; rfl
  refine stepBlk S va i hi r k _ _ (fun k => ?_)
  obtain ⟨-, -, hc⟩ := steps_ok i hi
  rw [hs] at hc
  simp only [show ("while.body" : String) ≠ "while.body.preheader" by decide, false_or,
    show ("while.body" : String) ≠ "entry" by decide, ite_false] at hc
  obtain ⟨c, hc, hce⟩ := condOK_spec hc
  obtain ⟨iid, dt, md, ht⟩ := brOf_spec term_body
  rw [hs, ht, hs1]
  refine (VRun_term_br r iid dt (EXP_Ident (ID_Local _)) _ _ md k (withLocals S (Lk (i + 1))) c hc).trans (.of_eq ?_)
  rw [hce]; rfl

theorem stepAll (i : Nat) (hi : i < 5) {R O : Type} (r : Runner R O) (k : block_id ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_block (blk (sN i)) (nm (fN i)) va) k) (withLocals S (Lk i)))
      (r.run (k (.inl (nm (sN (i + 1))))) (withLocals S (Lk (i + 1)))) := by
  rcases i with _ | _ | i
  · refine stepBlk S va 0 hi r k _ _ (fun k => ?_)
    obtain ⟨-, -, hc⟩ := steps_ok 0 hi
    simp only [sN, show ("entry" : String) ≠ "while.body.preheader" by decide, false_or, ite_true] at hc
    obtain ⟨c, hc, hce⟩ := condOK_spec hc
    obtain ⟨iid, dt, md, ht⟩ := brOf_spec term_entry
    rw [ht]
    refine (VRun_term_br r iid dt (EXP_Ident (ID_Local _)) _ _ md k (withLocals S (Lk (0 + 1))) c hc).trans (.of_eq ?_)
    rw [hce]; rfl
  · refine stepBlk S va 1 hi r k _ _ (fun k => ?_)
    obtain ⟨iid, md, ht⟩ := br1Of_spec term_pre
    rw [ht]
    exact .of_eq (VRun_term_br1 r iid _ md k _)
  · exact stepBody S va (i + 2) hi (by omega) r k

/-- **`@isqrt`'s body at `n = 3` spins.** -/
theorem isqrt_bodySpins (ctx : CallE ~> CFGtop) (s0 : FusedS) :
    BodySpins ctx (denote_cfg_map bmap (df_instrs dfI) (some (callVa s0))) (callSt s0 dfI args3) := by
  let S := callSt s0 dfI args3
  have hb : ∀ i, RM.find (nm (sN i)) bmap = some (blk (sN i)) := by
    intro i
    rcases i with _ | _ | i
    · exact find_blk _ bAt_some.1
    · exact find_blk _ bAt_some.2.1
    · exact find_blk _ bAt_some.2.2
  have hf : ∀ i, nm (fN (i + 1)) = nm (sN i) := by
    intro i; rcases i with _ | _ | i <;> rfl
  have hS : callSt s0 dfI args3 = withLocals S (Lk 0) := (withLocals_locals S).symm
  rw [hS]
  have hbody : ∀ {R O : Type} (r : Runner R O) (i : Nat) (k : block_id ⊕ dvalue → CFGtop R),
      TauTo (r.run (ITree.bind (denote_block (blk (sN i)) (nm (fN i)) (some (callVa s0))) k) (withLocals S (Lk i)))
        (r.run (k (.inl (nm (sN (i + 1))))) (withLocals S (Lk (i + 1)))) := by
    intro R O r i k
    by_cases hi : i < 3
    · exact stepAll S _ i (by omega) r k
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      have e1 : Lk (j + 3) = Lk (j % 2 + 3) := (Lk_mod j).1
      have e2 : Lk (j + 3 + 1) = Lk (j % 2 + 3 + 1) := by
        show stepL (Lk (j + 3)) (fN (j + 3)) (sN (j + 3)) = stepL (Lk (j % 2 + 3)) (fN (j % 2 + 3)) (sN (j % 2 + 3))
        rw [e1]; rfl
      have := stepAll S (some (callVa s0)) (j % 2 + 3) (by omega) r k
      rw [e1, e2]
      exact this
  intro O r hl
  exact @bodySpins_of_blocks ctx (df_instrs dfI) (some (callVa s0)) (fun i => nm (fN i)) (fun i => nm (sN i))
    (fun i => blk (sN i)) (fun i => withLocals S (Lk i)) init_eq.symm init_eq.symm hf hb
    (fun r i k => hbody r i k) O r hl

end Run

/-- **A call `isqrt(3)` spins**, when `fv` is `@isqrt`'s definition in `F`. -/
theorem isqrt_callSpins (F : IntMap function_denotation) (dt : dtyp) (cc : cconv) (fv : dvalue) (s0 : FusedS)
    (hfv : lookup_defn fv F = some (denote_function dfI))
    (hchk : check_callee fv = raise_ret ())
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfI))) = true) :
    CallSpins (mcfg_ctx F) (Call dt cc fv args3) s0 :=
  callSpins_of_body F dfI dt cc fv args3 s0 hfv hchk hcc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (isqrt_bodySpins _ s0)

/-! ## Rule 6 -/

/-- Mutation: from `%n = 4` instead of `3`, Newton's first `while.body` round reaches `y = 2 = 4 / 2`,
so `cmp1.not` is `1` and the body leaves the loop. The spin needs the oscillating argument `3`. -/
def M0 : local_env := (argFrame dfI [(DTYPE_Base (DTYPE_I 32), i32v 4)]).stack_vars
/-- The mutated locals after `entry`, `while.body.preheader` and one `while.body` round. -/
def M3 : local_env :=
  stepL (stepL (stepL M0 "entry" "entry") "entry" "while.body.preheader") "while.body.preheader" "while.body"
theorem mutation_n4_exits : condOK (Maps.lookup (nm "cmp1.not") M3) true = true := by decide +kernel

/-- Instance: the unmutated run's `y` oscillates, `2` at step 3 and `1` at step 4. -/
theorem y_osc : Maps.lookup (nm "y.017") (Lk 3) = some (i32v 2) ∧
    Maps.lookup (nm "y.017") (Lk 4) = some (i32v 1) := by decide +kernel

end Equiv.Differences.Vellvm.D0035IsqrtO2nv

