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
# D-0035, `isqrt_newton_osc.O0`, Vellvm side: `isqrt(3)` spins

`@isqrt`'s body at `n = 3` (O0's block shape, unlike O1/O2/O2nv's rotated loop): `entry`
(`3 ult 2` is false, so to `if.end`), `if.end` (`div = 1`, `and = 1`, `add = 2`), then `while.cond`
and `while.body` alternately forever. `while.cond`'s phis give `(x, y) = (3, 2)`, then `(2, 1)`,
`(1, 2)`, `(2, 1)`, … and `cmp1 = (y ≠ x)` is `1` at each, so the loop never reaches `while.end`.
The locals are computed by the kernel (`Lk`; `Lk_9 : Lk 9 = Lk 5`, so period 4 from step 5).

* `isqrt_bodySpins`: `@isqrt`'s body, entered with the argument `3`, spins (`BodySpins`, under any
  runner with the call-spin law), via `VCallDiv.bodySpins_of_blocks`.
* `isqrt_callSpins`: a call of `@isqrt` with `3`, when `fv` names its definition, spins
  (`VCallDiv.callSpins_of_body`; `@isqrt`'s parameter attributes are `[noundef]`).

Rule 6: `xy_osc` (instance: `(x, y)` is `(2, 1)` at step 5 and `(1, 2)` at step 7) and
`mutation_n4_exits` (from `n = 4`, the second `while.cond` has `x = y = 2`, so `cmp1` is `0`).

The axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Differences.Vellvm.D0035IsqrtO0
attribute [local instance] IPZ IPZTheory
set_option warn.classDefReducibility false
attribute [local instance] dvalue_eq_dec

/-- `isqrt_newton_osc.O0`, Vellvm's AST. -/
def prog : Equiv.Corr.VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/bench/cases/f5/ll/isqrt_newton_osc.O0.ll.v.ast"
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

/-- The block run at step `i`: `entry`, `if.end`, then `while.cond` and `while.body` alternately. -/
def sN : Nat → String
  | 0 => "entry"
  | 1 => "if.end"
  | i + 2 => if i % 2 = 0 then "while.cond" else "while.body"
/-- The block it is entered from. -/
def fN : Nat → String
  | 0 => "entry"
  | 1 => "entry"
  | 2 => "if.end"
  | i + 3 => if i % 2 = 0 then "while.cond" else "while.body"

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

/-- **The period**: after two `while.cond`/`while.body` rounds from step 5 the locals are back. -/
theorem Lk_9 : Lk 9 = Lk 5 := rmap_eq_of_beq _ _ (by decide +kernel)

theorem sN_period (i : Nat) : sN (i + 6) = sN (i + 2) := by
  show (if (i + 4) % 2 = 0 then _ else _) = (if i % 2 = 0 then _ else _)
  rw [show (i + 4) % 2 = i % 2 by omega]
theorem fN_period (i : Nat) : fN (i + 7) = fN (i + 3) := by
  show (if (i + 4) % 2 = 0 then _ else _) = (if i % 2 = 0 then _ else _)
  rw [show (i + 4) % 2 = i % 2 by omega]

theorem Lk_period (j : Nat) : Lk (j + 9) = Lk (j + 5) := by
  induction j with
  | zero => exact Lk_9
  | succ j ih =>
    show stepL (Lk (j + 9)) (fN (j + 9)) (sN (j + 9)) = stepL (Lk (j + 5)) (fN (j + 5)) (sN (j + 5))
    rw [ih, show j + 9 = (j + 2) + 7 by omega, fN_period, show j + 9 = (j + 3) + 6 by omega, sN_period]

theorem Lk_mod (i : Nat) : Lk (i + 5) = Lk (i % 4 + 5) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases h : i < 4
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
      rw [show j + 4 + 5 = j + 9 by omega, Lk_period, ih j (by omega)]
      congr 2; omega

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

/-- The branch condition checked at step `i`: `cmp` false at `entry`, `cmp1` true at `while.cond`;
`if.end` and `while.body` end in an unconditional branch. -/
def condAt (i : Nat) : Bool :=
  match sN i with
  | "entry" => condOK (Maps.lookup (nm "cmp") (Lk (i + 1))) false
  | "while.cond" => condOK (Maps.lookup (nm "cmp1") (Lk (i + 1))) true
  | _ => true

/-- The kernel-checked facts of steps `0..8`: phis and code evaluate, and the branch condition holds. -/
theorem steps_ok : ∀ i, i < 9 →
    (phiVals (Lk i) (nm (fN i)) (blk_phis (blk (sN i)))).isSome = true ∧
    (codeLocals (addAll (Lk i) ((phiVals (Lk i) (nm (fN i)) (blk_phis (blk (sN i)))).getD []))
      (blk_code (blk (sN i)))).isSome = true ∧ condAt i = true := by
  decide +kernel

theorem bAt_some : (bAt "entry").isSome = true ∧ (bAt "if.end").isSome = true ∧
    (bAt "while.cond").isSome = true ∧ (bAt "while.body").isSome = true := by decide +kernel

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

theorem term_entry : brOf (blk_term (blk "entry")) = some (nm "cmp", nm "if.then", nm "if.end") := by
  decide +kernel
theorem term_ifend : br1Of (blk_term (blk "if.end")) = some (nm "while.cond") := by decide +kernel
theorem term_cond : brOf (blk_term (blk "while.cond")) = some (nm "cmp1", nm "while.body", nm "while.end") := by
  decide +kernel
theorem term_body : br1Of (blk_term (blk "while.body")) = some (nm "while.cond") := by decide +kernel

theorem find_blk (x : String) (h : (bAt x).isSome = true) : RM.find (nm x) bmap = some (blk x) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  show bAt x = _
  simp only [blk, hv, Option.getD_some]

section Run
variable (S : FusedS) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)

/-- A step's phis and code, from the kernel facts, leave `Lk (i + 1)`. -/
theorem stepBlk (i : Nat) (hi : i < 9) {R O : Type} (r : Runner R O) (k : block_id ⊕ dvalue → CFGtop R)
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

/-- The block after `s`. -/
def nextS : String → String
  | "entry" => "if.end"
  | "if.end" => "while.cond"
  | "while.cond" => "while.body"
  | _ => "while.cond"

theorem sN_add2 (i : Nat) : sN (i + 2) = if i % 2 = 0 then "while.cond" else "while.body" := rfl

theorem sN_succ (i : Nat) : sN (i + 1) = nextS (sN i) := by
  rcases i with _ | _ | i
  · rfl
  · rfl
  · rw [show i + 1 + 1 + 1 = (i + 1) + 2 by omega, sN_add2, sN_add2]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · simp only [show ¬ (i + 1) % 2 = 0 by omega, h, ite_false, ite_true]; rfl
    · simp only [show (i + 1) % 2 = 0 by omega, show ¬ i % 2 = 0 by omega, ite_false, ite_true]; rfl

theorem sN_cases (i : Nat) : sN i = "entry" ∨ sN i = "if.end" ∨ sN i = "while.cond" ∨ sN i = "while.body" := by
  rcases i with _ | _ | i
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · rw [sN_add2]
    split
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

theorem stepAll (i : Nat) (hi : i < 9) {R O : Type} (r : Runner R O) (k : block_id ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_block (blk (sN i)) (nm (fN i)) va) k) (withLocals S (Lk i)))
      (r.run (k (.inl (nm (sN (i + 1))))) (withLocals S (Lk (i + 1)))) := by
  refine stepBlk S va i hi r k _ _ (fun k => ?_)
  obtain ⟨-, -, hc⟩ := steps_ok i hi
  rw [sN_succ]
  unfold condAt at hc
  rcases sN_cases i with h | h | h | h <;> rw [h] at hc ⊢ <;> (try simp only at hc)
  · obtain ⟨c, hc, hce⟩ := condOK_spec hc
    obtain ⟨iid, dt, md, ht⟩ := brOf_spec term_entry
    rw [ht]
    refine (VRun_term_br r iid dt (EXP_Ident (ID_Local _)) _ _ md k (withLocals S (Lk (i + 1))) c hc).trans (.of_eq ?_)
    rw [hce]; rfl
  · obtain ⟨iid, md, ht⟩ := br1Of_spec term_ifend
    rw [ht]; exact .of_eq (VRun_term_br1 r iid _ md k _)
  · obtain ⟨c, hc, hce⟩ := condOK_spec hc
    obtain ⟨iid, dt, md, ht⟩ := brOf_spec term_cond
    rw [ht]
    refine (VRun_term_br r iid dt (EXP_Ident (ID_Local _)) _ _ md k (withLocals S (Lk (i + 1))) c hc).trans (.of_eq ?_)
    rw [hce]; rfl
  · obtain ⟨iid, md, ht⟩ := br1Of_spec term_body
    rw [ht]; exact .of_eq (VRun_term_br1 r iid _ md k _)

/-- **`@isqrt`'s body at `n = 3` spins.** -/
theorem isqrt_bodySpins (ctx : CallE ~> CFGtop) (s0 : FusedS) :
    BodySpins ctx (denote_cfg_map bmap (df_instrs dfI) (some (callVa s0))) (callSt s0 dfI args3) := by
  let S := callSt s0 dfI args3
  have hb : ∀ i, RM.find (nm (sN i)) bmap = some (blk (sN i)) := by
    intro i
    rcases sN_cases i with h | h | h | h <;> rw [h]
    · exact find_blk _ bAt_some.1
    · exact find_blk _ bAt_some.2.1
    · exact find_blk _ bAt_some.2.2.1
    · exact find_blk _ bAt_some.2.2.2
  have hf : ∀ i, nm (fN (i + 1)) = nm (sN i) := by
    intro i; rcases i with _ | _ | i
    · rfl
    · rfl
    · rfl
  have hS : callSt s0 dfI args3 = withLocals S (Lk 0) := (withLocals_locals S).symm
  rw [hS]
  have hbody : ∀ {R O : Type} (r : Runner R O) (i : Nat) (k : block_id ⊕ dvalue → CFGtop R),
      TauTo (r.run (ITree.bind (denote_block (blk (sN i)) (nm (fN i)) (some (callVa s0))) k) (withLocals S (Lk i)))
        (r.run (k (.inl (nm (sN (i + 1))))) (withLocals S (Lk (i + 1)))) := by
    intro R O r i k
    by_cases hi : i < 5
    · exact stepAll S _ i (by omega) r k
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 5 := ⟨i - 5, by omega⟩
      have e1 : Lk (j + 5) = Lk (j % 4 + 5) := Lk_mod j
      have e2 : Lk (j + 5 + 1) = Lk (j % 4 + 5 + 1) := by
        rw [show j + 5 + 1 = (j + 1) + 5 by omega, show j % 4 + 5 + 1 = (j % 4 + 1) + 5 by omega,
          Lk_mod (j + 1), Lk_mod (j % 4 + 1)]
        congr 2; omega
      have hs : ∀ m, sN (m + 5) = sN (m % 4 + 5) := by
        intro m
        show (if (m + 3) % 2 = 0 then _ else _) = (if (m % 4 + 3) % 2 = 0 then _ else _)
        rw [show (m % 4 + 3) % 2 = (m + 3) % 2 by omega]
      have hfs : ∀ m, fN (m + 5) = fN (m % 4 + 5) := by
        intro m
        show (if (m + 2) % 2 = 0 then _ else _) = (if (m % 4 + 2) % 2 = 0 then _ else _)
        rw [show (m % 4 + 2) % 2 = (m + 2) % 2 by omega]
      have hs1 : sN (j + 5 + 1) = sN (j % 4 + 5 + 1) := by
        rw [show j + 5 + 1 = (j + 1) + 5 by omega, show j % 4 + 5 + 1 = (j % 4 + 1) + 5 by omega,
          hs (j + 1), hs (j % 4 + 1)]
        congr 2; omega
      have := stepAll S (some (callVa s0)) (j % 4 + 5) (by omega) r k
      rw [e1, e2, hs, hfs, hs1]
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

/-- Mutation: from `%n = 4` instead of `3`, `if.end` gives `y = 2`, and the first `while.body` round
`(2 + 4 / 2) / 2 = 2` keeps it, so at the second `while.cond` `x = y = 2` and `cmp1` is `0`: the loop
leaves. The spin needs the oscillating argument `3`. -/
def M0 : local_env := (argFrame dfI [(DTYPE_Base (DTYPE_I 32), i32v 4)]).stack_vars
/-- The mutated locals after `entry`, `if.end`, `while.cond`, `while.body`, `while.cond`. -/
def M5 : local_env :=
  stepL (stepL (stepL (stepL (stepL M0 "entry" "entry") "entry" "if.end") "if.end" "while.cond")
    "while.cond" "while.body") "while.body" "while.cond"
theorem mutation_n4_exits : condOK (Maps.lookup (nm "cmp1") M5) false = true := by decide +kernel

/-- Instance: the unmutated run's `(x, y)` oscillates, `(2, 1)` at step 5 and `(1, 2)` at step 7. -/
theorem xy_osc : Maps.lookup (nm "x.0") (Lk 5) = some (i32v 2) ∧ Maps.lookup (nm "y.0") (Lk 5) = some (i32v 1) ∧
    Maps.lookup (nm "x.0") (Lk 7) = some (i32v 1) ∧ Maps.lookup (nm "y.0") (Lk 7) = some (i32v 2) := by
  decide +kernel

end Equiv.Differences.Vellvm.D0035IsqrtO0
