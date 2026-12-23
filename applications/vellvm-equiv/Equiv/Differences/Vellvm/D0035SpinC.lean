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
# D-0035, `spin_c_cond.O0`, Vellvm side: `@spin(1)`'s loop cycles

`spin_c_cond.O0.ll`'s `@spin(i32 %n)` prints `'0' + n` (`putchar`) in `entry`, then runs
`while.cond` (`%tobool = icmp ne i32 %n, 0`; `br %tobool, while.body, while.end`) and
`while.body` (`br while.cond`, the `llvm.loop.mustprogress` loop). `@main` calls `@spin(argc)`,
and `argc` is `1` under Vellvm's `interpreter`.

The program is Vellvm's AST of the dump (`vellvm_prog%`), not a restatement.

* `spin_loopSpins`: from `entry`'s exit to `while.cond`, with the locals `entry` leaves at `n = 1`
  (`%add = 49`, `%call` = `putchar`'s result `49`), `@spin`'s graph spins (`Spins`) under every
  runner: `while.cond` → `while.body` → `while.cond` …, with no event. The locals are computed by
  the kernel (`Lk`, period 2 from step 1). `entry_add` checks `Lc`'s `%add` against `entry`'s
  own first instruction.
* Rule 6, mutation `spin_n0_exits`: at `n = 0`, `%tobool` is `0` and `while.cond` leaves the loop
  for `while.end` (`ret void`). The spin needs `n ≠ 0`; instance `spin_n1_stays`: at `n = 1` it is `1`.

Not here: the composition `@main` → `@spin(1)` → `putchar(49)`'s
`IO_stdout [49]` → this loop into one `ObsV (runV q) (.div c)` through `VOutDiv.ObsV_out_div`.

The axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Differences.Vellvm.D0035SpinC
attribute [local instance] IPZ IPZTheory
set_option warn.classDefReducibility false
attribute [local instance] dvalue_eq_dec

/-- `spin_c_cond.O0`, the parsed program. -/
def q : Equiv.Corr.VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/bench/cases/f5/ll/spin_c_cond.O0.ll.v.ast"
/-- Its `@spin`. -/
def dS : definition dtyp (cfg dtyp) := q.m_definitions[0]!
/-- An `i32` value. -/
def i32v (n : Z) : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 n))
/-- A named local or block. -/
def nm (s : String) : raw_id := Name (string.ofString s)
/-- The block map of `@spin`. -/
abbrev bmap : rmap (block dtyp) := ocfg_map (blks (df_instrs dS))
/-- The block named `s`. -/
def bAt (s : String) : Option (block dtyp) := RM.find (nm s) bmap
/-- The block named `s`, as a block. -/
def blk (s : String) : block dtyp := (bAt s).getD default

set_option maxRecDepth 100000 in
theorem dS_name : dc_name (df_prototype dS) = nm "spin" := by decide +kernel

/-- The block run at step `i`: `while.cond` at even steps, `while.body` at odd ones. -/
def sN (i : Nat) : String := if i % 2 = 0 then "while.cond" else "while.body"
/-- The block it is entered from: `entry`, then the previous one. -/
def fN : Nat → String
  | 0 => "entry"
  | i + 1 => sN i

/-- One block's phis and code from `l`, entered from `f`. -/
def stepL (l : local_env) (f s : String) : local_env :=
  match phiVals l (nm f) (blk_phis (blk s)) with
  | some vs => (codeLocals (addAll l vs) (blk_code (blk s))).getD l
  | none => l

/-- `@spin`'s locals on entry with argument `n`. -/
def L0 (n : Z) : local_env := (argFrame dS [(DTYPE_Base (DTYPE_I 32), i32v n)]).stack_vars
/-- `putchar`'s result on the byte `x` (`RelF4.putchar_spec`). -/
def pcRet (x : Integers.bit_int 32) : dvalue :=
  DVALUE_Base (DVALUE_I 8 (Integers.repr 8 (Integers.unsigned 32 x)))
/-- The locals `entry` leaves at argument `n`: `%add = 48 + n` (`entry_add` checks it against
`entry`'s first instruction), and `%call` written with `putchar`'s result on `48 + n`. -/
def Lc (n : Z) : local_env :=
  Maps.add (nm "call") (pcRet (Integers.repr 32 (48 + n))) (Maps.add (nm "add") (i32v (48 + n)) (L0 n))

/-- The locals before step `i` of the loop, from `n = 1`. -/
def Lk : Nat → local_env
  | 0 => Lc 1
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

set_option maxRecDepth 100000 in
/-- **The period**: two rounds from step 1 bring the locals back. -/
theorem Lk_3 : Lk 3 = Lk 1 := rmap_eq_of_beq _ _ (by decide +kernel)

theorem sN_add2 (i : Nat) : sN (i + 2) = sN i := by
  simp only [sN, Nat.add_mod_right]
theorem fN_add2 (i : Nat) : fN (i + 1 + 2) = fN (i + 1) := by
  simp only [fN, sN_add2]

theorem Lk_period (j : Nat) : Lk (j + 3) = Lk (j + 1) := by
  induction j with
  | zero => exact Lk_3
  | succ j ih =>
    show stepL (Lk (j + 3)) (fN (j + 3)) (sN (j + 3)) = stepL (Lk (j + 1)) (fN (j + 1)) (sN (j + 1))
    rw [ih, show j + 3 = j + 1 + 2 by omega, sN_add2, fN_add2]

theorem Lk_mod (i : Nat) : Lk (i + 1) = Lk (i % 2 + 1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases i with _ | _ | i
    · rfl
    · rfl
    · rw [show i + 2 + 1 = i + 3 by omega, Lk_period, ih i (by omega)]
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

set_option maxRecDepth 100000 in
/-- The kernel-checked facts of steps `0..2`: phis and code evaluate, and at `while.cond`
`%tobool` is true. -/
theorem steps_ok : ∀ i, i < 3 →
    (phiVals (Lk i) (nm (fN i)) (blk_phis (blk (sN i)))).isSome = true ∧
    (codeLocals (addAll (Lk i) ((phiVals (Lk i) (nm (fN i)) (blk_phis (blk (sN i)))).getD []))
      (blk_code (blk (sN i)))).isSome = true ∧
    (sN i = "while.body" ∨ condOK (Maps.lookup (nm "tobool") (Lk (i + 1))) true = true) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bAt_some : (bAt "while.cond").isSome = true ∧ (bAt "while.body").isSome = true := by decide +kernel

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

set_option maxRecDepth 100000 in
theorem term_cond : brOf (blk_term (blk "while.cond")) = some (nm "tobool", nm "while.body", nm "while.end") := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem term_body : br1Of (blk_term (blk "while.body")) = some (nm "while.cond") := by decide +kernel
set_option maxRecDepth 100000 in
theorem term_entry : br1Of (blk_term (blk "entry")) = some (nm "while.cond") := by decide +kernel

theorem find_blk (x : String) (h : (bAt x).isSome = true) : RM.find (nm x) bmap = some (blk x) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  show bAt x = _
  simp only [blk, hv, Option.getD_some]

section Run
variable (S : FusedS) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)

/-- A step's phis and code, from the kernel facts, leave `Lk (i + 1)`. -/
theorem stepBlk (i : Nat) (hi : i < 3) {R O : Type} (r : Runner R O) (k : block_id ⊕ dvalue → CFGtop R)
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

/-- Steps `0..2`: `while.cond` jumps to `while.body`, `while.body` to `while.cond`. -/
theorem stepAll (i : Nat) (hi : i < 3) {R O : Type} (r : Runner R O) (k : block_id ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_block (blk (sN i)) (nm (fN i)) va) k) (withLocals S (Lk i)))
      (r.run (k (.inl (nm (sN (i + 1))))) (withLocals S (Lk (i + 1)))) := by
  refine stepBlk S va i hi r k _ _ (fun k => ?_)
  have hcond : ∀ j, j < 3 → sN j = "while.cond" →
      TauTo (r.run (ITree.bind (denote_terminator (blk_term (blk (sN j)))) k) (withLocals S (Lk (j + 1))))
        (r.run (k (.inl (nm "while.body"))) (withLocals S (Lk (j + 1)))) := by
    intro j hj hs
    have hc := (steps_ok j hj).2.2
    rw [hs] at hc ⊢
    have hc' : condOK (Maps.lookup (nm "tobool") (Lk (j + 1))) true = true :=
      hc.resolve_left (by decide)
    obtain ⟨c, hc, hce⟩ := condOK_spec hc'
    obtain ⟨iid, dt, md, ht⟩ := brOf_spec term_cond
    rw [ht]
    refine (VRun_term_br r iid dt (EXP_Ident (ID_Local _)) _ _ md k (withLocals S (Lk (j + 1))) c hc).trans (.of_eq ?_)
    rw [hce]; rfl
  rcases i with _ | _ | i
  · exact hcond 0 hi rfl
  · obtain ⟨iid, md, ht⟩ := br1Of_spec term_body
    show TauTo (r.run (ITree.bind (denote_terminator (blk_term (blk "while.body"))) k) _) _
    rw [ht]
    exact .of_eq (VRun_term_br1 r iid _ md k _)
  · obtain rfl : i = 0 := by omega
    exact hcond 2 hi rfl

/-- **`@spin`'s loop at `n = 1` spins**: entered at `while.cond` from `entry` with the locals
`entry` leaves (`Lc 1`), `@spin`'s graph cycles `while.cond`/`while.body` for ever, under every
runner and continuation. -/
theorem spin_loopSpins {R O : Type} (r : Runner R O) (K : (block_id × block_id) ⊕ dvalue → CFGtop R) :
    Spins (r.run (ITree.bind (denote_ocfg_map bmap va (nm "entry", nm "while.cond")) K) (withLocals S (Lc 1))) := by
  have hb : ∀ i, RM.find (nm (sN i)) bmap = some (blk (sN i)) := by
    intro i
    unfold sN; split
    · exact find_blk _ bAt_some.1
    · exact find_blk _ bAt_some.2
  have hbody : ∀ i (k : block_id ⊕ dvalue → CFGtop R),
      TauTo (r.run (ITree.bind (denote_block (blk (sN i)) (nm (fN i)) va) k) (withLocals S (Lk i)))
        (r.run (k (.inl (nm (sN (i + 1))))) (withLocals S (Lk (i + 1)))) := by
    intro i k
    rcases i with _ | i
    · exact stepAll S va 0 (by omega) r k
    · have e1 : Lk (i + 1) = Lk (i % 2 + 1) := Lk_mod i
      have e2 : Lk (i + 1 + 1) = Lk (i % 2 + 1 + 1) := by
        show stepL (Lk (i + 1)) (fN (i + 1)) (sN (i + 1)) = stepL (Lk (i % 2 + 1)) (fN (i % 2 + 1)) (sN (i % 2 + 1))
        rw [e1]; simp only [fN, sN, Nat.add_mod, Nat.mod_mod]
      have hs : sN (i + 1) = sN (i % 2 + 1) := by simp only [sN, Nat.add_mod, Nat.mod_mod]
      have hs2 : sN (i + 1 + 1) = sN (i % 2 + 1 + 1) := by simp only [sN, Nat.add_mod, Nat.mod_mod]
      have hf : fN (i + 1) = fN (i % 2 + 1) := by simp only [fN, sN, Nat.mod_mod]
      have := stepAll S va (i % 2 + 1) (by omega) r k
      rw [e1, e2, hs, hs2, hf]
      exact this
  have := spins_of_blocks r bmap va K (fun i => nm (fN i)) (fun i => nm (sN i))
    (fun i => blk (sN i)) (fun i => withLocals S (Lk i)) (fun i => rfl) hb hbody
  exact this

end Run

/-! ## Rule 6 -/

set_option maxRecDepth 100000 in
/-- Instance: at `n = 1`, `while.cond`'s `%tobool` is `1` (stay in the loop). -/
theorem spin_n1_stays :
    condOK (Maps.lookup (nm "tobool") (stepL (Lc 1) "entry" "while.cond")) true = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Mutation**: at `n = 0` (`argc = 0`), `while.cond`'s `%tobool` is `0`: the branch leaves for
`while.end`, so the spin needs `n ≠ 0`. -/
theorem spin_n0_exits :
    condOK (Maps.lookup (nm "tobool") (stepL (Lc 0) "entry" "while.cond")) false = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `entry` prints `'1'` at `n = 1`: `%add` is `49`, the argument of the `putchar` call. -/
theorem add_49 : Maps.lookup (nm "add") (Lc 1) = some (i32v 49) := by decide +kernel

set_option maxRecDepth 100000 in
/-- `Lc`'s `%add` is the one `entry`'s first instruction (`add nsw i32 48, %n`) computes from
`L0 1`, evaluated by `instrLocals` on the program's own instruction. -/
theorem entry_add :
    ((instrLocals (L0 1) (blk_code (blk "entry"))[0]!).map (Maps.lookup (nm "add"))) =
      some (some (i32v 49)) := by decide +kernel

end Equiv.Differences.Vellvm.D0035SpinC
