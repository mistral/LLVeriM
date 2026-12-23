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
# D-0035, `spin_cpp_nt.O0`, Vellvm side: `@_Z4spinj(1)`'s loop cycles

`spin_cpp_nt.O0.ll`'s `@_Z4spinj(i32 %k)` prints `'0' + k` (`putchar`) in `entry`, then runs
`while.cond` (`%k.addr.0 = phi [%k, entry], [%xor, while.body]`; `%cmp = icmp ne i32 %k.addr.0, 0`;
`br %cmp, while.body, while.end`) and `while.body` (`%xor = xor i32 %k.addr.0, 2`;
`br while.cond`). `@main` calls `@_Z4spinj(argc)`, and `argc` is `1` under Vellvm's `interpreter`.
At `k = 1` the phi takes `1, 3, 1, 3, …`, never `0`.

The program is Vellvm's AST of the dump (`vellvm_prog%`), not a restatement.

* `spin_loopSpins`: from `entry`'s exit to `while.cond`, with the locals `entry` leaves at `k = 1`
  (`%add = 49`, `%call` = `putchar`'s result on `49`), `@_Z4spinj`'s graph spins (`Spins`) under
  every runner: `while.cond` → `while.body` → `while.cond` …, with no event. The locals are computed
  by the kernel (`Lk`, period 4 from step 2: one round with `k.addr.0 = 1`, one with `3`).
  `entry_add` checks `Lc`'s `%add` against `entry`'s own first instruction.
* Rule 6: instance `spin_k1_stays` (at `k = 1` the first `%cmp` is `1`, and `cmp_k3` shows the
  second round's `%cmp`, at `k.addr.0 = 3`, is `1` too). Mutations: `spin_k0_exits` (at `k = 0` the
  first `%cmp` is `0`, the branch leaves for `while.end`), and `spin_k2_exits` (at `k = 2`, the
  `xor` gives `0` and the second `%cmp` is `0`): the spin needs the phi's cycle to avoid `0`.

The composition `@main` → `@_Z4spinj(1)` → `putchar(49)`'s `IO_stdout [49]` → this loop into
`ObsV (runV qP) (.div c)` is `D0035SpinCppRun.obs_spincpp`.

The axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Differences.Vellvm.D0035SpinCpp
attribute [local instance] IPZ IPZTheory
set_option warn.classDefReducibility false
attribute [local instance] dvalue_eq_dec

/-- `spin_cpp_nt.O0`, the parsed program. -/
def q : Equiv.Corr.VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/bench/cases/f5/ll/spin_cpp_nt.O0.ll.v.ast"
/-- Its `@_Z4spinj`. -/
def dS : definition dtyp (cfg dtyp) := q.m_definitions[0]!
/-- An `i32` value. -/
def i32v (n : Z) : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 n))
/-- A named local or block. -/
def nm (s : String) : raw_id := Name (string.ofString s)
/-- The block map of `@_Z4spinj`. -/
abbrev bmap : rmap (block dtyp) := ocfg_map (blks (df_instrs dS))
/-- The block named `s`. -/
def bAt (s : String) : Option (block dtyp) := RM.find (nm s) bmap
/-- The block named `s`, as a block. -/
def blk (s : String) : block dtyp := (bAt s).getD default

set_option maxRecDepth 100000 in
theorem dS_name : dc_name (df_prototype dS) = nm "_Z4spinj" := by decide +kernel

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

/-- `@_Z4spinj`'s locals on entry with argument `n`. -/
def L0 (n : Z) : local_env := (argFrame dS [(DTYPE_Base (DTYPE_I 32), i32v n)]).stack_vars
/-- `putchar`'s result on the byte `x` (`RelF4.putchar_spec`). -/
def pcRet (x : Integers.bit_int 32) : dvalue :=
  DVALUE_Base (DVALUE_I 8 (Integers.repr 8 (Integers.unsigned 32 x)))
/-- The locals `entry` leaves at argument `n`: `%add = 48 + n` (`entry_add` checks it against
`entry`'s first instruction), and `%call` written with `putchar`'s result on `48 + n`. -/
def Lc (n : Z) : local_env :=
  Maps.add (nm "call") (pcRet (Integers.repr 32 (48 + n))) (Maps.add (nm "add") (i32v (48 + n)) (L0 n))

/-- The locals before step `i` of the loop, from `k = 1`. -/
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
/-- **The period**: two rounds (`k.addr.0 = 1`, then `3`) from step 2 bring the locals back. -/
theorem Lk_6 : Lk 6 = Lk 2 := rmap_eq_of_beq _ _ (by decide +kernel)

theorem sN_add2 (i : Nat) : sN (i + 2) = sN i := by
  simp only [sN, Nat.add_mod_right]
theorem sN_add4 (i : Nat) : sN (i + 4) = sN i := by
  rw [show i + 4 = i + 2 + 2 by omega, sN_add2, sN_add2]
theorem fN_add4 (i : Nat) : fN (i + 1 + 4) = fN (i + 1) := by
  simp only [fN, sN_add4]

theorem Lk_period (j : Nat) : Lk (j + 6) = Lk (j + 2) := by
  induction j with
  | zero => exact Lk_6
  | succ j ih =>
    show stepL (Lk (j + 6)) (fN (j + 6)) (sN (j + 6)) = stepL (Lk (j + 2)) (fN (j + 2)) (sN (j + 2))
    rw [ih, show j + 6 = j + 1 + 1 + 4 by omega, fN_add4, sN_add4]

theorem Lk_mod (i : Nat) : Lk (i + 2) = Lk (i % 4 + 2) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 4
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
      rw [show j + 4 + 2 = j + 6 by omega, Lk_period, ih j (by omega)]
      congr 2; omega

theorem sN_eq {a b : Nat} (h : a % 2 = b % 2) : sN a = sN b := by
  simp only [sN, h]
theorem fN_mod (i : Nat) : fN (i + 2) = fN (i % 4 + 2) := by
  simp only [fN]; exact sN_eq (by omega)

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
/-- The kernel-checked facts of steps `0..5`: phis and code evaluate, and at `while.cond`
`%cmp` is true. -/
theorem steps_ok : ∀ i, i < 6 →
    (phiVals (Lk i) (nm (fN i)) (blk_phis (blk (sN i)))).isSome = true ∧
    (codeLocals (addAll (Lk i) ((phiVals (Lk i) (nm (fN i)) (blk_phis (blk (sN i)))).getD []))
      (blk_code (blk (sN i)))).isSome = true ∧
    (sN i = "while.body" ∨ condOK (Maps.lookup (nm "cmp") (Lk (i + 1))) true = true) := by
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
theorem term_cond : brOf (blk_term (blk "while.cond")) = some (nm "cmp", nm "while.body", nm "while.end") := by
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
theorem stepBlk (i : Nat) (hi : i < 6) {R O : Type} (r : Runner R O) (k : block_id ⊕ dvalue → CFGtop R)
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

/-- Steps `0..5`: `while.cond` jumps to `while.body`, `while.body` to `while.cond`. -/
theorem stepAll (i : Nat) (hi : i < 6) {R O : Type} (r : Runner R O) (k : block_id ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_block (blk (sN i)) (nm (fN i)) va) k) (withLocals S (Lk i)))
      (r.run (k (.inl (nm (sN (i + 1))))) (withLocals S (Lk (i + 1)))) := by
  refine stepBlk S va i hi r k _ _ (fun k => ?_)
  have hcond : ∀ j, j < 6 → sN j = "while.cond" →
      TauTo (r.run (ITree.bind (denote_terminator (blk_term (blk (sN j)))) k) (withLocals S (Lk (j + 1))))
        (r.run (k (.inl (nm "while.body"))) (withLocals S (Lk (j + 1)))) := by
    intro j hj hs
    have hc := (steps_ok j hj).2.2
    rw [hs] at hc ⊢
    have hc' : condOK (Maps.lookup (nm "cmp") (Lk (j + 1))) true = true :=
      hc.resolve_left (by decide)
    obtain ⟨c, hc, hce⟩ := condOK_spec hc'
    obtain ⟨iid, dt, md, ht⟩ := brOf_spec term_cond
    rw [ht]
    refine (VRun_term_br r iid dt (EXP_Ident (ID_Local _)) _ _ md k (withLocals S (Lk (j + 1))) c hc).trans (.of_eq ?_)
    rw [hce]; rfl
  have hb1 : sN i = "while.body" →
      TauTo (r.run (ITree.bind (denote_terminator (blk_term (blk (sN i)))) k) (withLocals S (Lk (i + 1))))
        (r.run (k (.inl (nm "while.cond"))) (withLocals S (Lk (i + 1)))) := by
    intro hs
    obtain ⟨iid, md, ht⟩ := br1Of_spec term_body
    rw [hs, ht]
    exact .of_eq (VRun_term_br1 r iid _ md k _)
  have hs1 : ∀ j, sN (j + 1) = if sN j = "while.cond" then "while.body" else "while.cond" := by
    intro j; simp only [sN]; split <;> split <;> simp_all <;> omega
  by_cases hs : sN i = "while.cond"
  · rw [hs1, ite_eq_left_of_eq_true _ _ (eq_true hs)]; exact hcond i hi hs
  · have hs' : sN i = "while.body" := by
      unfold sN at hs ⊢; split <;> simp_all
    rw [hs1, ite_eq_right_of_eq_false _ _ (eq_false hs)]; exact hb1 hs'

/-- **`@_Z4spinj`'s loop at `k = 1` spins**: entered at `while.cond` from `entry` with the locals
`entry` leaves (`Lc 1`), `@_Z4spinj`'s graph cycles `while.cond`/`while.body` for ever, under every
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
    by_cases hi : i < 6
    · exact stepAll S va i hi r k
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have e1 : Lk (j + 2) = Lk (j % 4 + 2) := Lk_mod j
      have hs : sN (j + 2) = sN (j % 4 + 2) := sN_eq (by omega)
      have hs2 : sN (j + 2 + 1) = sN (j % 4 + 2 + 1) := sN_eq (by omega)
      have hf : fN (j + 2) = fN (j % 4 + 2) := fN_mod j
      have e2 : Lk (j + 2 + 1) = Lk (j % 4 + 2 + 1) := by
        show stepL (Lk (j + 2)) (fN (j + 2)) (sN (j + 2)) = stepL (Lk (j % 4 + 2)) (fN (j % 4 + 2)) (sN (j % 4 + 2))
        rw [e1, hf, hs]
      have := stepAll S va (j % 4 + 2) (by omega) r k
      rw [e1, e2, hs, hs2, hf]
      exact this
  have := spins_of_blocks r bmap va K (fun i => nm (fN i)) (fun i => nm (sN i))
    (fun i => blk (sN i)) (fun i => withLocals S (Lk i)) (fun i => rfl) hb hbody
  exact this

end Run

/-! ## Rule 6 -/

set_option maxRecDepth 100000 in
/-- Instance: at `k = 1`, `while.cond`'s first `%cmp` is `1` (stay in the loop). -/
theorem spin_k1_stays :
    condOK (Maps.lookup (nm "cmp") (stepL (Lc 1) "entry" "while.cond")) true = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- At `k = 1`, the second round's `%cmp`, at `k.addr.0 = 1 xor 2 = 3`, is `1` too. -/
theorem cmp_k3 : condOK (Maps.lookup (nm "cmp") (Lk 3)) true = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Mutation**: at `k = 0` (`argc = 0`), `while.cond`'s first `%cmp` is `0`: the branch leaves for
`while.end`. -/
theorem spin_k0_exits :
    condOK (Maps.lookup (nm "cmp") (stepL (Lc 0) "entry" "while.cond")) false = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Mutation**: at `k = 2`, the first `%cmp` is `1`, but `while.body`'s `xor` gives `0`, and the
second `%cmp` is `0`: the loop leaves for `while.end` after one round. -/
theorem spin_k2_exits :
    condOK (Maps.lookup (nm "cmp") (stepL (Lc 2) "entry" "while.cond")) true = true ∧
    condOK (Maps.lookup (nm "cmp")
      (stepL (stepL (stepL (Lc 2) "entry" "while.cond") "while.cond" "while.body") "while.body" "while.cond"))
      false = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `entry` prints `'1'` at `k = 1`: `%add` is `49`, the argument of the `putchar` call. -/
theorem add_49 : Maps.lookup (nm "add") (Lc 1) = some (i32v 49) := by decide +kernel

set_option maxRecDepth 100000 in
/-- `Lc`'s `%add` is the one `entry`'s first instruction (`add nsw i32 48, %k`) computes from
`L0 1`, evaluated by `instrLocals` on the program's own instruction. -/
theorem entry_add :
    ((instrLocals (L0 1) (blk_code (blk "entry"))[0]!).map (Maps.lookup (nm "add"))) =
      some (some (i32v 49)) := by decide +kernel

end Equiv.Differences.Vellvm.D0035SpinCpp
