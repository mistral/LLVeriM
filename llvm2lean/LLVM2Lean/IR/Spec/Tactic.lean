import LLVM2Lean.IR.Spec.Block
import LLVM2Lean.IR.Spec.Norm
import Std.Tactic.Do
import Lean.Elab.Tactic.Basic

/-!
# The LLVM simplification set, `llvm_simp` and `vcs_eq`

The set below normalises a walk's hypotheses on a literal module: the per-construct specs
(`Spec/Inst.lean`, `Spec/Block.lean`) turn a block into `match`/`if` programs, the walk splits
them, and the set rewrites each branch's new hypothesis. On a literal environment and a literal
function this resolves every operand read and every block lookup (the impossible branch closes,
the value is substituted), and closes the UB branch of every opcode that has no UB, so the
remaining VCs are the program's own side conditions and the postcondition (docs: program logic, "The
block view"). The walks over owned memory, `llvm_lvcgen` and `llvm_bwalk`, list it by name
(`llvmNames`, `IR/Own/VCGen.lean`); `vcgen` takes it as `simplifying_assumptions [set]`.

The set:
* environment and array literals: `List.getElem?_toArray`, `List.getElem?_cons_*`,
  `List.push_toArray`, `List.cons_append`, `List.nil_append`;
* option and equality plumbing: `Option.some.injEq`, `forall_eq'`, `some_eq_none_eq_false`,
  `Bool.false_eq_true`;
* attribute records on literals: `ParamAttrs.plain_mk`, `Option.isNone_none` and
  `Option.isNone_some`, so that `ParamAttrs.plain` is decided either way (a `range` attribute makes
  a record not `plain`: `Spec.checkAttrsFull_range`); full capture keeps the named `.all`
  normal form (`Captures.mk_all`), while full-capture comparisons reduce to component
  comparisons (`Captures.beq_all`);
* the fields a function's exit tests on its literal parameter records (`retBad`, `retViol`,
  `exitParams`): `returned`, `deadOnReturn`, `deadOnUnwind` and `initializes` (with
  `List.isEmpty_cons`) (`ParamAttrs.returned_mk`, …), and `retViol` on a literal list
  (`retViol_nil`, `retViol_cons_mk`), so that a function with `initializes` or `dead_on_*`
  parameters leaves no branch on a literal attribute value; and `writable`
  (`ParamAttrs.writable_mk`), which a call's ABI step tests (`ParamAttrs.abiAction`,
  `ParamAttrs.ptrChecked`);
* negative literals: `add_m1_8`, …, `add_m1_64` write `x + (2ʷ - 1)#w` (LLVM's `add %x, -1`) as
  `x - 1#w`, which the kernel never unfolds through the literal (`add_m1_64`);
* the UB check of each opcode (`ubDec_*`) and `PVal.mayBe` on defined values;
* the size check of an `alloca` (`maxAlloc_le_eq`);
* whether a call has a `byval` argument (`anyByval_nil`, `anyByval_cons`, `Option.isSome_none`,
  `Option.isSome_some`), so that a call without one gets no VC from its copies' charge
  (`Spec.chargeCopies_call`, `Spec.releaseCopies_call`);
* the normal forms of the unary integer intrinsics on a defined operand (`abs_val`, …).

The set rewrites hypotheses and the `wp`'s state arguments (`vcgen`'s `simplifying_assumptions`),
not the postcondition itself: a value rewritten in a hypothesis (such as `x - 1#w`) reaches the
conclusion by substitution, but an edge's environment stays `Env.jump ρ k vs` there; `jump_all` and
`jump_all_mk` compute it.

`vcs_eq n` fails unless exactly `n` goals are open: placed after a walk, it pins the number of VCs
a block gives.
-/

namespace LLVM2Lean.IR.Logic
open FVM

theorem toArray_append_toArray {α : Type _} (l₁ l₂ : List α) :
    l₁.toArray ++ l₂.toArray = (l₁ ++ l₂).toArray := by simp

theorem some_eq_none_eq_false {α : Type _} (a : α) : (some a = none) = False := by simp
theorem none_eq_some_eq_false {α : Type _} (a : α) : (none = some a) = False := by simp

section ubDec
variable {w : Nat} (a b : PVal w)

theorem ubDec_add : IBinOp.ubDec .add a b = false := rfl
theorem ubDec_sub : IBinOp.ubDec .sub a b = false := rfl
theorem ubDec_mul : IBinOp.ubDec .mul a b = false := rfl
theorem ubDec_shl : IBinOp.ubDec .shl a b = false := rfl
theorem ubDec_lshr : IBinOp.ubDec .lshr a b = false := rfl
theorem ubDec_ashr : IBinOp.ubDec .ashr a b = false := rfl
theorem ubDec_and : IBinOp.ubDec .and a b = false := rfl
theorem ubDec_or : IBinOp.ubDec .or a b = false := rfl
theorem ubDec_xor : IBinOp.ubDec .xor a b = false := rfl
theorem ubDec_udiv : IBinOp.ubDec .udiv a b = b.mayBe 0 := by
  simp [IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv]
theorem ubDec_urem : IBinOp.ubDec .urem a b = b.mayBe 0 := by
  simp [IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv]
theorem ubDec_sdiv :
    IBinOp.ubDec .sdiv a b = (b.mayBe 0 || a.mayBe (BitVec.intMin w) && b.mayBe (-1)) := by
  simp [IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv]
theorem ubDec_srem :
    IBinOp.ubDec .srem a b = (b.mayBe 0 || a.mayBe (BitVec.intMin w) && b.mayBe (-1)) := by
  simp [IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv]

end ubDec

/-! Projections of syntax literals: `Sym.simp` does not reduce a projection of a constructor, so a
lookup in a literal function needs them as rewrite rules. -/

theorem Func.toDecl_mk (d : Decl) (p : Option Const) (bs : Array Block) (dl : Nat) :
    (Func.mk d p bs dl).toDecl = d := rfl
theorem Func.blocks_mk (d : Decl) (p : Option Const) (bs : Array Block) (dl : Nat) :
    (Func.mk d p bs dl).blocks = bs := rfl
theorem Decl.attrs_mk (n : String) (t : FnTy) (pa : List ParamAttrs) (ra : ParamAttrs)
    (a : FnAttrs) (cc : Option CallConv) : (Decl.mk n t pa ra a cc).attrs = a := rfl
theorem Decl.paramAttrs_mk (n : String) (t : FnTy) (pa : List ParamAttrs) (ra : ParamAttrs)
    (a : FnAttrs) (cc : Option CallConv) : (Decl.mk n t pa ra a cc).paramAttrs = pa := rfl
theorem Decl.retAttrs_mk (n : String) (t : FnTy) (pa : List ParamAttrs) (ra : ParamAttrs)
    (a : FnAttrs) (cc : Option CallConv) : (Decl.mk n t pa ra a cc).retAttrs = ra := rfl
theorem Block.inherit_mk (d : Option Label) (k : Nat) (ps : List Ty) (is : List Inst) (t : Term)
    (lp : Option LandingPad) : (Block.mk d k ps is t lp).inherit = k := rfl
theorem Block.insts_mk (d : Option Label) (k : Nat) (ps : List Ty) (is : List Inst) (t : Term)
    (lp : Option LandingPad) : (Block.mk d k ps is t lp).insts = is := rfl
theorem Block.term_mk (d : Option Label) (k : Nat) (ps : List Ty) (is : List Inst) (t : Term)
    (lp : Option LandingPad) : (Block.mk d k ps is t lp).term = t := rfl
theorem Block.landing_mk (d : Option Label) (k : Nat) (ps : List Ty) (is : List Inst) (t : Term)
    (lp : Option LandingPad) : (Block.mk d k ps is t lp).landing = lp := rfl
theorem ParamAttrs.returned_mk (a b c d e f g h i : Bool) (j k l : Bool) (al : Option Nat)
    (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr by_ : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10)) :
    (ParamAttrs.mk a b c d e f g h i j k l al de dn cp cra r re sr by_ ini dbn ab nfc).returned = j :=
  rfl
theorem ParamAttrs.writable_mk (a b c d e f g h i : Bool) (j k l : Bool) (al : Option Nat)
    (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr by_ : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10)) :
    (ParamAttrs.mk a b c d e f g h i j k l al de dn cp cra r re sr by_ ini dbn ab nfc).writable = c :=
  rfl
theorem ParamAttrs.deadOnUnwind_mk (a b c d e f g h i : Bool) (j k l : Bool) (al : Option Nat)
    (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr by_ : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10)) :
    (ParamAttrs.mk a b c d e f g h i j k l al de dn cp cra r re sr by_ ini dbn ab nfc).deadOnUnwind = k :=
  rfl
theorem ParamAttrs.deadOnReturn_mk (a b c d e f g h i : Bool) (j k l : Bool) (al : Option Nat)
    (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr by_ : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10)) :
    (ParamAttrs.mk a b c d e f g h i j k l al de dn cp cra r re sr by_ ini dbn ab nfc).deadOnReturn = l :=
  rfl
theorem ParamAttrs.initializes_mk (a b c d e f g h i : Bool) (j k l : Bool) (al : Option Nat)
    (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr by_ : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10)) :
    (ParamAttrs.mk a b c d e f g h i j k l al de dn cp cra r re sr by_ ini dbn ab nfc).initializes =
      ini :=
  rfl
theorem FnAttrs.nounwind_mk (me : MemEffects) (a b c d e f g h i j : Bool)
    (as : Option (Nat × Option Nat)) (af : Option String) (az ar an afr ncp fe rt : Bool)
    (crj : List Nat) (nli onn : Bool) (sr : Option ParamAttrs) :
    (FnAttrs.mk me a b c d e f g h i j as af az ar an afr ncp fe rt crj nli onn
      sr).nounwind = b := rfl
theorem FnAttrs.noreturn_mk (me : MemEffects) (a b c d e f g h i j : Bool)
    (as : Option (Nat × Option Nat)) (af : Option String) (az ar an afr ncp fe rt : Bool)
    (crj : List Nat) (nli onn : Bool) (sr : Option ParamAttrs) :
    (FnAttrs.mk me a b c d e f g h i j as af az ar an afr ncp fe rt crj nli onn
      sr).noreturn = d := rfl
theorem FnAttrs.norecurse_mk (me : MemEffects) (a b c d e f g h i j : Bool)
    (as : Option (Nat × Option Nat)) (af : Option String) (az ar an afr ncp fe rt : Bool)
    (crj : List Nat) (nli onn : Bool) (sr : Option ParamAttrs) :
    (FnAttrs.mk me a b c d e f g h i j as af az ar an afr ncp fe rt crj nli onn
      sr).norecurse = i := rfl

/-- A jump from a literal environment: the inherited prefix and the edge's values. -/
@[simp] theorem Env.jump_toArray (l : List Val) (k : Nat) (vs : List Val) :
    Env.jump l.toArray k vs = (l.take k ++ vs).toArray := by
  simp [Env.jump]

/-- A jump that inherits the whole literal environment `l` and pushes `vs`. -/
theorem jump_all (l : List Val) (m : Nat) (vs : List Val) (hm : m = l.length) :
    Env.jump l.toArray m vs = (l ++ vs).toArray := by
  subst hm; rw [Env.jump_toArray]; simp

/-- `jump_all` on the constructor form `{ toList := l }` that the VCs show. -/
theorem jump_all_mk (l : List Val) (m : Nat) (vs : List Val) (hm : m = l.length) :
    Env.jump (Array.mk l) m vs = Array.mk (l ++ vs) := by
  first
  | exact jump_all l m vs hm
  | (subst hm; simp [Env.jump])

/-! The `tail` flag of a call: `c.tail == .tail || c.tail == .musttail` on a literal kind. -/
theorem tail_none_beq_tail : (TailKind.none == .tail) = false := rfl
theorem tail_none_beq_musttail : (TailKind.none == .musttail) = false := rfl
theorem tail_notail_beq_tail : (TailKind.notail == .tail) = false := rfl
theorem tail_notail_beq_musttail : (TailKind.notail == .musttail) = false := rfl
theorem tail_tail_beq_tail : (TailKind.tail == .tail) = true := rfl
theorem tail_musttail_beq_musttail : (TailKind.musttail == .musttail) = true := rfl

/-- `allocaStep`'s size check on a literal size: `Mem.maxAlloc` as a numeral, which the simplifier
compares with the size, so the UB branch of an `alloca` below `2^63` bytes closes. -/
theorem maxAlloc_le_eq (n : Nat) : (Mem.maxAlloc ≤ n) = (9223372036854775808 ≤ n) := rfl

/-! **Negative literals.** LLVM spells `x - 1` as `add %x, -1`, which reaches the VCs as
`x + (2ʷ - 1)#w`. Reducing that term unfolds `Nat.add` through the literal one unit at a time
(`BitVec.add` is `ofNat w (x.toNat + y.toNat)`, and `Nat.add` recurses on its second argument),
which a kernel conversion may ask for: minutes, then deep recursion. `x - 1#w` is the same value
with the literal first (`BitVec.sub` is `ofNat w ((2ʷ - y.toNat) + x.toNat)`), so the kernel stops
at once on the variable. Each proof rewrites the literal's `toNat` by `rfl` (a closed term the
kernel computes with big numbers). -/

/-- `x + 255#8 = x - 1#8` (`add i8 %x, -1`). -/
theorem add_m1_8 (x : BitVec 8) : x + 255#8 = x - 1#8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, show (255#8).toNat = 255 from rfl,
    show (1#8).toNat = 1 from rfl, show 2 ^ 8 - 1 = 255 from rfl, Nat.add_comm]

/-- `x + 65535#16 = x - 1#16` (`add i16 %x, -1`). -/
theorem add_m1_16 (x : BitVec 16) : x + 65535#16 = x - 1#16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, show (65535#16).toNat = 65535 from rfl,
    show (1#16).toNat = 1 from rfl, show 2 ^ 16 - 1 = 65535 from rfl, Nat.add_comm]

/-- `x + 4294967295#32 = x - 1#32` (`add i32 %x, -1`). -/
theorem add_m1_32 (x : BitVec 32) : x + 4294967295#32 = x - 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, show (4294967295#32).toNat = 4294967295 from rfl,
    show (1#32).toNat = 1 from rfl, show 2 ^ 32 - 1 = 4294967295 from rfl, Nat.add_comm]

/-- `x + 18446744073709551615#64 = x - 1#64` (`add i64 %x, -1`). -/
theorem add_m1_64 (x : BitVec 64) : x + 18446744073709551615#64 = x - 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub,
    show (18446744073709551615#64).toNat = 18446744073709551615 from rfl,
    show (1#64).toNat = 1 from rfl, show 2 ^ 64 - 1 = 18446744073709551615 from rfl, Nat.add_comm]

/-! The unary integer intrinsics on a defined operand (`Spec.exec_abs`, …): the value, poison
under the immediate's condition (`IUnIntr.evalBits`). -/

section Unary
variable {w : Nat} (f : Bool) (x : BitVec w)

theorem abs_val : (IUnIntr.abs f).eval (.val x) = PVal.poisonIf (f && x == BitVec.intMin w) x.abs :=
  rfl
theorem ctlz_val : (IUnIntr.ctlz f).eval (.val x) = PVal.poisonIf (f && x == 0) x.clz := rfl
theorem cttz_val : (IUnIntr.cttz f).eval (.val x) = PVal.poisonIf (f && x == 0) x.ctz := rfl
theorem ctpop_val : IUnIntr.ctpop.eval (.val x) = .val x.cpop := rfl
theorem bswap_val : IUnIntr.bswap.eval (.val x) = .val (BitVec.bswap x) := rfl
theorem bitreverse_val : IUnIntr.bitreverse.eval (.val x) = .val x.reverse := rfl

end Unary

/-- The frame pop at a function's exit fails only on an empty frame stack. -/
theorem popFrame_ne_error {m : Mem} (h : m.frames ≠ []) (e : Outcome) : m.popFrame ≠ .error e := by
  unfold Mem.popFrame; split <;> simp_all

end LLVM2Lean.IR.Logic

open Lean Parser Tactic in
/-- The value-layer normal forms for discharging VCs: integer operations, comparisons and
conversions on defined operands, poison propagation; `llvm_simp [h, …]` adds simp lemmas. -/
syntax "llvm_simp" (" [" withoutPosition(term,*) "]")? : tactic

open Lean in
macro_rules
  | `(tactic| llvm_simp) => `(tactic| simp_all [and_assoc, LLVM2Lean.IR.IBinOp.eval, LLVM2Lean.IR.IBinOp.evalBits,
  LLVM2Lean.IR.IBinOp.poisonCond, LLVM2Lean.IR.IBinOp.bits, LLVM2Lean.IR.PVal.poisonIf,
  LLVM2Lean.IR.PVal.lift2, LLVM2Lean.IR.PVal.lift1, LLVM2Lean.IR.ICmpPred.eval,
  LLVM2Lean.IR.ICmpPred.evalBits, LLVM2Lean.IR.ICmpPred.bits, LLVM2Lean.IR.CastOp.eval,
  LLVM2Lean.IR.CastOp.evalBits, LLVM2Lean.IR.CastOp.bits, LLVM2Lean.IR.CastOp.poisonCond,
  LLVM2Lean.IR.PVal.selectWith, LLVM2Lean.IR.IBinOp.shiftOOR, LLVM2Lean.IR.Logic.popFrame_ne_error,
  LLVM2Lean.IR.Logic.Env.jump_toArray])
  | `(tactic| llvm_simp [$ts,*]) => do
    let ls : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ←
      ts.getElems.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    `(tactic| simp_all [$ls,*, and_assoc, LLVM2Lean.IR.IBinOp.eval, LLVM2Lean.IR.IBinOp.evalBits,
  LLVM2Lean.IR.IBinOp.poisonCond, LLVM2Lean.IR.IBinOp.bits, LLVM2Lean.IR.PVal.poisonIf,
  LLVM2Lean.IR.PVal.lift2, LLVM2Lean.IR.PVal.lift1, LLVM2Lean.IR.ICmpPred.eval,
  LLVM2Lean.IR.ICmpPred.evalBits, LLVM2Lean.IR.ICmpPred.bits, LLVM2Lean.IR.CastOp.eval,
  LLVM2Lean.IR.CastOp.evalBits, LLVM2Lean.IR.CastOp.bits, LLVM2Lean.IR.CastOp.poisonCond,
  LLVM2Lean.IR.PVal.selectWith, LLVM2Lean.IR.IBinOp.shiftOOR, LLVM2Lean.IR.Logic.popFrame_ne_error,
  LLVM2Lean.IR.Logic.Env.jump_toArray])

namespace LLVM2Lean.IR.Logic
open FVM

open Lean Elab Tactic in
/-- `vcs_eq n`: fail unless exactly `n` goals are open. Used right after a walk, it checks how
many verification conditions the walk left (one per edge; docs: program logic, "Normal forms and the
simplification set"). -/
elab (name := vcsEq) "vcs_eq " n:num : tactic => do
  let gs ← getGoals
  unless gs.length = n.getNat do
    throwError "expected {n.getNat} verification conditions, got {gs.length}"

end LLVM2Lean.IR.Logic
