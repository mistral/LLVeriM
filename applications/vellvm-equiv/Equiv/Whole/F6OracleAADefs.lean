import Equiv.Whole.F6
import Equiv.Whole.RelocK

/-!
# The relocating witness's definitions

The statement side of the relocation route's oracle. The definitions below are **byte-identical** to
those of `F6OracleAA.lean` and live in the same namespace `Equiv.Whole.F6OracleAA`, so every proof
keeps its names:

* `oracleOf6R Rq`: `oracleOf6` (F6.lean) with its request map as a parameter; `oracleOf6R Rq6` is
  `oracleOf6` by `rfl` (`oracleOf6R_Rq6`);
* `mallocAnsAA`, `Rq6AA`, `oracleOf6AA`: the relocating requests and witness. A `malloc` whose
  Vellvm address `c` is `8 mod 16` (D-0039) is answered `c + relocK`; every other read is answered
  as `Rq6` answers it;
* `BadPlaceAA`: `BadPlace` with its `malloc` arm asking `RelocOk` (RelocK.lean, a **kept premise**:
  the capacity `c + n < 2^47 - relocK` is explicit) at a relocated address, and `PlaceOk` at
  `mallocAlignL` otherwise. `badPlaceAA_imp` shows it is weaker than `BadPlace`;
* `LibOk6StmtAA`: the analogue of `GlueF6.LibOk6Stmt` for `oracleOf6AA` (proved as
  `libOk6StmtAA`).

`relocK` and `RelocOk` are the single copies in `RelocK.lean`. Rule 6 for these definitions:
`heap_gap_reloc_reach`, `mut_capacity`, `mut_offset_aligned`, `mut_place_one`; the statement's own
instance and mutations are in `F6FullAA.lean`.
-/

namespace Equiv.Whole.F6OracleAA

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.InterpretationStack
open Vellvm.Numeric
open Equiv.Whole.F6
open Equiv.Whole.RunHypF3 (FTab VPos AllocaCount EvalTo nextAddr declAlign)
open Equiv.Whole.GlueF4 (headMalloc mallocAlign)
open Equiv.Sim.VInstr (locals)
open Equiv.Whole.RelF6.Reloc (relocK relocK_eq relocK_mod argv_le_relocK relocK_lt RelocOk)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. The request-generic witness -/

section Generic

/-- **`oracleOf6` over a request map `Rq`**: at the chosen entry of `p`'s run, the initial answers
`initAns6`, then the answers of `Rq` along Vellvm's run in F6's machine. `oracleOf6R Rq6` is
`oracleOf6` (`oracleOf6R_Rq6`). -/
noncomputable def oracleOf6R (Rq : VPos → List Req6) (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module) (_file : String) : FVM.Orc :=
  haveI := Classical.propDecidable
  if h : ∃ e, Entry6 p e then
    let e := Classical.choose h
    let ini := initAns6 m e.2.2.2.1
    { int := fun n => if n < ini.length then ini.getD n 0
        else runAns6 (VStep6 (Equiv.Corr.lower p) e.1) Rq e.2.2.2.2 (n - ini.length)
      env := fun _ => 0 }
  else FVM.Orc.zero

/-- `oracleOf6` is the generic witness at `Rq6`. -/
theorem oracleOf6R_Rq6 (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) :
    oracleOf6R Rq6 p m file = oracleOf6 p m file := rfl

end Generic

/-! ## 2. The relocating requests `Rq6AA` -/

section AA

/-- **LLVM2Lean's address for a `malloc` block** whose Vellvm address is `c`: `c + relocK` when
`c ≡ 8 mod 16` (the D-0039 case), else `c` (`malloc_eq_reloc`'s answer). -/
def mallocAnsAA (c : Int) : Nat := if c % 16 = 8 then c.toNat + relocK else c.toNat

/-- **The relocating requests** (provisional `Rq6AA`): `Rq6`, except that a `malloc`'s placement
is answered `mallocAnsAA` of Vellvm's address. A function of the position, like `Rq6`, so
`runAns6`/`ReadsTo6` and their lemmas apply unchanged. -/
def Rq6AA (x : VPos) : List Req6 :=
  match x.top.code with
  | ((IId _, INSTR_Alloca t anns), _) :: _ =>
      [.place (nextAddr x.st.1 (declAlign t anns).toNat).toNat]
  | ((IId _, INSTR_Op op), _) :: _ => opReqs (locals x.st) (Equiv.Sim.VInstr.globals x.st) op
  | _ =>
      if (headMalloc x).isSome then
        [.base .free, .place (mallocAnsAA (nextAddr x.st.1 mallocAlign.toNat))]
      else []

/-- **The relocating witness** (provisional `oracleOf6AA`): `oracleOf6` over `Rq6AA`. -/
noncomputable abbrev oracleOf6AA (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (file : String) : FVM.Orc :=
  oracleOf6R Rq6AA p m file

/-- `mallocAlignL` is `16`. -/
theorem mallocAlignL_eq : mallocAlignL = 16 := rfl

/-- **`BadPlace` with relocation** (provisional `BadPlaceAA`): `BadPlace`'s `alloca` arm
unchanged. Its `malloc` arm is `¬ RelocOk` when Vellvm's address is `8 mod 16` (relocated), and
`¬ PlaceOk` at `mallocAlignL` otherwise, as before. -/
def BadPlaceAA (F : FTab) (x : VPos) : Prop :=
  (∃ (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
      (c : code dtyp) (n : N) (tl : LLVM2Lean.IR.Ty) (al : Nat),
    x.top.code = ((IId id, INSTR_Alloca t anns), md) :: c ∧ AllocaCount F anns x.st n ∧
    Equiv.Bridge.toTy? t = some tl ∧ allocaAlignL t anns = some al ∧
    (tl.allocSize ≠ (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∨
      ¬ PlaceOk x.st.1 (n.toNat * tl.allocSize) al (nextAddr x.st.1 (declAlign t anns).toNat))) ∨
  (∃ (t : dtyp) (e : exp dtyp) (v : dvalue) (vb : dvalue_base),
    headMalloc x = some (t, e) ∧ EvalTo F (some t) e x.st v ∧
    dvalue_to_dvalue_base v = raise_ret vb ∧
    if nextAddr x.st.1 mallocAlign.toNat % 16 = 8 then
      ¬ RelocOk x.st.1 (Z.to_N (dvalue_base_int_unsigned vb)).toNat (nextAddr x.st.1 mallocAlign.toNat)
    else
      ¬ PlaceOk x.st.1 (Z.to_N (dvalue_base_int_unsigned vb)).toNat mallocAlignL
        (nextAddr x.st.1 mallocAlign.toNat))

/-- `PlaceOk` at `mallocAlignL` excludes relocation: the address is 16-aligned. -/
theorem not_reloc_of_placeOk {σ : Vellvm.Semantics.Interfaces.Memory.state} {size : Nat} {c : Int}
    (h : PlaceOk σ size mallocAlignL c) : ¬ c % 16 = 8 := by
  obtain ⟨h0, hS, -⟩ := h
  have ha := hS.aligned
  rw [mallocAlignL_eq] at ha
  omega

/-- **The `malloc` arm only drops `D-0039`**: at a non-relocated address `BadPlaceAA`'s `malloc`
arm is `BadPlace`'s, and at a relocated one `BadPlace` holds whatever the size (the address is
not 16-aligned). So `¬ BadPlace` (`AddrAdmissible`) gives `¬ BadPlaceAA`. -/
theorem badPlaceAA_imp {F : FTab} {x : VPos} (h : BadPlaceAA F x) : BadPlace F x := by
  rcases h with h | ⟨t, e, v, vb, hm, hv, hvb, hP⟩
  · exact .inl h
  · refine .inr ⟨t, e, v, vb, hm, hv, hvb, fun hP' => ?_⟩
    have hn := not_reloc_of_placeOk hP'
    rw [if_neg hn] at hP
    exact hP hP'

/-- **The witness oracle is `LibOk`, relocating form** (provisional `LibOk6StmtAA`, the analogue of
`GlueF6.LibOk6Stmt`, GlueF6.lean:149). It is `LibOk6Stmt` with `oracleOf6AA` for `oracleOf6`, and
the reach arm of `AddrAdmissibleAA`, `∀ Reach6, ¬ BadPlaceAA`, for `AddrAdmissible`. The init arm
is not used, as in `LibOk6Stmt`'s proof. -/
def LibOk6StmtAA : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String), Equiv.Fragment.InF6 p →
    (∀ F x, Reach6 p F x → ¬ BadPlaceAA F x) → Equiv.Whole.LibOk m file (oracleOf6AA p m file)

end AA

end Equiv.Whole.F6OracleAA
