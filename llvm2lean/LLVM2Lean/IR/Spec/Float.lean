import LLVM2Lean.IR.Spec.Float.Pick
import LLVM2Lean.IR.Spec.Float.Basic
import LLVM2Lean.IR.Spec.Float.Contract

/-!
# Specifications of the floating-point instructions

(docs: floating point, "Floating-point instructions"; program logic, "Floating point
specifications")

`@[spec]` lemmas that let `vcgen` step over the floating-point instructions of `Sem/Float.lean`
on literal operands. `Spec/Inst.lean` turns `Inst.exec` into the value step (`Spec.exec_fbin`,
…); the lemmas here take the value step, or the intrinsic call (`Intrinsic.exec`), to its result.

* **Per format.** `vcgen` keys a spec on the literal width of the operands (`.int 64 x`), which
  `FTy.width .double` does not reduce to, so each spec is stated once per format with an implicit
  bit (`half`, `bfloat`, `float`, `double`, `fp128`; `fp_specs`), and once per pair of formats for
  `fptrunc`/`fpext` (`fp_conv_specs`), as instances of the lemmas of `Spec/Float/Basic.lean`.
  Names carry the format, before the suffix if any: `Spec.fbinVal_double`,
  `Spec.fbinVal_double_val`, `Spec.fpext_float_double`.
* **Loads** of a format (`Spec.exec_load_double`, …): the integer load of its width
  (`Mem.load_fp`), as `Spec.exec_load_int`, so that the bits reach the next instruction.
* **On integer operands** (any flags, poison operands): a `match` on the operands' definedness,
  which `vcgen` decides on literal operands, then
  * `fadd` … `frem`, `fneg`, `fptrunc`, `fpext`, `llvm.fma`: `pick` over the candidates of
    `Sem/Float.lean`, whose spec (`Spec.pickM`) is a **∀-spec**: the postcondition must hold for
    every candidate, and for poison when there is none (a flag's poison, `nnan`/`ninf`); an
    internal choice (docs: program logic, "Floating point specifications");
  * `fcmp`, and `uitofp`/`sitofp` without `nsz`: the value, poison under the flags' conditions
    (`PVal.poisonIf`);
  * `fptoui`, `fptosi`: a `match` on `FP.fptoi`, poison where it is `none` (NaN, infinite, out of
    range);
  * `llvm.fmuladd`: a ∀-spec over its results (`fmuladdRes`, fused then unfused), at any oracle
    counters (`Spec.fmuladdVal_of`).
* **Without flags, on integer operands** (the `_none` specs, priority 5000, between the two): a
  `match` on definedness, then on defined operands the value layer's candidates (`pick` over
  `FP.Res.cands`, whose spec `Spec.pick_cands` has no poison case), or the value. This is the case
  of a value loaded from memory, whose definedness the memory laws give in the VC.
* **On defined operands without flags** (the `_val` specs, `high` priority; for `fcmp`, `nsz`
  allowed, as it has no effect there, `LangRef c46feed:13971-13974`): the value layer's result
  directly. A math operation's candidates are `FP.Res.cands` of `FBinOp.bits`, `FP.fpcast` or
  `FP.fma`: the exact bits alone when the result is not a NaN (`.bits r`), LangRef's NaNs when it
  is one (`LangRef c46feed:4373-4388`, `.nan d rest`); `fneg` is `FP.fneg`, `fcmp` is
  `FCmpPred.bits`, the conversions from integers `FP.itofp`, all without a choice; `llvm.fmuladd`
  is every fused candidate and every sum of a candidate of the product with the addend.
* **Oracle counters.** `pick` advances the internal counter when it reads (`pickTicks`: always
  under `FpReads.always`, on two candidates or more under `FpReads.several`); a single candidate
  under `several` reads nothing. `llvm.fmuladd`'s specs leave the counters unspecified.
* **Not covered.** `x86_fp80` has no arithmetic (`unsupported`), so no spec but `fneg`'s without
  flags (`Spec.fnegVal_x86_fp80_val`); `nofpclass` on a boundary value makes its attributes not
  `plain`, so `vcgen` stops at `checkAttrsFull` there.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {w : Who}

/-- **A load of a format with the address capture `bar` forbids is the integer load of its width**
(`Mem.loadU_fp`): a floating-point leaf reads the address bits of the pointer fragments it holds as
an integer leaf does (`Fixed.leafAddrBarred`), so a format's load spec is the integer one
(`Spec.loadIntM`, with its `IntReadOK` obligation). -/
theorem Mem.loadUB_fp (m : Mem) (bar : List (Nat × Nat)) (f : FTy) (q : PPtr) (a : Nat) :
    m.loadUB bar (.fp f) q a = m.loadUB bar (.int f.width) q a := by
  simp only [Mem.loadUB, Fixed.loadRefusal_fp]
  cases f <;> rfl

/-- A format's leaf reads address bits (`Ty.readsAddrBits`): its load runs `Mem.loadUB`. -/
@[simp] theorem Ty.readsAddrBits_fp (f : FTy) : (Ty.fp f).readsAddrBits = true := by
  cases f <;> rfl

open Lean in
/-- `fp_specs F W` states the specs of the steps at format `FTy.F`, whose values are `W`-bit
integers: on integer operands, and (`_val`, `high`) on defined operands without flags. -/
local macro "fp_specs " f:ident w:num : command => do
  let s := f.getId.toString
  let n (b : String) (sfx : String := "") : Ident := mkIdent (.str `Spec s!"{b}_{s}{sfx}")
  let F : TSyntax `term := ⟨(mkIdent (.str `FTy s)).raw⟩
  `(
  section
  variable (fp : FpCfg) (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)

  /-- `load` of the format (not volatile): the integer load of its width (`Mem.loadU_fp`), then
  the value metadata, so that the loaded bits reach the next instruction as `.int W x`. -/
  @[spec high] theorem $(n "exec_load") {tgt : Target} (ρ : Env) (p : Opd) (al : Nat) (md : ValMd) :
      Triple (Inst.exec ρ (.load (.fp $F) p al false md) [] fp (tgt := tgt))
        (wp (do
          let r ← (← (← p.eval ρ).asPtr).resolveR (Ty.fp $F).storeSize (alignOr (.fp $F) al)
          let v ← loadInt $w r.1 r.2
          md.apply v) Q E) Q E :=
    triple_of_eq (by simp [Inst.exec, loadInt, Mem.loadUB_fp, FTy.width]) Q E

  /-- `fadd` … `frem`: `pick` over the candidates, none on a poison operand. -/
  @[spec] theorem $(n "fbinVal") (op : FBinOp) (fl : FFlags) (x y : PVal $w) :
      Triple (fbinVal fp op fl $F (.int $w x) (.int $w y))
        (wp (match x, y with
          | .val x, .val y => do return Val.int $w (← pick fp (fbinCands fp.nan op fl $F x y))
          | _, _ => do return Val.int $w (← pick fp ([] : List (BitVec $w))) : M Val) Q E) Q E :=
    triple_of_eq ((fbinVal_eq fp (f := $F) rfl op fl x y).trans
      (by cases x <;> cases y <;> rfl)) Q E

  /-- `fadd` … `frem` without flags: on defined operands `pick` over `FBinOp.bits`'s candidates
  (`Spec.pick_cands`), poison otherwise. -/
  @[spec 5000] theorem $(n "fbinVal" "_none") (op : FBinOp) (x y : PVal $w) :
      Triple (fbinVal fp op FFlags.none $F (.int $w x) (.int $w y))
        (wp (match x, y with
          | .val x, .val y => do return Val.int $w (← pick fp (op.bits fp.nan $F x y).cands)
          | _, _ => do return Val.int $w (← pick fp ([] : List (BitVec $w))) : M Val) Q E) Q E :=
    triple_of_eq ((fbinVal_none_eq fp (f := $F) rfl op x y).trans
      (by cases x <;> cases y <;> rfl)) Q E

  /-- `fadd` … `frem` without flags on defined operands: every candidate of `FBinOp.bits`. -/
  @[spec high] theorem $(n "fbinVal" "_val") (op : FBinOp) (x y : BitVec $w) :
      Triple (fbinVal fp op FFlags.none $F (.int $w (.val x)) (.int $w (.val y)))
        (fun o s h => ∀ c : BitVec $w, c ∈ (op.bits fp.nan $F x y).cands → Q (.int $w (.val c)) o
          (s.setTicks (pickTicks fp (op.bits fp.nan $F x y).cands.length s.ticks)) h) Q E :=
    Spec.fbinVal_val_of fp Q E (f := $F) rfl op x y

  /-- `fneg`: `pick` over its candidates (under `nsz`, both signs of a zero). -/
  @[spec] theorem $(n "fnegVal") (fl : FFlags) (x : PVal $w) :
      Triple (fnegVal fp fl $F (.int $w x))
        (wp (match x with
          | .val x => do return Val.int $w (← pick fp (fnegCands fl $F x))
          | .poison => do return Val.int $w (← pick fp ([] : List (BitVec $w))) : M Val) Q E)
        Q E :=
    triple_of_eq ((fnegVal_eq fp (f := $F) rfl fl x).trans (by cases x <;> rfl)) Q E

  /-- `fneg` without flags: on a defined operand the sign flipped, poison otherwise. -/
  @[spec 5000] theorem $(n "fnegVal" "_none") (x : PVal $w) :
      Triple (fnegVal fp FFlags.none $F (.int $w x))
        (wp (match x with
          | .val x => do return Val.int $w (← pick fp [FP.fneg x])
          | .poison => do return Val.int $w (← pick fp ([] : List (BitVec $w))) : M Val) Q E) Q E :=
    triple_of_eq ((fnegVal_eq fp (f := $F) rfl _ x).trans (by cases x <;> rfl)) Q E

  /-- `fneg` without flags on a defined operand: the sign flipped. -/
  @[spec high] theorem $(n "fnegVal" "_val") (x : BitVec $w) :
      Triple (fnegVal fp FFlags.none $F (.int $w (.val x)))
        (fun o s h => Q (.int $w (.val (FP.fneg x))) o (s.setTicks (pickTicks fp 1 s.ticks)) h)
        Q E :=
    Spec.fnegVal_val_of fp Q E $F x

  /-- `fcmp`: the predicate's value, poison under `nnan`/`ninf` on a NaN/infinite operand. -/
  @[spec] theorem $(n "fcmpVal") (p : FCmpPred) (fl : FFlags) (x y : PVal $w) :
      Triple (fcmpVal p fl $F (.int $w x) (.int $w y))
        (wp (match x, y with
          | .val x, .val y => pure (Val.int 1 (PVal.poisonIf
              (fl.nnan && (FP.isNaN $F x || FP.isNaN $F y) ||
                fl.ninf && (FP.isInf $F x || FP.isInf $F y)) (BitVec.ofBool (p.bits $F x y))))
          | _, _ => pure (Val.int 1 .poison) : M Val) Q E) Q E :=
    triple_of_eq ((fcmpVal_eq (f := $F) rfl p fl x y).trans
      (by cases x <;> cases y <;> rfl)) Q E

  /-- `fcmp` without `nnan`/`ninf`: on defined operands the predicate's value, poison
  otherwise. -/
  @[spec 5000] theorem $(n "fcmpVal" "_none") (p : FCmpPred) (nsz : Bool) (x y : PVal $w) :
      Triple (fcmpVal p ⟨false, false, nsz⟩ $F (.int $w x) (.int $w y))
        (wp (match x, y with
          | .val x, .val y => pure (Val.int 1 (.val (BitVec.ofBool (p.bits $F x y))))
          | _, _ => pure (Val.int 1 .poison) : M Val) Q E) Q E :=
    triple_of_eq ((fcmpVal_eq (f := $F) rfl p _ x y).trans
      (by cases x <;> cases y <;> rfl)) Q E

  /-- `fcmp` without `nnan`/`ninf` on defined operands: the predicate's value. -/
  @[spec high] theorem $(n "fcmpVal" "_val") (p : FCmpPred) (nsz : Bool) (x y : BitVec $w) :
      Triple (fcmpVal p ⟨false, false, nsz⟩ $F (.int $w (.val x)) (.int $w (.val y)))
        (Q (.int 1 (.val (BitVec.ofBool (p.bits $F x y))))) Q E :=
    Spec.fcmpVal_val_of Q E (f := $F) rfl p nsz x y

  /-- `fptoui`: the operand truncated toward zero, poison where `FP.fptoi` is `none`. -/
  @[spec] theorem $(n "fptoui") (fl : FFlags) (nn : Bool) (w : Nat) (x : PVal $w) :
      Triple (fcastVal fp .fptoui fl nn (.fp $F) (.int w) (.int $w x))
        (wp (match x with
          | .val x => match FP.fptoi false w $F x with
            | some r => pure (Val.int w (.val r))
            | none => pure (Val.int w .poison)
          | .poison => pure (Val.int w .poison) : M Val) Q E) Q E :=
    triple_of_eq ((fptoiVal_eq fp (s := $F) rfl (Or.inl rfl) fl nn w x).trans
      (by cases x <;> rfl)) Q E

  /-- `fptosi`: the operand truncated toward zero, poison where `FP.fptoi` is `none`. -/
  @[spec] theorem $(n "fptosi") (fl : FFlags) (nn : Bool) (w : Nat) (x : PVal $w) :
      Triple (fcastVal fp .fptosi fl nn (.fp $F) (.int w) (.int $w x))
        (wp (match x with
          | .val x => match FP.fptoi true w $F x with
            | some r => pure (Val.int w (.val r))
            | none => pure (Val.int w .poison)
          | .poison => pure (Val.int w .poison) : M Val) Q E) Q E :=
    triple_of_eq ((fptoiVal_eq fp (s := $F) rfl (Or.inr rfl) fl nn w x).trans
      (by cases x <;> rfl)) Q E

  /-- `uitofp` without `nsz`: the value rounded, poison under `nneg` on a negative operand or
  `ninf` on an infinite result. -/
  @[spec] theorem $(n "uitofp") (nnan ninf nn : Bool) (w : Nat) (x : PVal w) :
      Triple (fcastVal fp .uitofp ⟨nnan, ninf, false⟩ nn (.int w) (.fp $F) (.int w x))
        (wp (match x with
          | .val x => pure (Val.int $w (PVal.poisonIf
              (nn && x.msb || ninf && FP.isInf $F (FP.itofp false $F x)) (FP.itofp false $F x)))
          | .poison => pure (Val.int $w .poison) : M Val) Q E) Q E :=
    triple_of_eq ((uitofpVal_eq fp (d := $F) rfl nnan ninf nn w x).trans (by cases x <;> rfl)) Q E

  /-- `uitofp` without flags on a defined operand: the value rounded (`FP.itofp`). -/
  @[spec high] theorem $(n "uitofp" "_val") (w : Nat) (x : BitVec w) :
      Triple (fcastVal fp .uitofp FFlags.none false (.int w) (.fp $F) (.int w (.val x)))
        (Q (.int $w (.val (FP.itofp false $F x)))) Q E :=
    Spec.uitofpVal_val_of fp Q E (d := $F) rfl w x

  /-- `sitofp` without `nsz`: the value rounded, poison under `ninf` on an infinite result. -/
  @[spec] theorem $(n "sitofp") (nnan ninf nn : Bool) (w : Nat) (x : PVal w) :
      Triple (fcastVal fp .sitofp ⟨nnan, ninf, false⟩ nn (.int w) (.fp $F) (.int w x))
        (wp (match x with
          | .val x => pure (Val.int $w (PVal.poisonIf (ninf && FP.isInf $F (FP.itofp true $F x))
              (FP.itofp true $F x)))
          | .poison => pure (Val.int $w .poison) : M Val) Q E) Q E :=
    triple_of_eq ((sitofpVal_eq fp (d := $F) rfl nnan ninf nn w x).trans (by cases x <;> rfl)) Q E

  /-- `sitofp` without flags on a defined operand: the value rounded (`FP.itofp`). -/
  @[spec high] theorem $(n "sitofp" "_val") (nn : Bool) (w : Nat) (x : BitVec w) :
      Triple (fcastVal fp .sitofp FFlags.none nn (.int w) (.fp $F) (.int w (.val x)))
        (Q (.int $w (.val (FP.itofp true $F x)))) Q E :=
    Spec.sitofpVal_val_of fp Q E (d := $F) rfl nn w x

  /-- `llvm.fma`: `pick` over the candidates, none on a poison operand. -/
  @[spec] theorem $(n "exec_fma") (ps : List Ty) (va : Bool) (cfg : SemCfg)
      (x y z : PVal $w) :
      Triple (Intrinsic.exec .fma [.int $w x, .int $w y, .int $w z] ⟨ps, .fp $F, va⟩ cfg)
        (wp (match x, y, z with
          | .val x, .val y, .val z =>
            do return Val.int $w (← pick cfg.fp (fmaCands cfg.fp.nan $F x y z))
          | _, _, _ => do return Val.int $w (← pick cfg.fp ([] : List (BitVec $w))) : M Val) Q E)
        Q E :=
    triple_of_eq ((Intrinsic.exec_fma_mk _ _ _ ps _ va cfg).trans
      ((fmaVal_eq cfg.fp (f := $F) rfl x y z).trans
        (by cases x <;> cases y <;> cases z <;> rfl))) Q E

  /-- `llvm.fma`: on defined operands `pick` over `FP.fma`'s candidates (`Spec.pick_cands`),
  poison otherwise. -/
  @[spec 5000] theorem $(n "exec_fma" "_none") (ps : List Ty) (va : Bool) (cfg : SemCfg)
      (x y z : PVal $w) :
      Triple (Intrinsic.exec .fma [.int $w x, .int $w y, .int $w z] ⟨ps, .fp $F, va⟩ cfg)
        (wp (match x, y, z with
          | .val x, .val y, .val z =>
            do return Val.int $w (← pick cfg.fp (FP.fma cfg.fp.nan $F x y z).cands)
          | _, _, _ => do return Val.int $w (← pick cfg.fp ([] : List (BitVec $w))) : M Val) Q E)
        Q E :=
    triple_of_eq ((Intrinsic.exec_fma_mk _ _ _ ps _ va cfg).trans
      ((fmaVal_eq cfg.fp (f := $F) rfl x y z).trans
        (by cases x <;> cases y <;> cases z <;> rfl))) Q E

  /-- `llvm.fma` on defined operands: every candidate of `FP.fma`. -/
  @[spec high] theorem $(n "exec_fma" "_val") (ps : List Ty) (va : Bool) (cfg : SemCfg)
      (x y z : BitVec $w) :
      Triple (Intrinsic.exec .fma [.int $w (.val x), .int $w (.val y), .int $w (.val z)]
          ⟨ps, .fp $F, va⟩ cfg)
        (fun o s h => ∀ c : BitVec $w, c ∈ (FP.fma cfg.fp.nan $F x y z).cands →
          Q (.int $w (.val c)) o
            (s.setTicks (pickTicks cfg.fp (FP.fma cfg.fp.nan $F x y z).cands.length s.ticks))
            h) Q E := by
    rw [Intrinsic.exec_fma_mk]; exact Spec.fmaVal_val_of cfg.fp Q E (f := $F) rfl x y z

  /-- `llvm.fmuladd`: every result (`fmuladdRes`), at any oracle counters. -/
  @[spec] theorem $(n "exec_fmuladd") (ps : List Ty) (va : Bool) (cfg : SemCfg)
      (x y z : PVal $w) :
      Triple (Intrinsic.exec .fmuladd [.int $w x, .int $w y, .int $w z] ⟨ps, .fp $F, va⟩ cfg)
        (fun o s h => ∀ r ∈ fmuladdRes cfg.fp.nan $F x y z, ∀ t,
          Q (.int $w r) o (s.setTicks t) h)
        Q E := by
    rw [Intrinsic.exec_fmuladd_mk]; exact Spec.fmuladdVal_of cfg.fp Q E (f := $F) rfl x y z

  /-- `llvm.fmuladd` on defined operands: every fused candidate, and every sum of a candidate of
  the product with the addend, at any oracle counters. -/
  @[spec high] theorem $(n "exec_fmuladd" "_val") (ps : List Ty) (va : Bool) (cfg : SemCfg)
      (x y z : BitVec $w) :
      Triple (Intrinsic.exec .fmuladd [.int $w (.val x), .int $w (.val y), .int $w (.val z)]
          ⟨ps, .fp $F, va⟩ cfg)
        ((fun o s h => ∀ c : BitVec $w, c ∈ (FP.fma cfg.fp.nan $F x y z).cands → ∀ t,
            Q (.int $w (.val c)) o (s.setTicks t) h) ⊓
          (fun o s h => ∀ p : BitVec $w, p ∈ (FBinOp.fmul.bits cfg.fp.nan $F x y).cands →
            ∀ c : BitVec $w, c ∈ (FBinOp.fadd.bits cfg.fp.nan $F p z).cands → ∀ t,
              Q (.int $w (.val c)) o (s.setTicks t) h)) Q E := by
    rw [Intrinsic.exec_fmuladd_mk]; exact Spec.fmuladdVal_val_of cfg.fp Q E (f := $F) rfl x y z

  end)

fp_specs half 16
fp_specs bfloat 16
fp_specs float 32
fp_specs double 64
fp_specs fp128 128

/-- `fneg` without flags on a defined `x86_fp80`: the sign flipped, a bit operation
(`LangRef c46feed:4367-4370`). -/
@[spec high] theorem Spec.fnegVal_x86_fp80_val (fp : FpCfg) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) (x : BitVec 80) :
    Triple (fnegVal fp FFlags.none .x86_fp80 (.int 80 (.val x)))
      (fun o s h => Q (.int 80 (.val (FP.fneg x))) o (s.setTicks (pickTicks fp 1 s.ticks)) h) Q E :=
  Spec.fnegVal_val_of fp Q E .x86_fp80 x

open Lean in
/-- `fp_conv_specs op S WS D WD` states the specs of `op` (`fptrunc` or `fpext`) from `FTy.S` to
`FTy.D`: on an integer operand, and (`_val`, `high`) on a defined one without flags. -/
local macro "fp_conv_specs " op:ident s:ident ws:num d:ident wd:num : command => do
  let o := op.getId.toString
  let nm : Ident := mkIdent (.str `Spec s!"{o}_{s.getId}_{d.getId}")
  let nmv : Ident := mkIdent (.str `Spec s!"{o}_{s.getId}_{d.getId}_val")
  let nmn : Ident := mkIdent (.str `Spec s!"{o}_{s.getId}_{d.getId}_none")
  let S : TSyntax `term := ⟨(mkIdent (.str `FTy s.getId.toString)).raw⟩
  let D : TSyntax `term := ⟨(mkIdent (.str `FTy d.getId.toString)).raw⟩
  let O : TSyntax `term := ⟨(mkIdent (.str `FCastOp o)).raw⟩
  let hop : TSyntax `term ← if o == "fptrunc" then `(Or.inl rfl) else `(Or.inr rfl)
  `(
  /-- The conversion: `pick` over the candidates, none on a poison operand. -/
  @[spec] theorem $nm (fp : FpCfg) (Q : Val → SemM.Assn St Event)
      (E : SemM.EPost Outcome St Event) (fl : FFlags) (nn : Bool) (x : PVal $ws) :
      Triple (fcastVal fp $O fl nn (.fp $S) (.fp $D) (.int $ws x))
        (wp (match x with
          | .val x => do return Val.int $wd (← pick fp (fpcastCands fp.nan fl $S $D x))
          | .poison => do return Val.int $wd (← pick fp ([] : List (BitVec $wd))) : M Val) Q E)
        Q E :=
    triple_of_eq ((fpcastVal_eq fp (s := $S) (d := $D) rfl rfl $hop fl nn x).trans
      (by cases x <;> rfl)) Q E

  /-- The conversion without flags: on a defined operand `pick` over `FP.fpcast`'s candidates
  (`Spec.pick_cands`), poison otherwise. -/
  @[spec 5000] theorem $nmn (fp : FpCfg) (Q : Val → SemM.Assn St Event)
      (E : SemM.EPost Outcome St Event) (nn : Bool) (x : PVal $ws) :
      Triple (fcastVal fp $O FFlags.none nn (.fp $S) (.fp $D) (.int $ws x))
        (wp (match x with
          | .val x => do return Val.int $wd (← pick fp (FP.fpcast fp.nan $S $D x).cands)
          | .poison => do return Val.int $wd (← pick fp ([] : List (BitVec $wd))) : M Val) Q E)
        Q E :=
    triple_of_eq ((fpcastVal_none_eq fp (s := $S) (d := $D) rfl rfl $hop nn x).trans
      (by cases x <;> rfl)) Q E

  /-- The conversion without flags on a defined operand: every candidate of `FP.fpcast`. -/
  @[spec high] theorem $nmv (fp : FpCfg) (Q : Val → SemM.Assn St Event)
      (E : SemM.EPost Outcome St Event) (nn : Bool) (x : BitVec $ws) :
      Triple (fcastVal fp $O FFlags.none nn (.fp $S) (.fp $D) (.int $ws (.val x)))
        (fun o s h => ∀ c : BitVec $wd, c ∈ (FP.fpcast fp.nan $S $D x).cands →
          Q (.int $wd (.val c)) o
          (s.setTicks (pickTicks fp (FP.fpcast fp.nan $S $D x).cands.length s.ticks)) h) Q E :=
    Spec.fpcastVal_val_of fp Q E (s := $S) (d := $D) rfl rfl $hop nn x)

fp_conv_specs fpext half 16 float 32
fp_conv_specs fpext half 16 double 64
fp_conv_specs fpext half 16 fp128 128
fp_conv_specs fpext bfloat 16 float 32
fp_conv_specs fpext bfloat 16 double 64
fp_conv_specs fpext bfloat 16 fp128 128
fp_conv_specs fpext float 32 double 64
fp_conv_specs fpext float 32 fp128 128
fp_conv_specs fpext double 64 fp128 128
fp_conv_specs fptrunc float 32 half 16
fp_conv_specs fptrunc float 32 bfloat 16
fp_conv_specs fptrunc double 64 half 16
fp_conv_specs fptrunc double 64 bfloat 16
fp_conv_specs fptrunc double 64 float 32
fp_conv_specs fptrunc fp128 128 half 16
fp_conv_specs fptrunc fp128 128 bfloat 16
fp_conv_specs fptrunc fp128 128 float 32
fp_conv_specs fptrunc fp128 128 double 64

end LLVM2Lean.IR
