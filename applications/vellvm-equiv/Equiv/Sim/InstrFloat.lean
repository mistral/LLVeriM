import Equiv.Sim.Instr
import Equiv.Sim.VInstrFloat
import Equiv.Ops.Float
import Equiv.Ops.FloatConv
import Equiv.Ops.FloatCast

/-!
# Floating-point instructions across the correspondence

**Proved** (standard axioms). The counterpart of `instr_sim`
(`Equiv/Sim/Instr.lean`): a floating-point operation whose operands are atoms, and its
LLVM2Lean instruction, have related results. Vellvm's side is `opValF` (`Equiv/Sim/VInstrFloat.lean`),
LLVM2Lean's is `Inst.exec` (`LLVM2Lean/IR/Sem/Inst.lean:472`) run at an oracle (`runMG`), and the
values come from the lemmas `Equiv/Ops/Float.lean` (`fbin_*`, `fneg_*`, `fcmp_agree*`),
`Equiv/Ops/FloatConv.lean` (`fpext_*`, `fptrunc_*`, `fptoi_agree`, `itofp_*`) and
`Equiv/Ops/FloatCast.lean` (`bitcast_*`, `convert_bitcast`, `provRes_int`).

## `FExpInstRel`: provisional

`Corr`'s `ExpInstRel` (`Equiv/Corr/Defs.lean`) has no floating-point constructor yet. `FExpInstRel`
is a **local and provisional** relation for this file, to be replaced by (or derived from) `Corr`'s
floating-point constructors; a lemma `ExpInstRel → FExpInstRel` then
connects the two. It follows LLVM2Lean's front end (`Frontend/Elab/Func.lean`) field by field:

* fast-math flags (`fmfTr`): Vellvm's `Nnan`/`Ninf`/`Nsz` are LLVM2Lean's `nnan`/`ninf`/`nsz`
  (`elabFmf`, `:782`); `fast`, `reassoc`, `arcp` and `afn` are rejected by LLVM2Lean (`FmfOk`), so
  no related pair has them. `contract` is not a flag of `FFlags`: on `fadd`/`fsub`/`fmul` it makes the
  front end compute the contraction list `cs` (`:1322`), which is otherwise `[]`; on `fptrunc` it is
  rejected (`:833`), on `fpext` ignored.
* `fcmp` keeps `nnan`/`ninf` only (`elabFcmpFmf`, `:792`; `fast`/`reassoc` rejected) (`fcmpTr`).
* `fptoui`/`fptosi` take no flags (`{}`); `nneg` only on `uitofp` (`elabFCast`, `:836`).
* `bitcast` between `i32`/`float` and `i64`/`double` is LLVM2Lean's `cast .bitcast {}` (`BcPair`).
* `frem` has no constructor: Vellvm raises an error on it (`frem_noclaim64/32`).
* Operands are related by `Corr`'s `OpdRel`, at Vellvm's `float`/`double`/`iN`. Floating-point
  literals come in through `OpdRel.const` and `ConstRel.fp` (`Corr/Defs.lean`): Vellvm's bits
  (`fpLit?`) equal the `k` of LLVM2Lean's elaborated `.cast .bitcast … (.int w k)`, so a literal
  that the two front ends read differently is never related.

Vellvm ignores every fast-math flag (`Denotation.lean:311-325`).

## The statement

`instrF_sim`: for a related pair, well formed in `Γ` (`Inst.wf`, from LLVM2Lean's module check),
with atom operands (`atomsF`), in agreeing environments (`EnvRel`), Vellvm's `opValF` is some `r`,
the result type is related (`TyRel dt i.resultTy`), and

* **E1** (`∀ o s`) when `E1Ok` holds: every oracle gives a result strictly related to `r`;
* **E3** (`∀ s, ∃ o`) when `E3Ok` holds: some oracle does.

The exclusions, each a hypothesis citing its difference entry:

| operation | E1 needs (`E1Ok`) | E3 needs (`E3Ok`) |
|---|---|---|
| `fadd`…`fdiv` | flags `{}`, no contraction, Vellvm's result not a NaN (D-0011) | `nnan`/`ninf` off (D-0034); no contraction (D-0040) or an oracle-free one (`OracleFree`) |
| `fneg` | flags `{}` | `nnan`/`ninf` off (D-0034) |
| `fcmp` | `nnan`/`ninf` off (D-0034) | the same |
| `fpext`/`fptrunc` | `nsz`/`ninf` off, operand not a NaN (D-0011) | `nnan`/`ninf` off (D-0034) |
| `uitofp`/`sitofp` | `nsz` off, operand in Vellvm's range (D-0033) | operand in range (D-0033) |
| `fptoui`/`fptosi`, `bitcast` | none | none |

A NaN result of an arithmetic operation, or a NaN through `fpext`/`fptrunc`, is E3 only: LLVM2Lean
may choose another NaN than Vellvm's (D-0011). `fbin` with a contraction is E3 only: the fused
result is LLVM2Lean's extra behaviour (D-0040). `nsz` on arithmetic and `fneg` is E3 only (both
zeros are allowed).

The LLVM2Lean statements are for every heap `H`, `[Who]`, `FpCfg` and `I2PSlice`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr (atomVal)
open Equiv.Sim.VInstrFloat (opValF)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Ops (ResultRel runMG fbinCandsP)
open Equiv.Ops.FOps (dtD dtF cmpPred OracleFree)
open Equiv.Ops.FloatRound (AOp)
open Equiv.Ops.FConv (dtI dtFP fty vItofp vFptoi lItofp lFptoi intOf)
open Equiv.Corr (OpdRel atomD)
open LLVM2Lean.IR (Env Ctx Val PVal Inst Module MG LHeap Who FFlags FTy FpCfg I2PSlice CastFlags)

set_option autoImplicit false

namespace Equiv.Sim.InstrFloat

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Flags -/

/-- Vellvm's fast-math flags as LLVM2Lean's (`elabFmf`): `nnan`, `ninf`, `nsz`. -/
def fmfTr (fm : List fast_math) : FFlags :=
  { nnan := fm.contains .Nnan, ninf := fm.contains .Ninf, nsz := fm.contains .Nsz }

/-- `fcmp`'s flags (`elabFcmpFmf`): `nnan` and `ninf` only. -/
def fcmpTr (fm : List fast_math) : FFlags :=
  { nnan := fm.contains .Nnan, ninf := fm.contains .Ninf }

/-- The flags LLVM2Lean accepts on arithmetic, `fneg` and FP casts: no `fast`, `reassoc`, `arcp`,
`afn` (`elabFmf` rejects them). -/
def FmfOk (fm : List fast_math) : Prop :=
  Fast ∉ fm ∧ Reassoc ∉ fm ∧ Arcp ∉ fm ∧ Afn ∉ fm

/-- The flags LLVM2Lean accepts on `fcmp`: no `fast`, `reassoc` (`elabFcmpFmf`). -/
def FcmpOk (fm : List fast_math) : Prop :=
  Fast ∉ fm ∧ Reassoc ∉ fm

/-! ## `bitcast` pairs -/

/-- The four same-width `bitcast`s between an integer and a floating-point type. -/
inductive BcPair where
  | i2f32 | f2i32 | i2f64 | f2i64
  deriving DecidableEq, Repr

namespace BcPair
/-- Vellvm's source type. -/
def dfrom : BcPair → dtyp
  | .i2f32 => dtI 32 | .f2i32 => dtF | .i2f64 => dtI 64 | .f2i64 => dtD
/-- Vellvm's target type. -/
def dto : BcPair → dtyp
  | .i2f32 => dtF | .f2i32 => dtI 32 | .i2f64 => dtD | .f2i64 => dtI 64
/-- LLVM2Lean's source type. -/
def lfrom : BcPair → LLVM2Lean.IR.Ty
  | .i2f32 => .int 32 | .f2i32 => .fp .float | .i2f64 => .int 64 | .f2i64 => .fp .double
/-- LLVM2Lean's target type. -/
def lto : BcPair → LLVM2Lean.IR.Ty
  | .i2f32 => .fp .float | .f2i32 => .int 32 | .i2f64 => .fp .double | .f2i64 => .int 64
end BcPair

/-! ## The provisional relation -/

/-- **Floating-point operations and their instructions** (provisional; see the module docstring).
`dbl` selects `double` (`true`) or `float`. -/
inductive FExpInstRel (m : Module) (sc : Equiv.Corr.Scope) : exp dtyp → Inst → Prop where
  /-- `fadd`/`fsub`/`fmul`/`fdiv`; the contraction list is empty without `contract`. -/
  | fbin {op : AOp} {fm : List fast_math} {dbl : Bool} {e1 e2 : exp dtyp} {a b : LLVM2Lean.IR.Opd}
      {cs : List LLVM2Lean.IR.Contraction} :
      FmfOk fm → (Contract ∉ fm → cs = []) →
      OpdRel m sc (dtFP dbl) e1 a → OpdRel m sc (dtFP dbl) e2 b →
      FExpInstRel m sc (.OP_FBinop op.v fm (dtFP dbl) e1 e2) (.fbin op.l (fmfTr fm) (fty dbl) a b cs)
  | fneg {fm : List fast_math} {dbl : Bool} {e : exp dtyp} {a : LLVM2Lean.IR.Opd} :
      FmfOk fm → OpdRel m sc (dtFP dbl) e a →
      FExpInstRel m sc (.OP_Fneg fm (dtFP dbl, e)) (.fneg (fmfTr fm) (fty dbl) a)
  | fcmp {c : Vellvm.Syntax.LLVMAst.fcmp} {fm : List fast_math} {dbl : Bool} {e1 e2 : exp dtyp}
      {a b : LLVM2Lean.IR.Opd} :
      FcmpOk fm → OpdRel m sc (dtFP dbl) e1 a → OpdRel m sc (dtFP dbl) e2 b →
      FExpInstRel m sc (.OP_FCmp c fm (dtFP dbl) e1 e2) (.fcmp (cmpPred c) (fcmpTr fm) (fty dbl) a b)
  | fpext {fs : List fast_math} {e : exp dtyp} {a : LLVM2Lean.IR.Opd} :
      FmfOk fs → OpdRel m sc dtF e a →
      FExpInstRel m sc (.OP_Conversion (.CONV_Pure (.Fpext fs)) dtF e dtD)
        (.fcast .fpext (fmfTr fs) false (.fp .float) (.fp .double) a)
  | fptrunc {fs : List fast_math} {e : exp dtyp} {a : LLVM2Lean.IR.Opd} :
      FmfOk fs → Contract ∉ fs → OpdRel m sc dtD e a →
      FExpInstRel m sc (.OP_Conversion (.CONV_Pure (.Fptrunc fs)) dtD e dtF)
        (.fcast .fptrunc (fmfTr fs) false (.fp .double) (.fp .float) a)
  /-- `fptoui`/`fptosi` to any `iN`, without flags. -/
  | fptoi {signed dbl : Bool} {sz : positive} {e : exp dtyp} {a : LLVM2Lean.IR.Opd} :
      OpdRel m sc (dtFP dbl) e a →
      FExpInstRel m sc (.OP_Conversion (.CONV_Pure (vFptoi signed)) (dtFP dbl) e (dtI sz))
        (.fcast (lFptoi signed) {} false (.fp (fty dbl)) (.int sz.toNat) a)
  /-- `uitofp [nneg]`/`sitofp` from any `iN`, without fast-math flags (`{}`): Vellvm's parser
  accepts none on these conversions (`llvm_parser.mly:1484-1485`), so every pair read from one
  text has `fl = {}`, as `Corr`'s `itofp` requires. `E1Ok`'s `nsz = false`
  conjunct is then always met for related pairs. -/
  | itofp {signed nneg dbl : Bool} {sz : positive} {e : exp dtyp} {a : LLVM2Lean.IR.Opd} :
      (signed = true → nneg = false) → OpdRel m sc (dtI sz) e a →
      FExpInstRel m sc (.OP_Conversion (.CONV_Pure (vItofp signed nneg)) (dtI sz) e (dtFP dbl))
        (.fcast (lItofp signed) {} nneg (.int sz.toNat) (.fp (fty dbl)) a)
  | bitcast {p : BcPair} {e : exp dtyp} {a : LLVM2Lean.IR.Opd} :
      OpdRel m sc p.dfrom e a →
      FExpInstRel m sc (.OP_Conversion .CONV_Bitcast p.dfrom e p.dto) (.cast .bitcast {} p.lfrom p.lto a)

/-- The operands are atoms (`atomD`), as `opValF` requires. -/
def atomsF : exp dtyp → Bool
  | .OP_FBinop _ _ _ a b => atomD a && atomD b
  | .OP_Fneg _ (_, a) => atomD a
  | .OP_FCmp _ _ _ a b => atomD a && atomD b
  | .OP_Conversion _ _ a _ => atomD a
  | _ => false

/-! ## Exclusions -/

/-- A Vellvm `float`/`double` value is a NaN. -/
def nanV : dvalue → Bool
  | .DVALUE_Base (.DVALUE_Double f) => Binary.is_nan 53 1024 f
  | .DVALUE_Base (.DVALUE_Float f) => Binary.is_nan 24 128 f
  | _ => false

/-- Vellvm's result is not a NaN value. -/
def NoNaNRes (r : EOU dvalue) : Prop := ∀ x, r = .raise_ret x → nanV x = false

/-- `double` as the target of a conversion. -/
def dblOf : dtyp → Bool
  | .DTYPE_Base (.DTYPE_FP .FP_double) => true
  | _ => false

/-- **D-0033**: the integer operand of `uitofp`/`sitofp` is in the range Vellvm converts (or the
result is poison by `nneg`); poison operands are in range. As in `itofp_agree_iff`. -/
def ItofpFits (signed nneg dbl : Bool) : dvalue → Prop
  | .DVALUE_Base (.DVALUE_I sz i) =>
      (!signed && nneg && (Equiv.Bridge.Int.toBV sz i).msb) = true ∨
        Equiv.Differences.D0033.disagrees signed dbl (intOf signed sz i) = false
  | _ => True

/-- **The E1 exclusions** (see the table in the module docstring). -/
def E1Ok (l : Vellvm.Semantics.Handlers.Local.local_env) : exp dtyp → Inst → Prop
  | .OP_FBinop fop _ dt e1 e2, .fbin _ fl _ _ _ cs =>
      fl = {} ∧ cs = [] ∧ ∀ v₁ v₂, atomVal l (some dt) e1 = some v₁ →
        atomVal l (some dt) e2 = some v₂ → NoNaNRes (eval_fop fop dt v₁ v₂)
  | .OP_Fneg _ _, .fneg fl _ _ => fl = {}
  | .OP_FCmp .., .fcmp _ fl _ _ _ => fl.nnan = false ∧ fl.ninf = false
  | .OP_Conversion (.CONV_Pure (.Fpext _)) dt e _, .fcast _ fl _ _ _ _ =>
      fl.nsz = false ∧ fl.ninf = false ∧ ∀ v, atomVal l (some dt) e = some v → nanV v = false
  | .OP_Conversion (.CONV_Pure (.Fptrunc _)) dt e _, .fcast _ fl _ _ _ _ =>
      fl.nsz = false ∧ fl.ninf = false ∧ ∀ v, atomVal l (some dt) e = some v → nanV v = false
  | .OP_Conversion (.CONV_Pure (.Uitofp nneg)) dt e dt', .fcast _ fl _ _ _ _ =>
      fl.nsz = false ∧ ∀ v, atomVal l (some dt) e = some v → ItofpFits false nneg (dblOf dt') v
  | .OP_Conversion (.CONV_Pure .Sitofp) dt e dt', .fcast _ fl _ _ _ _ =>
      fl.nsz = false ∧ ∀ v, atomVal l (some dt) e = some v → ItofpFits true false (dblOf dt') v
  | .OP_Conversion (.CONV_Pure .Fptoui) .., _ => True
  | .OP_Conversion (.CONV_Pure .Fptosi) .., _ => True
  | .OP_Conversion .CONV_Bitcast .., _ => True
  | _, _ => False

section Inst
variable {H : Type} [LHeap H] [Who]

/-- **The E3 exclusions** at the state `s` (see the table in the module docstring). A contraction
must be computed without reading the oracle (`OracleFree`, as `fbinC_reach64`), for every pair of
operand bit patterns; `oracleFree_plain` discharges it for one unguarded contraction on plain
operands. -/
def E3Ok (fp : FpCfg) (ρ : Env) (s : LLVM2Lean.IR.StG H) (l : Vellvm.Semantics.Handlers.Local.local_env) :
    exp dtyp → Inst → Prop
  | .OP_FBinop .., .fbin op fl f _ _ cs =>
      fl.nnan = false ∧ fl.ninf = false ∧
        (cs = [] ∨ ∀ p₁ p₂ : PVal f.width, ∃ fused s₁,
          OracleFree (H := H) (cs.mapM (·.cands fp.nan f ρ (fbinCandsP fp op fl f p₁ p₂))) s fused s₁)
  | .OP_Fneg _ _, .fneg fl _ _ => fl.nnan = false ∧ fl.ninf = false
  | .OP_FCmp .., .fcmp _ fl _ _ _ => fl.nnan = false ∧ fl.ninf = false
  | .OP_Conversion (.CONV_Pure (.Fpext _)) .., .fcast _ fl _ _ _ _ => fl.nnan = false ∧ fl.ninf = false
  | .OP_Conversion (.CONV_Pure (.Fptrunc _)) .., .fcast _ fl _ _ _ _ => fl.nnan = false ∧ fl.ninf = false
  | .OP_Conversion (.CONV_Pure (.Uitofp nneg)) dt e dt', _ =>
      ∀ v, atomVal l (some dt) e = some v → ItofpFits false nneg (dblOf dt') v
  | .OP_Conversion (.CONV_Pure .Sitofp) dt e dt', _ =>
      ∀ v, atomVal l (some dt) e = some v → ItofpFits true false (dblOf dt') v
  | .OP_Conversion (.CONV_Pure .Fptoui) .., _ => True
  | .OP_Conversion (.CONV_Pure .Fptosi) .., _ => True
  | .OP_Conversion .CONV_Bitcast .., _ => True
  | _, _ => False

/-! ## Helpers -/

omit [Who] in
theorem tyFP (dbl : Bool) : TyRel (dtFP dbl) (.fp (fty dbl)) := by
  cases dbl <;> exact TyRel.fp _ _ rfl

omit [Who] in
theorem dblOf_dtFP (dbl : Bool) : dblOf (dtFP dbl) = dbl := by cases dbl <;> rfl

theorem fbinCVal_nil (fp : FpCfg) (op : LLVM2Lean.IR.FBinOp) (fl : FFlags) (f : FTy) (ρ : Env)
    (a b : Val) : (LLVM2Lean.IR.fbinCVal fp op fl f [] ρ a b : MG H Val)
      = LLVM2Lean.IR.fbinVal fp op fl f a b := rfl

omit [Who] in
theorem eval_fop64 (op : AOp) (f g : Bits.binary64) :
    eval_fop op.v dtD (.DVALUE_Base (.DVALUE_Double f)) (.DVALUE_Base (.DVALUE_Double g))
      = .raise_ret (.DVALUE_Base (.DVALUE_Double (op.v64 f g))) := by
  cases op <;> rfl

omit [Who] in
theorem eval_fop32 (op : AOp) (f g : Bits.binary32) :
    eval_fop op.v dtF (.DVALUE_Base (.DVALUE_Float f)) (.DVALUE_Base (.DVALUE_Float g))
      = .raise_ret (.DVALUE_Base (.DVALUE_Float (op.v32 f g))) := by
  cases op <;> rfl

omit [Who] in
theorem not_nanRes64 (op : AOp) (v₁ v₂ : dvalue) (h : NoNaNRes (eval_fop op.v dtD v₁ v₂)) :
    ¬ Equiv.Ops.FOps.NaNRes64 op v₁ v₂ := by
  rintro ⟨f, g, rfl, rfl, hn⟩
  have := h _ (eval_fop64 op f g)
  simp [nanV, hn] at this

omit [Who] in
theorem not_nanRes32 (op : AOp) (v₁ v₂ : dvalue) (h : NoNaNRes (eval_fop op.v dtF v₁ v₂)) :
    ¬ Equiv.Ops.FOps.NaNRes32 op v₁ v₂ := by
  rintro ⟨f, g, rfl, rfl, hn⟩
  have := h _ (eval_fop32 op f g)
  simp [nanV, hn] at this

omit [Who] in
/-- `bitcast`'s Vellvm branch on the four pairs is `bitcastE` (the types differ, the sizes agree). -/
theorem bitcastV_eq (p : BcPair) (v : dvalue) :
    Equiv.Sim.VInstrFloat.bitcastV p.dfrom v p.dto = Equiv.Ops.FCast.bitcastE p.dfrom v p.dto := by
  cases p <;>
  · simp only [Equiv.Sim.VInstrFloat.bitcastV, BcPair.dfrom, BcPair.dto, dtI, dtF, dtD,
      Equiv.Ops.FCast.Proofs.bs]
    rfl

omit [Who] in
/-- `uitofp`/`sitofp` on a related integer operand in Vellvm's range: E1 (without `nsz`) and E3. -/
theorem itofp_both (ι : PtrMap) (fp : FpCfg) (fl : FFlags) (signed nneg dbl : Bool) (sz : positive)
    (v : dvalue) (x : Val) (h : ValRel ι (dtI sz) v x) (hfit : ItofpFits signed nneg dbl v) :
    (fl.nsz = false → ∀ (o : FVM.Orc) (s : LLVM2Lean.IR.StG H), ResultRel.Strict ι (dtFP dbl)
        (Vellvm.Semantics.Operations.Conversion.convert_pure (vItofp signed nneg) (dtI sz) v (dtFP dbl))
        (runMG o (LLVM2Lean.IR.fcastVal fp (lItofp signed) fl nneg (.int sz.toNat) (.fp (fty dbl)) x) s)) ∧
    (∀ s : LLVM2Lean.IR.StG H, ∃ o, ResultRel.Strict ι (dtFP dbl)
        (Vellvm.Semantics.Operations.Conversion.convert_pure (vItofp signed nneg) (dtI sz) v (dtFP dbl))
        (runMG o (LLVM2Lean.IR.fcastVal fp (lItofp signed) fl nneg (.int sz.toNat) (.fp (fty dbl)) x) s)) := by
  cases h with
  | int _ i =>
    exact ⟨fun hnsz o s => (Equiv.Ops.FConv.itofp_agree_iff ι fp fl hnsz signed nneg dbl sz i o s).2 hfit,
      fun s => Equiv.Ops.FConv.itofp_reach ι fp fl signed nneg dbl sz i hfit s⟩
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht
    subst ht
    exact ⟨fun _ o s => Equiv.Ops.FConv.itofp_poison ι fp fl signed nneg dbl sz o s,
      fun s => ⟨FVM.Orc.zero, Equiv.Ops.FConv.itofp_poison ι fp fl signed nneg dbl sz _ s⟩⟩

omit [Who] in
theorem BcPair.tyFrom (p : BcPair) : TyRel p.dfrom p.lfrom := by
  cases p <;> first | exact TyRel.int _ | exact TyRel.fp _ _ rfl

omit [Who] in
theorem BcPair.tyTo (p : BcPair) : TyRel p.dto p.lto := by
  cases p <;> first | exact TyRel.int _ | exact TyRel.fp _ _ rfl

/-- `castVal .bitcast` on the four scalar pairs returns its operand's bits, with no event and the
state unchanged (`llbc`, as a run). -/
theorem castVal_bitcast_run (n : Nat) (sd dd : LLVM2Lean.IR.Ty) (fl : CastFlags) (b : PVal n)
    (o : FVM.Orc) (s : LLVM2Lean.IR.StG H)
    (hc : (sd = .int 64 ∧ dd = .fp .double ∧ n = 64) ∨ (sd = .fp .double ∧ dd = .int 64 ∧ n = 64) ∨
      (sd = .int 32 ∧ dd = .fp .float ∧ n = 32) ∨ (sd = .fp .float ∧ dd = .int 32 ∧ n = 32)) :
    (LLVM2Lean.IR.castVal .bitcast fl sd dd (.int n b) : MG H Val).run o s
      = .ret [] (.ok (.int n b), s) := by
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases b <;>
  first | rfl | (simp only [LLVM2Lean.IR.castVal, LLVM2Lean.IR.bitcastVal, LLVM2Lean.IR.bitcastLanesVal,
                   LLVM2Lean.IR.Ty.bitLanes, FTy.width, Val.bitLanes, Val.asInt_int]
                 simp [List.zipIdx])

/-- **`bitcast` at the instruction**: `castVal` then `provRes` (the identity on an integer). -/
theorem bitcast_sim (ι : PtrMap) (p : BcPair) (ρ : Env) (sl : I2PSlice) (v : dvalue) (x : Val)
    (h : ValRel ι p.dfrom v x) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    ResultRel.Strict ι p.dto (Equiv.Sim.VInstrFloat.bitcastV p.dfrom v p.dto)
      (runMG o (do LLVM2Lean.IR.provRes ρ sl (← LLVM2Lean.IR.castVal .bitcast {} p.lfrom p.lto x) : MG H Val) s) := by
  rw [bitcastV_eq]
  cases p <;> simp only [BcPair.lfrom, BcPair.lto, BcPair.dfrom, BcPair.dto] at h ⊢
  case i2f64 =>
    obtain ⟨b, rfl⟩ := Equiv.Sim.Instr.ValRel.int_shape (sz := 64) h
    erw [Equiv.Ops.FOps.runMG_bind_of_run o _ _ s s _ _ (castVal_bitcast_run 64 _ _ {} b o s (.inl ⟨rfl, rfl, rfl⟩)),
      Equiv.Ops.FCast.provRes_int, Equiv.Ops.runMG_pure,
      ← Equiv.Ops.FCast.Proofs.llbc 64 (.int 64) (.fp .double) {} b o s (.inl ⟨rfl, rfl, rfl⟩)]
    exact Equiv.Ops.FCast.bitcast_i2f64 ι {} v _ h o s
  case f2i64 =>
    obtain ⟨b, rfl⟩ := Equiv.Ops.FOps.valRel_double_int h
    erw [Equiv.Ops.FOps.runMG_bind_of_run o _ _ s s _ _ (castVal_bitcast_run 64 _ _ {} b o s (.inr (.inl ⟨rfl, rfl, rfl⟩))),
      Equiv.Ops.FCast.provRes_int, Equiv.Ops.runMG_pure,
      ← Equiv.Ops.FCast.Proofs.llbc 64 (.fp .double) (.int 64) {} b o s (.inr (.inl ⟨rfl, rfl, rfl⟩))]
    exact Equiv.Ops.FCast.bitcast_f2i64 ι {} v _ h o s
  case i2f32 =>
    obtain ⟨b, rfl⟩ := Equiv.Sim.Instr.ValRel.int_shape (sz := 32) h
    erw [Equiv.Ops.FOps.runMG_bind_of_run o _ _ s s _ _ (castVal_bitcast_run 32 _ _ {} b o s (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))),
      Equiv.Ops.FCast.provRes_int, Equiv.Ops.runMG_pure,
      ← Equiv.Ops.FCast.Proofs.llbc 32 (.int 32) (.fp .float) {} b o s (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))]
    exact Equiv.Ops.FCast.bitcast_i2f32 ι {} v _ h o s
  case f2i32 =>
    obtain ⟨b, rfl⟩ := Equiv.Ops.FOps.valRel_float_int h
    erw [Equiv.Ops.FOps.runMG_bind_of_run o _ _ s s _ _ (castVal_bitcast_run 32 _ _ {} b o s (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))),
      Equiv.Ops.FCast.provRes_int, Equiv.Ops.runMG_pure,
      ← Equiv.Ops.FCast.Proofs.llbc 32 (.fp .float) (.int 32) {} b o s (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))]
    exact Equiv.Ops.FCast.bitcast_f2i32 ι {} v _ h o s

/-! ## The statement -/

/-- **Floating-point operations.** A related pair with atom operands, well formed in `Γ`, in
agreeing environments: Vellvm's result `r` exists, the result types are related, and LLVM2Lean's
instruction gives a result strictly related to `r` at every oracle under `E1Ok` (**E1**), at some
oracle under `E3Ok` (**E3**). The exclusions cite D-0011, D-0033, D-0034 and D-0040. -/
theorem instrF_sim {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env}
    {e : exp dtyp} {i : Inst} (fp : FpCfg) (sl : I2PSlice)
    (hE : EnvRel ι sc Γ l ρ) (hI : FExpInstRel m sc e i) (hA : atomsF e = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ()) :
    ∃ (r : EOU dvalue) (dt : dtyp), opValF l e = some r ∧ TyRel dt i.resultTy ∧
      (E1Ok l e i → ∀ o s,
        ResultRel.Strict ι dt r (runMG o (Inst.exec ρ i [] fp sl : MG H Val) s)) ∧
      (∀ s, E3Ok fp ρ s l e i → ∃ o,
        ResultRel.Strict ι dt r (runMG o (Inst.exec ρ i [] fp sl : MG H Val) s)) := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  cases hI with
  | @fbin op fm dbl e1 e2 a b cs _ _ h1 h2 =>
    simp only [atomsF, Bool.and_eq_true] at hA
    have hc1 := hops (a, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (b, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1 hA.1 (tyFP dbl) hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h2 hA.2 (tyFP dbl) hc2
    refine ⟨eval_fop op.v (dtFP dbl) v1 v2, _, by simp [opValF, hv1, hv2], tyFP dbl, fun hE1 o s => ?_, fun s hE3 => ?_⟩ <;>
      simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind]
    · obtain ⟨hfl, rfl, hnn⟩ := hE1
      have hnn := hnn v1 v2 hv1 hv2
      rw [fbinCVal_nil, hfl]
      cases dbl
      · exact Equiv.Ops.FOps.fbin_agree32 ι op fp v1 v2 x1 x2 hr1 hr2 (not_nanRes32 op v1 v2 hnn) o s
      · exact Equiv.Ops.FOps.fbin_agree64 ι op fp v1 v2 x1 x2 hr1 hr2 (not_nanRes64 op v1 v2 hnn) o s
    · obtain ⟨hnnan, hninf, hcs⟩ := hE3
      cases cs with
      | nil =>
        rw [fbinCVal_nil]
        cases dbl
        · exact Equiv.Ops.FOps.fbin_reach32 ι op fp _ hnnan hninf v1 v2 x1 x2 hr1 hr2 s
        · exact Equiv.Ops.FOps.fbin_reach64 ι op fp _ hnnan hninf v1 v2 x1 x2 hr1 hr2 s
      | cons c cs =>
        have hm := hcs.resolve_left (by simp)
        cases dbl
        · exact Equiv.Ops.FOps.fbinC_reach32 ι op fp _ hnnan hninf v1 v2 x1 x2 hr1 hr2 c cs ρ s
            (fun p₁ p₂ _ _ => hm p₁ p₂)
        · exact Equiv.Ops.FOps.fbinC_reach64 ι op fp _ hnnan hninf v1 v2 x1 x2 hr1 hr2 c cs ρ s
            (fun p₁ p₂ _ _ => hm p₁ p₂)
  | @fneg fm dbl e0 a _ h1 =>
    simp only [atomsF] at hA
    have hc1 := hops (a, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1 hA (tyFP dbl) hc1
    refine ⟨eval_fneg (dtFP dbl) v1, _, by simp [opValF, hv1], tyFP dbl, fun hE1 o s => ?_, fun s hE3 => ?_⟩ <;>
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
    · have hfl : fmfTr fm = {} := hE1
      rw [hfl]
      cases dbl
      · exact Equiv.Ops.FOps.fneg_agree32 ι fp v1 x1 hr1 o s
      · exact Equiv.Ops.FOps.fneg_agree64 ι fp v1 x1 hr1 o s
    · obtain ⟨hnnan, hninf⟩ := hE3
      cases dbl
      · exact Equiv.Ops.FOps.fneg_reach32 ι fp _ hnnan hninf v1 x1 hr1 s
      · exact Equiv.Ops.FOps.fneg_reach64 ι fp _ hnnan hninf v1 x1 hr1 s
  | @fcmp c fm dbl e1 e2 a b _ h1 h2 =>
    simp only [atomsF, Bool.and_eq_true] at hA
    have hc1 := hops (a, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (b, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1 hA.1 (tyFP dbl) hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h2 hA.2 (tyFP dbl) hc2
    have key : (fcmpTr fm).nnan = false → (fcmpTr fm).ninf = false → ∀ o s,
        ResultRel.Strict ι Equiv.Ops.FOps.dtI1 (eval_fcmp c (dtFP dbl) v1 v2)
          (runMG o (Inst.exec ρ (.fcmp (cmpPred c) (fcmpTr fm) (fty dbl) a b) [] fp sl : MG H Val) s) := by
      intro hnnan hninf o s
      simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind]
      cases dbl
      · exact Equiv.Ops.FOps.fcmp_agree32 ι c _ hnnan hninf v1 v2 x1 x2 hr1 hr2 o s
      · exact Equiv.Ops.FOps.fcmp_agree64 ι c _ hnnan hninf v1 v2 x1 x2 hr1 hr2 o s
    exact ⟨eval_fcmp c (dtFP dbl) v1 v2, _, by simp [opValF, hv1, hv2], TyRel.int 1, fun hE1 o s => key hE1.1 hE1.2 o s,
      fun s hE3 => ⟨FVM.Orc.zero, key hE3.1 hE3.2 _ s⟩⟩
  | @fpext fs e0 a _ h1 =>
    simp only [atomsF] at hA
    have hc1 := hops (a, .fp .float) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1 hA (tyFP false) hc1
    refine ⟨Vellvm.Semantics.Operations.Conversion.convert_pure (.Fpext fs) dtF v1 dtD, _, by simp [opValF, hv1], tyFP true, fun hE1 o s => ?_, fun s hE3 => ?_⟩ <;>
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
    · obtain ⟨hnsz, hninf, hn⟩ := hE1
      have hn := hn v1 hv1
      refine Equiv.Ops.FConv.fpext_agree ι fp fs _ hnsz hninf v1 x1 hr1 ?_ o s
      rintro ⟨f, rfl, hf⟩
      simp [nanV, hf] at hn
    · obtain ⟨hnnan, hninf⟩ := hE3
      exact Equiv.Ops.FConv.fpext_reach ι fp fs _ hnnan hninf v1 x1 hr1 s
  | @fptrunc fs e0 a _ _ h1 =>
    simp only [atomsF] at hA
    have hc1 := hops (a, .fp .double) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1 hA (tyFP true) hc1
    refine ⟨Vellvm.Semantics.Operations.Conversion.convert_pure (.Fptrunc fs) dtD v1 dtF, _, by simp [opValF, hv1], tyFP false, fun hE1 o s => ?_, fun s hE3 => ?_⟩ <;>
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
    · obtain ⟨hnsz, hninf, hn⟩ := hE1
      have hn := hn v1 hv1
      refine Equiv.Ops.FConv.fptrunc_agree ι fp fs _ hnsz hninf v1 x1 hr1 ?_ o s
      rintro ⟨f, rfl, hf⟩
      simp [nanV, hf] at hn
    · obtain ⟨hnnan, hninf⟩ := hE3
      exact Equiv.Ops.FConv.fptrunc_reach ι fp fs _ hnnan hninf v1 x1 hr1 s
  | @fptoi signed dbl sz e0 a h1 =>
    simp only [atomsF] at hA
    have hc1 := hops (a, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1 hA (tyFP dbl) hc1
    have key : ∀ o s, ResultRel.Strict ι (dtI sz)
        (Vellvm.Semantics.Operations.Conversion.convert_pure (vFptoi signed) (dtFP dbl) v1 (dtI sz))
        (runMG o (Inst.exec ρ (.fcast (lFptoi signed) {} false (.fp (fty dbl)) (.int sz.toNat) a) [] fp sl
          : MG H Val) s) := by
      intro o s
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
      exact Equiv.Ops.FConv.fptoi_agree ι fp {} signed dbl sz v1 x1 hr1 o s
    exact ⟨_, _, by simp [opValF, hv1], TyRel.int sz, fun _ o s => key o s,
      fun s _ => ⟨FVM.Orc.zero, key _ s⟩⟩
  | @itofp signed nneg dbl sz e0 a hsn h1 =>
    simp only [atomsF] at hA
    have hc1 := hops (a, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE h1 hA (TyRel.int sz) hc1
    refine ⟨Vellvm.Semantics.Operations.Conversion.convert_pure (vItofp signed nneg) (dtI sz) v1 (dtFP dbl), _, by simp [opValF, hv1], tyFP dbl, fun hE1 o s => ?_, fun s hE3 => ?_⟩ <;>
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
    · cases signed
      · obtain ⟨hnsz, hfit⟩ := hE1
        have hfit : ItofpFits false nneg dbl v1 := by simpa [dblOf_dtFP] using hfit v1 hv1
        exact (itofp_both ι fp {} false nneg dbl sz v1 x1 hr1 hfit).1 hnsz o s
      · obtain rfl := hsn rfl
        obtain ⟨hnsz, hfit⟩ := hE1
        have hfit : ItofpFits true false dbl v1 := by simpa [dblOf_dtFP] using hfit v1 hv1
        exact (itofp_both ι fp {} true false dbl sz v1 x1 hr1 hfit).1 hnsz o s
    · cases signed
      · have hfit : ItofpFits false nneg dbl v1 := by simpa [dblOf_dtFP] using hE3 v1 hv1
        exact (itofp_both ι fp {} false nneg dbl sz v1 x1 hr1 hfit).2 s
      · obtain rfl := hsn rfl
        have hfit : ItofpFits true false dbl v1 := by simpa [dblOf_dtFP] using hE3 v1 hv1
        exact (itofp_both ι fp {} true false dbl sz v1 x1 hr1 hfit).2 s
  | @bitcast p e0 a h1 =>
    simp only [atomsF] at hA
    have hc1 := hops (a, p.lfrom) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ :=
      Equiv.Sim.Instr.opd_sim (H := H) hE h1 hA (BcPair.tyFrom p) hc1
    have key : ∀ o s, ResultRel.Strict ι p.dto (Equiv.Sim.VInstrFloat.bitcastV p.dfrom v1 p.dto)
        (runMG o (Inst.exec ρ (.cast .bitcast {} p.lfrom p.lto a) [] fp sl : MG H Val) s) := by
      intro o s
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
      exact bitcast_sim ι p ρ sl v1 x1 hr1 o s
    exact ⟨_, _, by simp [opValF, hv1], BcPair.tyTo p, fun _ o s => key o s,
      fun s _ => ⟨FVM.Orc.zero, key _ s⟩⟩

end Inst

end Equiv.Sim.InstrFloat
