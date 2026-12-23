import Equiv.Sim.InstrFloat
import Equiv.Corr.Defs

/-!
# `Corr` gives the floating-point relation

**Proved** (standard axioms). `Equiv/Sim/InstrFloat.lean` states the F5 instruction simulation
over a provisional relation `FExpInstRel`, written before `Corr` had floating-point constructors.
P2.4f5 adds them to `Corr`'s `ExpInstRel` (`Equiv/Corr/Defs.lean`: `fbin`, `fneg`, `fcmp`,
`fpext`, `fptrunc`, `fptoi`, `itofp`, `bitcastF`). This file connects the two, so that
`instrF_sim`'s hypothesis is a consequence of `Corr`:

* `fexp_of_corr`: a `Corr`-related pair whose LLVM2Lean instruction is a floating-point one
  (`FInst`: `fbin`, `fneg`, `fcmp`, `fcast`, or a `bitcast`) is `FExpInstRel`-related;
* `corr_of_fexp`: the converse, so the two relations coincide on floating-point instructions and
  `FExpInstRel` neither admits a pair `Corr` rejects nor misses one it relates.

The `FInst` side condition only selects the instruction kinds; it is not an extra hypothesis on a
related pair: `Corr`'s integer `cast` relates no `bitcast` (`convTr`), so every `ExpInstRel` pair
with an `FInst` instruction comes from one of the eight F5 constructors.

The two sides' auxiliary definitions are matched one to one: `fpArith? v = some f` is `dbl`
(`dtFP`/`fty`), `fbinopTr` is `AOp` (`frem` related by neither), `fmfOk`/`fcmpFmfOk` are
`FmfOk`/`FcmpOk`, `fcmpTr` is `cmpPred`, `fcmpFmfTr` is `InstrFloat.fcmpTr`, `fmfTr` is the same
function, `fptoiTr`/`itofpTr` are `vFptoi`/`lFptoi` and `vItofp`/`lItofp`, and `fpBitcast` with
`TyRel` is `BcPair`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Bridge (TyRel)
open Equiv.Ops.FOps (dtD dtF cmpPred)
open Equiv.Ops.FloatRound (AOp)
open Equiv.Ops.FConv (dtI dtFP fty vItofp vFptoi lItofp lFptoi)
open LLVM2Lean.IR (Module Inst)

set_option autoImplicit false

namespace Equiv.Sim.InstrFloat

/-- The floating-point instruction kinds: `fbin`, `fneg`, `fcmp`, `fcast` and `bitcast`. -/
def FInst : Inst → Prop
  | .fbin .. | .fneg .. | .fcmp .. | .fcast .. => True
  | .cast .bitcast .. => True
  | _ => False

theorem fmfOk_iff (fm : List fast_math) : Equiv.Corr.fmfOk fm = true ↔ FmfOk fm := by
  simp [Equiv.Corr.fmfOk, FmfOk, and_assoc]

theorem fcmpFmfOk_iff (fm : List fast_math) : Equiv.Corr.fcmpFmfOk fm = true ↔ FcmpOk fm := by
  simp [Equiv.Corr.fcmpFmfOk, FcmpOk]

theorem fmfTr_eq : Equiv.Corr.fmfTr = fmfTr := rfl

theorem fcmpFmfTr_eq : Equiv.Corr.fcmpFmfTr = fcmpTr := rfl

theorem fcmpTr_eq : Equiv.Corr.fcmpTr = cmpPred := by
  funext c; cases c <;> rfl

/-- `fpArith?` is `dbl`: the variant and the format are `dtFP dbl`'s and `fty dbl`'s. -/
theorem fpArith?_dbl {v : floating_point_variant} {f : LLVM2Lean.IR.FTy}
    (h : Equiv.Corr.fpArith? v = some f) :
    ∃ dbl, (DTYPE_Base (DTYPE_FP v) : dtyp) = dtFP dbl ∧ f = fty dbl := by
  cases v <;> simp [Equiv.Corr.fpArith?] at h <;> subst h
  · exact ⟨false, rfl, rfl⟩
  · exact ⟨true, rfl, rfl⟩

theorem fpArith?_fty (dbl : Bool) :
    ∃ v, (dtFP dbl : dtyp) = .DTYPE_Base (.DTYPE_FP v) ∧ Equiv.Corr.fpArith? v = some (fty dbl) := by
  cases dbl
  · exact ⟨.FP_float, rfl, rfl⟩
  · exact ⟨.FP_double, rfl, rfl⟩

/-- `fbinopTr` is `AOp`. -/
theorem fbinopTr_aop {fop : fbinop} {op : LLVM2Lean.IR.FBinOp}
    (h : Equiv.Corr.fbinopTr fop = some op) : ∃ a : AOp, fop = a.v ∧ op = a.l := by
  cases fop <;> simp [Equiv.Corr.fbinopTr] at h <;> subst h
  · exact ⟨.add, rfl, rfl⟩
  · exact ⟨.sub, rfl, rfl⟩
  · exact ⟨.mul, rfl, rfl⟩
  · exact ⟨.div, rfl, rfl⟩

theorem fbinopTr_of_aop (a : AOp) : Equiv.Corr.fbinopTr a.v = some a.l := by
  cases a <;> rfl

/-- `fpBitcast` is `BcPair`. -/
theorem fpBitcast_pair {dfrom dto : dtyp} (h : Equiv.Corr.fpBitcast dfrom dto = true) :
    ∃ p : BcPair, dfrom = p.dfrom ∧ dto = p.dto := by
  unfold Equiv.Corr.fpBitcast at h
  split at h
  · exact ⟨.i2f32, rfl, rfl⟩
  · exact ⟨.f2i32, rfl, rfl⟩
  · exact ⟨.i2f64, rfl, rfl⟩
  · exact ⟨.f2i64, rfl, rfl⟩
  · cases h

theorem fpBitcast_of_pair (p : BcPair) : Equiv.Corr.fpBitcast p.dfrom p.dto = true := by
  cases p <;> rfl

/-- **`Corr` gives `FExpInstRel`.** A `Corr`-related operation whose instruction is a
floating-point one is related by `FExpInstRel`, the hypothesis of `instrF_sim`. -/
theorem fexp_of_corr {m : Module} {sc : Equiv.Corr.Scope} {e : exp dtyp} {i : Inst}
    (h : Equiv.Corr.ExpInstRel m sc e i) (hi : FInst i) : FExpInstRel m sc e i := by
  cases h with
  | fbin ho hf hok hc h1 h2 =>
    obtain ⟨a, rfl, rfl⟩ := fbinopTr_aop ho
    obtain ⟨dbl, hd, rfl⟩ := fpArith?_dbl hf
    rw [hd] at h1 h2 ⊢
    exact .fbin (op := a) ((fmfOk_iff _).1 hok) (fun hn => hc (by simpa using hn)) h1 h2
  | fneg hf hok h1 =>
    obtain ⟨dbl, hd, rfl⟩ := fpArith?_dbl hf
    rw [hd] at h1 ⊢
    exact .fneg ((fmfOk_iff _).1 hok) h1
  | fcmp hf hok h1 h2 =>
    obtain ⟨dbl, hd, rfl⟩ := fpArith?_dbl hf
    rw [hd] at h1 h2 ⊢
    rw [fcmpTr_eq, fcmpFmfTr_eq]
    exact .fcmp ((fcmpFmfOk_iff _).1 hok) h1 h2
  | fpext hok h1 => exact .fpext ((fmfOk_iff _).1 hok) h1
  | fptrunc hok hc h1 =>
    exact .fptrunc ((fmfOk_iff _).1 hok) (fun hn => by simp [hn] at hc) h1
  | @fptoi c v sz e op f a ho hf h1 =>
    obtain ⟨dbl, hd, rfl⟩ := fpArith?_dbl hf
    rw [hd] at h1 ⊢
    cases c <;> simp [Equiv.Corr.fptoiTr] at ho <;> subst ho
    · exact .fptoi (signed := false) h1
    · exact .fptoi (signed := true) h1
  | @itofp c v sz e op nneg f a ho hf h1 =>
    obtain ⟨dbl, hd, rfl⟩ := fpArith?_dbl hf
    rw [hd]
    cases c <;> simp [Equiv.Corr.itofpTr] at ho
    · obtain ⟨rfl, rfl⟩ := ho
      exact .itofp (signed := false) (fun h => by cases h) h1
    · obtain ⟨rfl, rfl⟩ := ho
      exact .itofp (signed := true) (fun _ => rfl) h1
  | bitcastF hb ht1 ht2 h1 =>
    obtain ⟨p, rfl, rfl⟩ := fpBitcast_pair hb
    obtain rfl := TyRel.unique ht1 p.tyFrom
    obtain rfl := TyRel.unique ht2 p.tyTo
    exact .bitcast h1
  | @cast conv dfrom dto e op fl src dst a hc =>
    -- `convTr` relates `trunc`/`zext`/`sext` only, never a `bitcast`.
    exfalso
    have hb : op = .bitcast := by
      unfold FInst at hi; split at hi <;> first | rfl | (simp_all) | cases hi
    subst hb
    unfold Equiv.Corr.convTr at hc
    split at hc <;> simp at hc
  | bin | icmp | select | freeze | vbin | extractValue | insertValue | extractElement
  | insertElement | shuffleVector | gep => simp [FInst] at hi

/-- **The converse**: `FExpInstRel` relates only what `Corr` relates. -/
theorem corr_of_fexp {m : Module} {sc : Equiv.Corr.Scope} {e : exp dtyp} {i : Inst}
    (h : FExpInstRel m sc e i) : Equiv.Corr.ExpInstRel m sc e i := by
  cases h with
  | @fbin a fm dbl e1 e2 x y cs hok hc h1 h2 =>
    obtain ⟨v, hd, hf⟩ := fpArith?_fty dbl
    rw [hd] at h1 h2 ⊢
    rw [← fmfTr_eq]
    exact .fbin (fbinopTr_of_aop a) hf ((fmfOk_iff _).2 hok)
      (fun hn => hc (by simpa using hn)) h1 h2
  | @fneg fm dbl e x hok h1 =>
    obtain ⟨v, hd, hf⟩ := fpArith?_fty dbl
    rw [hd] at h1 ⊢
    rw [← fmfTr_eq]
    exact .fneg hf ((fmfOk_iff _).2 hok) h1
  | @fcmp c fm dbl e1 e2 x y hok h1 h2 =>
    obtain ⟨v, hd, hf⟩ := fpArith?_fty dbl
    rw [hd] at h1 h2 ⊢
    rw [← fcmpTr_eq, ← fcmpFmfTr_eq]
    exact .fcmp hf ((fcmpFmfOk_iff _).2 hok) h1 h2
  | fpext hok h1 => rw [← fmfTr_eq]; exact .fpext ((fmfOk_iff _).2 hok) h1
  | fptrunc hok hc h1 =>
    rw [← fmfTr_eq]
    exact .fptrunc ((fmfOk_iff _).2 hok) (by simpa using hc) h1
  | @fptoi signed dbl sz e x h1 =>
    obtain ⟨v, hd, hf⟩ := fpArith?_fty dbl
    rw [hd] at h1 ⊢
    cases signed
    · exact .fptoi (c := .Fptoui) rfl hf h1
    · exact .fptoi (c := .Fptosi) rfl hf h1
  | @itofp signed nneg dbl sz e x hs h1 =>
    obtain ⟨v, hd, hf⟩ := fpArith?_fty dbl
    rw [hd]
    cases signed
    · exact .itofp (c := .Uitofp nneg) rfl hf h1
    · obtain rfl := hs rfl
      exact .itofp (c := .Sitofp) rfl hf h1
  | @bitcast p e x h1 => exact .bitcastF (fpBitcast_of_pair p) p.tyFrom p.tyTo h1

/-- `Corr` and `FExpInstRel` coincide on floating-point instructions. -/
theorem fexp_iff_corr {m : Module} {sc : Equiv.Corr.Scope} {e : exp dtyp} {i : Inst}
    (hi : FInst i) : FExpInstRel m sc e i ↔ Equiv.Corr.ExpInstRel m sc e i :=
  ⟨corr_of_fexp, fun h => fexp_of_corr h hi⟩

end Equiv.Sim.InstrFloat
