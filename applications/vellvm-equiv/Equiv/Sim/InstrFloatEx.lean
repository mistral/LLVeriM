import Equiv.Sim.InstrFloat

/-!
# Examples and mutations for `instrF_sim` (rule 6)

Each example instantiates `instrF_sim` on a real instruction: a Vellvm expression over locals, the
LLVM2Lean `Inst` over levels, the related environments, and `Inst.wf` discharged by `rfl`. The
programs follow the corpus:
- `fadd double 1.0, 2.0` (E1);
- `third_party/vellvm/tests/llvm-arith/double/snan.ll`: `fadd double sNaN(1), 3.14` (E3 only, D-0011);
- `double/i8_uitofp_double.ll`: `uitofp i8 -1 to double` (E1), with `nneg` (poison on both sides);
- `uitofp i33 4294967297 to float`, outside the D-0033 range: the E1 hypothesis fails, and so does
  the conclusion, at every oracle (the hypothesis is not vacuous);
- bitcast `i64 0x7FF0000000000001 → double` (the NaN payload is kept) and
  `llvm2lean/corpus/stage1/upstream/bitcast_le.ll`'s `bitcast float 2.0 to i32`;
- `fcmp uno double NaN, 1.0` (`float/fcmp.ll`).
Each has a mutation that the theorem refutes.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstrFloat (opValF)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Bridge.Float (toBits64 toBits32 ofBits64 ofBits32)
open Equiv.Ops (ResultRel runMG)
open Equiv.Ops.FOps (dtD dtF cmpPred)
open Equiv.Ops.FConv (dtI dtFP fty vItofp lItofp)
open Equiv.Corr (OpdRel)
open LLVM2Lean.IR (Env Ctx Val Inst Module MG LHeap Who FpCfg I2PSlice)
open Equiv.Sim.InstrFloat
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Sim.InstrFloatEx

/-! ## Environments -/

def x0 : raw_id := .Anon 0
def x1 : raw_id := .Anon 1
/-- One local / two locals. -/
def l1 (a : dvalue) : Vellvm.Semantics.Handlers.Local.local_env := Maps.add x0 a Maps.empty
def l2 (a b : dvalue) : Vellvm.Semantics.Handlers.Local.local_env :=
  Maps.add x1 b (Maps.add x0 a Maps.empty)
def eL (x : raw_id) : exp dtyp := .EXP_Ident (.ID_Local x)
def dD (b : BitVec 64) : dvalue := .DVALUE_Base (.DVALUE_Double (ofBits64 b))
def vD (b : BitVec 64) : Val := .int 64 (.val (toBits64 (ofBits64 b)))

theorem env1 {dt : dtyp} {t : LLVM2Lean.IR.Ty} {v : dvalue} {w : Val} (ht : TyRel dt t)
    (hv : ValRel PtrMap.empty dt v w) : EnvRel PtrMap.empty [some x0] #[t] (l1 v) #[w] := by
  refine ⟨rfl, rfl, fun lvl x h => ?_⟩
  rcases lvl with _ | lvl
  · cases h; exact ⟨v, w, t, rfl, rfl, rfl, dt, ht, hv⟩
  · simp at h

theorem env2 {dt : dtyp} {t : LLVM2Lean.IR.Ty} {v u : dvalue} {w z : Val} (ht : TyRel dt t)
    (hv : ValRel PtrMap.empty dt v w) (hu : ValRel PtrMap.empty dt u z) :
    EnvRel PtrMap.empty [some x0, some x1] #[t, t] (l2 v u) #[w, z] := by
  refine ⟨rfl, rfl, fun lvl x h => ?_⟩
  rcases lvl with _ | _ | lvl
  · cases h; exact ⟨v, w, t, rfl, rfl, rfl, dt, ht, hv⟩
  · cases h; exact ⟨u, z, t, rfl, rfl, rfl, dt, ht, hu⟩
  · simp at h

/-! ## Reading a `Strict` result back: LLVM2Lean's value is determined -/

theorem ret_double {ι : PtrMap} {dt : dtyp} {f : Bits.binary64} {x : Except LLVM2Lean.IR.Outcome Val}
    (h : ResultRel.Strict ι dt (.raise_ret (.DVALUE_Base (.DVALUE_Double f))) x) :
    x = .ok (.int 64 (.val (toBits64 f))) := by
  cases h with | val _ w h => cases h; rfl

theorem ret_float {ι : PtrMap} {dt : dtyp} {f : Bits.binary32} {x : Except LLVM2Lean.IR.Outcome Val}
    (h : ResultRel.Strict ι dt (.raise_ret (.DVALUE_Base (.DVALUE_Float f))) x) :
    x = .ok (.int 32 (.val (toBits32 f))) := by
  cases h with | val _ w h => cases h; rfl

theorem ret_int {ι : PtrMap} {dt : dtyp} {sz : positive} {i : Integers.bit_int sz}
    {x : Except LLVM2Lean.IR.Outcome Val}
    (h : ResultRel.Strict ι dt (.raise_ret (.DVALUE_Base (.DVALUE_I sz i))) x) :
    x = .ok (.int sz.toNat (.val (Equiv.Bridge.Int.toBV sz i))) := by
  cases h with | val _ w h => cases h; rfl

section Ex
variable {H : Type} [LHeap H] [Who]

/-! ## `fadd double` (E1) -/

def eAdd : exp dtyp := .OP_FBinop .FAdd [] dtD (eL x0) (eL x1)
def iAdd : Inst := .fbin .fadd {} .double (.loc 0) (.loc 1) []

/-- `fadd double 1.0, 2.0` on locals: E1, so LLVM2Lean gives `3.0` at every oracle. -/
theorem fadd_e1 (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    runMG o (Inst.exec #[vD 0x3FF0000000000000#64, vD 0x4000000000000000#64] iAdd [] fp sl : MG H Val) s
      = .ok (.int 64 (.val 0x4008000000000000#64)) := by
  obtain ⟨r, dt, hr, -, hE1, -⟩ := instrF_sim (H := H) (m := {}) (e := eAdd) (i := iAdd) fp sl
    (env2 (TyRel.fp _ _ rfl) (ValRel.double (ofBits64 0x3FF0000000000000#64))
      (ValRel.double (ofBits64 0x4000000000000000#64)))
    (FExpInstRel.fbin (op := .add) (dbl := true) (by simp [FmfOk]) (fun _ => rfl) (OpdRel.loc rfl)
      (OpdRel.loc rfl)) rfl rfl
  have hop : opValF (l2 (dD 0x3FF0000000000000#64) (dD 0x4000000000000000#64)) eAdd
      = some (.raise_ret (dD 0x4008000000000000#64)) := rfl
  obtain rfl := Option.some.inj (hr.symm.trans hop)
  have h := hE1 ⟨rfl, rfl, fun v1 v2 h1 h2 => by cases h1; cases h2; intro x hx; cases hx; decide⟩ o s
  exact (ret_double h).trans (by rw [Equiv.Bridge.Float.toBits64_ofBits64])

/-- Mutation: LLVM2Lean's result is not `3.5`. -/
example (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    runMG o (Inst.exec #[vD 0x3FF0000000000000#64, vD 0x4000000000000000#64] iAdd [] fp sl : MG H Val) s
      ≠ .ok (.int 64 (.val 0x400C000000000000#64)) := by
  rw [fadd_e1]; decide

/-! ## `fadd double sNaN(1), 3.14` (`snan.ll`): E3 only (D-0011) -/

def ρN : Env := #[vD 0x7FF0000000000001#64, vD 0x40091EB851EB851F#64]

/-- Some oracle gives Vellvm's result, the unquieted operand `0x7FF0000000000001` (E3). -/
theorem fadd_snan_e3 (fp : FpCfg) (sl : I2PSlice) (s : LLVM2Lean.IR.StG H) : ∃ o,
    runMG o (Inst.exec ρN iAdd [] fp sl : MG H Val) s = .ok (.int 64 (.val 0x7FF0000000000001#64)) := by
  obtain ⟨r, dt, hr, -, -, hE3⟩ := instrF_sim (H := H) (m := {}) (e := eAdd) (i := iAdd) fp sl
    (env2 (TyRel.fp _ _ rfl) (ValRel.double (ofBits64 0x7FF0000000000001#64))
      (ValRel.double (ofBits64 0x40091EB851EB851F#64)))
    (FExpInstRel.fbin (op := .add) (dbl := true) (by simp [FmfOk]) (fun _ => rfl) (OpdRel.loc rfl)
      (OpdRel.loc rfl)) rfl rfl
  have hop : opValF (l2 (dD 0x7FF0000000000001#64) (dD 0x40091EB851EB851F#64)) eAdd
      = some (.raise_ret (dD 0x7FF0000000000001#64)) := rfl
  obtain rfl := Option.some.inj (hr.symm.trans hop)
  obtain ⟨o, h⟩ := hE3 s ⟨rfl, rfl, .inl rfl⟩
  exact ⟨o, (ret_double h).trans (by rw [Equiv.Bridge.Float.toBits64_ofBits64])⟩

omit [Who] in
theorem cands_snan : LLVM2Lean.IR.fbinCands .preferred .fadd {} .double 0x7FF0000000000001#64
      0x40091EB851EB851F#64
    = [0x7FF8000000000000#64, 0xFFF8000000000000#64, 0x7FF8000000000001#64, 0xFFF8000000000001#64,
       0x7FF0000000000001#64, 0xFFF0000000000001#64] := by
  apply eq_of_beq; decide

/-- At `Orc.zero` LLVM2Lean gives the preferred NaN `0x7FF8000000000000`, not Vellvm's. -/
theorem fadd_snan_zero (sl : I2PSlice) (s : LLVM2Lean.IR.StG H) :
    runMG FVM.Orc.zero (Inst.exec ρN iAdd [] {} sl : MG H Val) s
      = .ok (.int 64 (.val 0x7FF8000000000000#64)) := by
  simp only [iAdd, LLVM2Lean.IR.Inst.exec, fbinCVal_nil]
  rw [LLVM2Lean.IR.Opd.eval_loc (show ρN[0]? = some (.int 64 (.val 0x7FF0000000000001#64)) by decide),
    LLVM2Lean.IR.Opd.eval_loc (show ρN[1]? = some (.int 64 (.val 0x40091EB851EB851F#64)) by decide)]
  simp only [pure_bind]
  erw [Equiv.Ops.fbinVal_run (H := H) {} .fadd {} .double rfl, Equiv.Ops.runMG_map_pick]
  simp only [Equiv.Ops.fbinCandsP]
  erw [cands_snan]
  rfl

/-- Mutation (E1 on a NaN result): the `∀ o` conclusion fails at `Orc.zero`, so E1's NaN exclusion
is needed. -/
example (sl : I2PSlice) (s : LLVM2Lean.IR.StG H) :
    ¬ ResultRel.Strict PtrMap.empty dtD (.raise_ret (dD 0x7FF0000000000001#64))
      (runMG FVM.Orc.zero (Inst.exec ρN iAdd [] {} sl : MG H Val) s) := by
  intro h
  have h := (fadd_snan_zero sl s).symm.trans (ret_double h)
  rw [Equiv.Bridge.Float.toBits64_ofBits64] at h
  revert h; decide

/-! ## `uitofp i8 -1 to double` (`i8_uitofp_double.ll`), with and without `nneg` -/

def eU (nneg dbl : Bool) (sz : positive) : exp dtyp :=
  .OP_Conversion (.CONV_Pure (vItofp false nneg)) (dtI sz) (eL x0) (dtFP dbl)
def iU (nneg dbl : Bool) (sz : positive) : Inst :=
  .fcast (lItofp false) {} nneg (.int sz.toNat) (.fp (fty dbl)) (.loc 0)
def m1 : Integers.bit_int 8 := Integers.repr 8 (-1)
def ρU (sz : positive) (i : Integers.bit_int sz) : Env := #[.int sz.toNat (.val (Equiv.Bridge.Int.toBV sz i))]

theorem uitofp_inst (nneg dbl : Bool) (sz : positive) (i : Integers.bit_int sz) (fp : FpCfg) (sl : I2PSlice)
    (hw : LLVM2Lean.IR.Inst.wf {} #[.int sz.toNat] (iU nneg dbl sz) = .ok ()) :
    ∃ r dt, opValF (l1 (.DVALUE_Base (.DVALUE_I sz i))) (eU nneg dbl sz) = some r ∧
      TyRel dt (.fp (fty dbl)) ∧
      (E1Ok (l1 (.DVALUE_Base (.DVALUE_I sz i))) (eU nneg dbl sz) (iU nneg dbl sz) → ∀ o s,
        ResultRel.Strict PtrMap.empty dt r (runMG o (Inst.exec (ρU sz i) (iU nneg dbl sz) [] fp sl : MG H Val) s)) :=
  have ⟨r, dt, hr, ht, hE1, _⟩ := instrF_sim (H := H) (m := {}) (e := eU nneg dbl sz) (i := iU nneg dbl sz)
    fp sl (env1 (TyRel.int sz) (ValRel.int sz i))
    (FExpInstRel.itofp (signed := false) (fun h => nomatch h) (OpdRel.loc rfl)) rfl hw
  ⟨r, dt, hr, ht, hE1⟩

/-- Plain `uitofp`: `255.0` at every oracle (E1). -/
theorem uitofp_e1 (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    runMG o (Inst.exec (ρU 8 m1) (iU false true 8) [] fp sl : MG H Val) s
      = .ok (.int 64 (.val 0x406FE00000000000#64)) := by
  obtain ⟨r, dt, hr, -, hE1⟩ := uitofp_inst (H := H) false true 8 m1 fp sl rfl
  have hop : opValF (l1 (.DVALUE_Base (.DVALUE_I 8 m1))) (eU false true 8)
      = some (.raise_ret (dD 0x406FE00000000000#64)) := rfl
  obtain rfl := Option.some.inj (hr.symm.trans hop)
  have h := hE1 ⟨rfl, fun v hv => by cases hv; exact .inr (by decide)⟩ o s
  exact (ret_double h).trans (by rw [Equiv.Bridge.Float.toBits64_ofBits64])

/-- Mutation: not `-1.0`, the signed reading. -/
example (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    runMG o (Inst.exec (ρU 8 m1) (iU false true 8) [] fp sl : MG H Val) s
      ≠ .ok (.int 64 (.val 0xBFF0000000000000#64)) := by
  rw [uitofp_e1]; decide

/-- `uitofp nneg i8 -1`: poison on both sides, at every oracle (E1). -/
theorem uitofp_nneg_e1 (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    ResultRel.Strict PtrMap.empty dtD (.raise_ret (.DVALUE_Base .DVALUE_Poison))
      (runMG o (Inst.exec (ρU 8 m1) (iU true true 8) [] fp sl : MG H Val) s) := by
  obtain ⟨r, dt, hr, ht, hE1⟩ := uitofp_inst (H := H) true true 8 m1 fp sl rfl
  have hop : opValF (l1 (.DVALUE_Base (.DVALUE_I 8 m1))) (eU true true 8)
      = some (.raise_ret (.DVALUE_Base .DVALUE_Poison)) := rfl
  obtain rfl := Option.some.inj (hr.symm.trans hop)
  have hdt : dt = dtD := by cases ht with | fp v _ hv => cases v <;> first | rfl | cases hv
  subst hdt
  exact hE1 ⟨rfl, fun v hv => by cases hv; exact .inl (by decide)⟩ o s

/-- Mutation: the `nneg` result is not `255.0`. -/
example (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    ¬ ResultRel.Strict PtrMap.empty dtD (.raise_ret (dD 0x406FE00000000000#64))
      (runMG o (Inst.exec (ρU 8 m1) (iU true true 8) [] fp sl : MG H Val) s) := by
  intro h
  have h₀ := uitofp_nneg_e1 fp sl o s
  rw [ret_double h] at h₀
  cases h₀ with
  | val _ _ hv =>
    have := (ValRel.poison_iff (TyRel.fp _ _ rfl) _).1 hv
    simp [LLVM2Lean.IR.Val.poisonOf, LLVM2Lean.IR.Val.fill] at this
    exact nomatch this.2

/-- D-0033 boundary: `uitofp i33 4294967297 to float`. E1's range hypothesis fails here, and so does
the E1 conclusion, at every oracle: the hypothesis is not vacuous. -/
example (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    ¬ E1Ok (l1 (.DVALUE_Base (.DVALUE_I 33 (Integers.repr 33 4294967297)))) (eU false false 33)
        (iU false false 33) ∧
    ¬ ResultRel.Strict PtrMap.empty dtF
        (Vellvm.Semantics.Operations.Conversion.convert_pure (vItofp false false) (dtI 33)
          (.DVALUE_Base (.DVALUE_I 33 (Integers.repr 33 4294967297))) (dtFP false))
        (runMG o (Inst.exec (ρU 33 (Integers.repr 33 4294967297)) (iU false false 33) [] fp sl : MG H Val) s) := by
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
  · have h := h _ rfl
    rcases h with h | h <;> revert h <;> decide
  · simp only [iU, ρU, LLVM2Lean.IR.Inst.exec] at h
    rw [LLVM2Lean.IR.Opd.eval_loc rfl, pure_bind] at h
    have h := (Equiv.Ops.FConv.itofp_agree_iff PtrMap.empty fp {} rfl false false false 33 _ o s).1 h
    rcases h with h | h <;> revert h <;> decide

/-! ## bitcast -/

def eBc (p : BcPair) : exp dtyp := .OP_Conversion .CONV_Bitcast p.dfrom (eL x0) p.dto
def iBc (p : BcPair) : Inst := .cast .bitcast {} p.lfrom p.lto (.loc 0)

theorem bitcast_inst (p : BcPair) {v : dvalue} {w : Val} (hv : ValRel PtrMap.empty p.dfrom v w)
    (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    ResultRel.Strict PtrMap.empty p.dto (Equiv.Ops.FCast.bitcastE p.dfrom v p.dto)
      (runMG o (Inst.exec #[w] (iBc p) [] fp sl : MG H Val) s) := by
  obtain ⟨r, dt, hr, ht, hE1, -⟩ := instrF_sim (H := H) (m := {}) (e := eBc p) (i := iBc p) fp sl
    (env1 (BcPair.tyFrom p) hv) (FExpInstRel.bitcast (OpdRel.loc rfl)) rfl (by cases p <;> rfl)
  have hop : opValF (l1 v) (eBc p) = some (Equiv.Sim.VInstrFloat.bitcastV p.dfrom v p.dto) := rfl
  obtain rfl := Option.some.inj (hr.symm.trans hop)
  rw [← bitcastV_eq]
  have hdt : dt = p.dto := Equiv.Sim.Instr.TyRel.inj' ht (BcPair.tyTo p) rfl
  subst hdt
  exact hE1 trivial o s

def nanI : Integers.bit_int 64 := Integers.repr 64 0x7FF0000000000001
def ρI : Env := #[.int (64 : positive).toNat (.val (Equiv.Bridge.Int.toBV 64 nanI))]

/-- `bitcast i64 0x7FF0000000000001 to double`: the signalling NaN's payload is kept, at every
oracle. -/
theorem bitcast_i2f64_ex (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    runMG o (Inst.exec ρI (iBc .i2f64) [] fp sl : MG H Val) s
      = .ok (.int 64 (.val 0x7FF0000000000001#64)) := by
  have h := bitcast_inst (H := H) .i2f64 (ValRel.int 64 nanI) fp sl o s
  change ResultRel.Strict _ _ _ (runMG o (Inst.exec ρI _ [] fp sl) s) at h
  simp only [BcPair.dfrom, BcPair.dto] at h
  rw [Equiv.Ops.FCast.Proofs.i2f64] at h
  rw [ret_double h]; decide

/-- Mutation: a flipped payload bit (the quieted NaN). -/
example (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    runMG o (Inst.exec ρI (iBc .i2f64) [] fp sl : MG H Val) s
      ≠ .ok (.int 64 (.val 0x7FF8000000000001#64)) := by
  rw [bitcast_i2f64_ex]; decide

/-- `bitcast float 2.0 to i32` (`bitcast_le.ll`): `0x40000000`, at every oracle. -/
theorem bitcast_f2i32_ex (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    runMG o (Inst.exec #[.int 32 (.val (toBits32 (ofBits32 0x40000000#32)))] (iBc .f2i32) [] fp sl : MG H Val) s
      = .ok (.int 32 (.val 0x40000000#32)) := by
  have h := bitcast_inst (H := H) .f2i32 (ValRel.float (ofBits32 0x40000000#32)) fp sl o s
  simp only [BcPair.dfrom, BcPair.dto] at h
  rw [Equiv.Ops.FCast.Proofs.f2i32] at h
  rw [ret_int h, Equiv.Ops.FCast.Proofs.fb32_toBV]; decide

/-- Mutation: a flipped bit. -/
example (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    runMG o (Inst.exec #[.int 32 (.val (toBits32 (ofBits32 0x40000000#32)))] (iBc .f2i32) [] fp sl : MG H Val) s
      ≠ .ok (.int 32 (.val 0x40000001#32)) := by
  rw [bitcast_f2i32_ex]; decide

/-! ## `fcmp uno double NaN, 1.0` (`float/fcmp.ll`) -/

def eUno : exp dtyp := .OP_FCmp .FUno [] dtD (eL x0) (eL x1)
def iUno : Inst := .fcmp (cmpPred .FUno) (fcmpTr []) .double (.loc 0) (.loc 1)

/-- `true` at every oracle (E1). -/
theorem fcmp_uno_e1 (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    runMG o (Inst.exec #[vD 0x7FF8000000000000#64, vD 0x3FF0000000000000#64] iUno [] fp sl : MG H Val) s
      = .ok (.int 1 (.val 1#1)) := by
  obtain ⟨r, dt, hr, -, hE1, -⟩ := instrF_sim (H := H) (m := {}) (e := eUno) (i := iUno) fp sl
    (env2 (TyRel.fp _ _ rfl) (ValRel.double (ofBits64 0x7FF8000000000000#64))
      (ValRel.double (ofBits64 0x3FF0000000000000#64)))
    (FExpInstRel.fcmp (fm := []) (dbl := true) (by simp [FcmpOk]) (OpdRel.loc rfl) (OpdRel.loc rfl)) rfl rfl
  have hop : opValF (l2 (dD 0x7FF8000000000000#64) (dD 0x3FF0000000000000#64)) eUno
      = some (.raise_ret (.DVALUE_Base (.DVALUE_I 1 (Integers.one 1)))) := rfl
  obtain rfl := Option.some.inj (hr.symm.trans hop)
  exact (ret_int (hE1 ⟨rfl, rfl⟩ o s)).trans (by decide)

/-- Mutation: `fcmp ord`'s answer (`false`) is not the result. -/
example (fp : FpCfg) (sl : I2PSlice) (o : FVM.Orc) (s : LLVM2Lean.IR.StG H) :
    runMG o (Inst.exec #[vD 0x7FF8000000000000#64, vD 0x3FF0000000000000#64] iUno [] fp sl : MG H Val) s
      ≠ .ok (.int 1 (.val 0#1)) := by
  rw [fcmp_uno_e1]; decide

end Ex

end Equiv.Sim.InstrFloatEx
