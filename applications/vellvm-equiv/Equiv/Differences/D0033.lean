import Equiv.Bridge.Float
import Stdlib.PArith.BinPos
import Vellvm.Semantics.TopLevel
import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0033: `uitofp`/`sitofp` from an integer wider than 32 bits (`float`) or 64 bits (`double`) (DIFFERENCES.md)

Two forms.

**The operation.** Vellvm's conversion `convert_pure_base` (Vellvm/Semantics/Operations/Conversion.lean:117-155)
against LLVM2Lean's `FP.itofp` (LLVM2Lean/IR/Value/Float/Basic.lean:319-322), compared on the bits
(`Equiv.Bridge.Float.toBits32`/`toBits64`).
- `vellvm_uitofp_float`, `vellvm_uitofp_double`, `vellvm_sitofp_float`, `vellvm_sitofp_double`
  (by `rfl`): Vellvm converts `Integers.repr 32|64` of the integer, i.e. the integer reduced modulo
  2^32 or 2^64, and only then rounds.
- `characterisation_sample`: on 340 inputs (both operations, both formats, widths k-1, k, k+1,
  k+31, 128, 129; the boundaries 0, 1, ±2^(k-1), 2^(k-1)±1, 2^k-1, 2^k, 2^k+1, the extremes of the
  width, and 6 random values per width; k = 32 for `float`, 64 for `double`), checked in the kernel
  (`decide +kernel`), the two sides give the same bits **iff not** `disagrees`: the integer is
  outside the range Vellvm wraps to (`uitofp`: x ≥ 2^k; `sitofp`: x ∉ [-2^(k-1), 2^(k-1))).
  The same list is the measured sweep, where `vellvm -i` = Vellvm in Lean on all 340 programs.
  The statement for **all** x needs Flocq's `BofZ` against FVM's `IEEEFloat.ofInt .rne`: this is
  a sample, not the `∀ x` characterisation.

**The program** `differences/D-0033.ll`, with the target lines `ll_def` requires.
- LLVM2Lean's side is proved at the entry point `IR.runAt`, at `Orc.zero`: `ret 15`, all four
  conversions correctly rounded (`D0033_llvm2lean`), through the fuelled driver and
  `Exec.runAt_of_done`, evaluated in the kernel. The control (`D0033_llvm2lean_control`) uses
  integers inside the 32/64-bit range (`uitofp i33 4294967295`, `sitofp i64 -2147483648`,
  `uitofp i65 18446744073709551615`, `sitofp i65 -9223372036854775808`): `i32 15`, which
  Vellvm in Lean and `vellvm -i` also return on it.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0033` (`Equiv/Sim/Examples/D0033.lean`).
-/

namespace Equiv.Differences.D0033

section Op
open Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Operations.Conversion Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

/-- Vellvm's parameters, as `TopLevel.interpreter` uses them. -/
local instance : Vellvm.Semantics.Interfaces.Params.Params := @ParamsV IPZ IPZTheory

/-- Vellvm's `uitofp iw x to float`: the float of the integer reduced modulo 2^32. -/
theorem vellvm_uitofp_float (w : positive) (i : Integers.bit_int w) :
    convert_pure_base (Uitofp false) (DTYPE_I w) (DVALUE_I w i) (DTYPE_FP .FP_float) =
      EOU.raise_ret (DVALUE_Float
        (Floats.Float32.of_intu (Integers.repr 32 (Integers.unsigned w i)))) := by
  simp only [convert_pure_base, (Pos.eqb_eq w w).mpr rfl, ite_true]; rfl

/-- Vellvm's `uitofp iw x to double`: the double of the integer reduced modulo 2^64. -/
theorem vellvm_uitofp_double (w : positive) (i : Integers.bit_int w) :
    convert_pure_base (Uitofp false) (DTYPE_I w) (DVALUE_I w i) (DTYPE_FP .FP_double) =
      EOU.raise_ret (DVALUE_Double
        (Floats.Float.of_longu (Integers.repr 64 (Integers.unsigned w i)))) := by
  simp only [convert_pure_base, (Pos.eqb_eq w w).mpr rfl, ite_true]; rfl

/-- Vellvm's `sitofp iw x to float`: the float of the integer wrapped to a signed 32-bit integer. -/
theorem vellvm_sitofp_float (w : positive) (i : Integers.bit_int w) :
    convert_pure_base Sitofp (DTYPE_I w) (DVALUE_I w i) (DTYPE_FP .FP_float) =
      EOU.raise_ret (DVALUE_Float
        (Floats.Float32.of_int (Integers.repr 32 (Integers.signed w i)))) := by
  simp only [convert_pure_base, (Pos.eqb_eq w w).mpr rfl, ite_true]; rfl

/-- Vellvm's `sitofp iw x to double`: the double of the integer wrapped to a signed 64-bit integer. -/
theorem vellvm_sitofp_double (w : positive) (i : Integers.bit_int w) :
    convert_pure_base Sitofp (DTYPE_I w) (DVALUE_I w i) (DTYPE_FP .FP_double) =
      EOU.raise_ret (DVALUE_Double
        (Floats.Float.of_long (Integers.repr 64 (Integers.signed w i)))) := by
  simp only [convert_pure_base, (Pos.eqb_eq w w).mpr rfl, ite_true]; rfl

/-- Vellvm's result bits (`float`, or `double` if `dbl`) of `uitofp`/`sitofp` (`signed`) of the
`iw` integer `x`, or `none` if the conversion fails. -/
def vBits (signed dbl : Bool) (w : Nat) (x : Int) : Option Nat :=
  let p : positive := Pos.of_succ_nat (w - 1)
  let conv := if signed then Sitofp else Uitofp false
  let fp := if dbl then FP_double else FP_float
  match convert_pure_base conv (DTYPE_I p) (DVALUE_I p (Integers.repr p (Z.ofInt x))) (DTYPE_FP fp) with
  | EOU.raise_ret (DVALUE_Float f) => some (Equiv.Bridge.Float.toBits32 f).toNat
  | EOU.raise_ret (DVALUE_Double f) => some (Equiv.Bridge.Float.toBits64 f).toNat
  | _ => none

end Op

/-- LLVM2Lean's result bits of the same conversion (`FP.itofp`, rounded to nearest, ties to even). -/
def lBits (signed dbl : Bool) (w : Nat) (x : Int) : Nat :=
  (LLVM2Lean.IR.FP.itofp signed (if dbl then .double else .float) (BitVec.ofInt w x)).toNat

/-- The measured condition: the integer is outside the range of the 32-bit (`float`) or 64-bit
(`double`) integer Vellvm converts. -/
def disagrees (signed dbl : Bool) (x : Int) : Bool :=
  let k := if dbl then 64 else 32
  if signed then !(-(2:Int)^(k-1) ≤ x && x < 2^(k-1)) else decide (x ≥ 2^k)

/-- The sample (signed, double, width, value): the sweep's 340 inputs, in its order. -/
def sample : List (Bool × Bool × Nat × Int) := [
  (false, false, 31, 0),
  (false, false, 31, 1),
  (false, false, 31, 124576495),
  (false, false, 31, 222708024),
  (false, false, 31, 1069673014),
  (false, false, 31, 1097127993),
  (false, false, 31, 1539898300),
  (false, false, 31, 1999834075),
  (false, false, 31, 2147483647),
  (false, false, 32, 0),
  (false, false, 32, 1),
  (false, false, 32, 486215926),
  (false, false, 32, 930847394),
  (false, false, 32, 1059022248),
  (false, false, 32, 2147483647),
  (false, false, 32, 2147483648),
  (false, false, 32, 2147483649),
  (false, false, 32, 2335435112),
  (false, false, 32, 2465058629),
  (false, false, 32, 3869338171),
  (false, false, 32, 4294967295),
  (false, false, 33, 0),
  (false, false, 33, 1),
  (false, false, 33, 544169062),
  (false, false, 33, 1200367645),
  (false, false, 33, 2147483647),
  (false, false, 33, 2147483648),
  (false, false, 33, 2147483649),
  (false, false, 33, 3423720279),
  (false, false, 33, 3742654890),
  (false, false, 33, 4294967295),
  (false, false, 33, 4294967296),
  (false, false, 33, 4294967297),
  (false, false, 33, 6946905675),
  (false, false, 33, 7583733061),
  (false, false, 33, 8589934591),
  (false, false, 63, 0),
  (false, false, 63, 1),
  (false, false, 63, 2147483647),
  (false, false, 63, 2147483648),
  (false, false, 63, 2147483649),
  (false, false, 63, 4294967295),
  (false, false, 63, 4294967296),
  (false, false, 63, 4294967297),
  (false, false, 63, 3059511337525703479),
  (false, false, 63, 3071096560362593664),
  (false, false, 63, 3351195362259660331),
  (false, false, 63, 3631777322866960663),
  (false, false, 63, 3668860471095815154),
  (false, false, 63, 5785846489742829405),
  (false, false, 63, 9223372036854775807),
  (false, false, 128, 0),
  (false, false, 128, 1),
  (false, false, 128, 2147483647),
  (false, false, 128, 2147483648),
  (false, false, 128, 2147483649),
  (false, false, 128, 4294967295),
  (false, false, 128, 4294967296),
  (false, false, 128, 4294967297),
  (false, false, 128, 22466275459744379263994687640172304714),
  (false, false, 128, 112924230338951381946536460409136527460),
  (false, false, 128, 130404197764798583553573115182764311078),
  (false, false, 128, 268053454049765140341544500572079509817),
  (false, false, 128, 286257129478220525608397064991147967497),
  (false, false, 128, 320560903389388498784164292455837961023),
  (false, false, 128, 340282366920938463463374607431768211455),
  (false, false, 129, 0),
  (false, false, 129, 1),
  (false, false, 129, 2147483647),
  (false, false, 129, 2147483648),
  (false, false, 129, 2147483649),
  (false, false, 129, 4294967295),
  (false, false, 129, 4294967296),
  (false, false, 129, 4294967297),
  (false, false, 129, 36284516017237024612395974610357633886),
  (false, false, 129, 371613303237458035046354937453859059460),
  (false, false, 129, 425424029309856262715202236242920851199),
  (false, false, 129, 433531825229220228359977433734678894423),
  (false, false, 129, 455964599878971905312404047640634131996),
  (false, false, 129, 613074637494614267579256875259674199370),
  (false, false, 129, 680564733841876926926749214863536422911),
  (false, true, 63, 0),
  (false, true, 63, 1),
  (false, true, 63, 1644295090079554874),
  (false, true, 63, 2702565470021637111),
  (false, true, 63, 6243831048412074556),
  (false, true, 63, 6954436274804539729),
  (false, true, 63, 7448599996348708759),
  (false, true, 63, 9210873445530252213),
  (false, true, 63, 9223372036854775807),
  (false, true, 64, 0),
  (false, true, 64, 1),
  (false, true, 64, 4624456552954352016),
  (false, true, 64, 5048599141525015145),
  (false, true, 64, 6417336536584959630),
  (false, true, 64, 6665292644252982062),
  (false, true, 64, 8959310995748146128),
  (false, true, 64, 9223372036854775807),
  (false, true, 64, 9223372036854775808),
  (false, true, 64, 9223372036854775809),
  (false, true, 64, 12328098233373433399),
  (false, true, 64, 18446744073709551615),
  (false, true, 65, 0),
  (false, true, 65, 1),
  (false, true, 65, 3065343795729970188),
  (false, true, 65, 9223372036854775807),
  (false, true, 65, 9223372036854775808),
  (false, true, 65, 9223372036854775809),
  (false, true, 65, 18446744073709551615),
  (false, true, 65, 18446744073709551616),
  (false, true, 65, 18446744073709551617),
  (false, true, 65, 27250248495150807621),
  (false, true, 65, 31919386817137041044),
  (false, true, 65, 33724128524123569840),
  (false, true, 65, 35720848854541788296),
  (false, true, 65, 36091358746817665805),
  (false, true, 65, 36893488147419103231),
  (false, true, 95, 0),
  (false, true, 95, 1),
  (false, true, 95, 9223372036854775807),
  (false, true, 95, 9223372036854775808),
  (false, true, 95, 9223372036854775809),
  (false, true, 95, 18446744073709551615),
  (false, true, 95, 18446744073709551616),
  (false, true, 95, 18446744073709551617),
  (false, true, 95, 3316625944518962081238638856),
  (false, true, 95, 4289651230501560965069998308),
  (false, true, 95, 8780765086317718039323059878),
  (false, true, 95, 12678333407504546206630165645),
  (false, true, 95, 14303309241825448588720579382),
  (false, true, 95, 17353991295259474253895832183),
  (false, true, 95, 39614081257132168796771975167),
  (false, true, 128, 0),
  (false, true, 128, 1),
  (false, true, 128, 9223372036854775807),
  (false, true, 128, 9223372036854775808),
  (false, true, 128, 9223372036854775809),
  (false, true, 128, 18446744073709551615),
  (false, true, 128, 18446744073709551616),
  (false, true, 128, 18446744073709551617),
  (false, true, 128, 32266140298466439162473167479135299467),
  (false, true, 128, 158343649620933230553265802430805622663),
  (false, true, 128, 164241323506895590824834940019979184001),
  (false, true, 128, 307337019987003719087208652586217461979),
  (false, true, 128, 323985090665294731596150325021619473228),
  (false, true, 128, 328158333899612647562732156911015471883),
  (false, true, 128, 340282366920938463463374607431768211455),
  (false, true, 129, 0),
  (false, true, 129, 1),
  (false, true, 129, 9223372036854775807),
  (false, true, 129, 9223372036854775808),
  (false, true, 129, 9223372036854775809),
  (false, true, 129, 18446744073709551615),
  (false, true, 129, 18446744073709551616),
  (false, true, 129, 18446744073709551617),
  (false, true, 129, 48358375223993696993574890214345909431),
  (false, true, 129, 207099214975091291377241815460458789488),
  (false, true, 129, 225150730398511405553549110636798197335),
  (false, true, 129, 278528603639469275509161515743523544703),
  (false, true, 129, 468176918488939158140240162676883474612),
  (false, true, 129, 508181159122509634233151360034729546789),
  (false, true, 129, 680564733841876926926749214863536422911),
  (true, false, 31, -1073741824),
  (true, false, 31, -390724417),
  (true, false, 31, 0),
  (true, false, 31, 1),
  (true, false, 31, 42196572),
  (true, false, 31, 218195945),
  (true, false, 31, 557403152),
  (true, false, 31, 575059801),
  (true, false, 31, 986016146),
  (true, false, 31, 1073741823),
  (true, false, 32, -2147483648),
  (true, false, 32, -917412092),
  (true, false, 32, -362960316),
  (true, false, 32, -242804653),
  (true, false, 32, -99060385),
  (true, false, 32, -15867743),
  (true, false, 32, 0),
  (true, false, 32, 1),
  (true, false, 32, 2079951800),
  (true, false, 32, 2147483647),
  (true, false, 33, -4294967296),
  (true, false, 33, -3119058429),
  (true, false, 33, -3036099055),
  (true, false, 33, -2147483649),
  (true, false, 33, -2147483648),
  (true, false, 33, -937564293),
  (true, false, 33, 0),
  (true, false, 33, 1),
  (true, false, 33, 56707723),
  (true, false, 33, 2147483647),
  (true, false, 33, 2147483648),
  (true, false, 33, 2147483649),
  (true, false, 33, 3551101744),
  (true, false, 33, 4016881605),
  (true, false, 33, 4294967295),
  (true, false, 63, -4611686018427387904),
  (true, false, 63, -4313351258757858676),
  (true, false, 63, -3933529405088132442),
  (true, false, 63, -2286799593403745054),
  (true, false, 63, -2147483649),
  (true, false, 63, -2147483648),
  (true, false, 63, 0),
  (true, false, 63, 1),
  (true, false, 63, 2147483647),
  (true, false, 63, 2147483648),
  (true, false, 63, 2147483649),
  (true, false, 63, 4294967295),
  (true, false, 63, 4294967296),
  (true, false, 63, 4294967297),
  (true, false, 63, 659076685871949316),
  (true, false, 63, 4429410235960235494),
  (true, false, 63, 4468981264511034046),
  (true, false, 63, 4611686018427387903),
  (true, false, 128, -170141183460469231731687303715884105728),
  (true, false, 128, -157745066390197778291245544485084919162),
  (true, false, 128, -2147483649),
  (true, false, 128, -2147483648),
  (true, false, 128, 0),
  (true, false, 128, 1),
  (true, false, 128, 2147483647),
  (true, false, 128, 2147483648),
  (true, false, 128, 2147483649),
  (true, false, 128, 4294967295),
  (true, false, 128, 4294967296),
  (true, false, 128, 4294967297),
  (true, false, 128, 10163386526878930807570007747846145525),
  (true, false, 128, 15514252290186642275572675482531641088),
  (true, false, 128, 70788021581191973772731923267434709270),
  (true, false, 128, 104647400450806476840717259659162565877),
  (true, false, 128, 135737675350738329538916104334654977408),
  (true, false, 128, 170141183460469231731687303715884105727),
  (true, false, 129, -340282366920938463463374607431768211456),
  (true, false, 129, -323644966549017214828299974450404719960),
  (true, false, 129, -2147483649),
  (true, false, 129, -2147483648),
  (true, false, 129, 0),
  (true, false, 129, 1),
  (true, false, 129, 2147483647),
  (true, false, 129, 2147483648),
  (true, false, 129, 2147483649),
  (true, false, 129, 4294967295),
  (true, false, 129, 4294967296),
  (true, false, 129, 4294967297),
  (true, false, 129, 8695351837043578105959116926931918333),
  (true, false, 129, 22477107329738427534114040405126269406),
  (true, false, 129, 56299514467604278272678462870025013647),
  (true, false, 129, 265079189464114985550992824683858385742),
  (true, false, 129, 265668364382702951163629740892365346040),
  (true, false, 129, 340282366920938463463374607431768211455),
  (true, true, 63, -4611686018427387904),
  (true, true, 63, -3371549550006037014),
  (true, true, 63, -2561221352522099636),
  (true, true, 63, -2354607136562910527),
  (true, true, 63, -1234348255625300819),
  (true, true, 63, -1193761362454441871),
  (true, true, 63, 0),
  (true, true, 63, 1),
  (true, true, 63, 3467441915069327325),
  (true, true, 63, 4611686018427387903),
  (true, true, 64, -9223372036854775808),
  (true, true, 64, -9039478364344966218),
  (true, true, 64, -5291654977380028428),
  (true, true, 64, -194728007826940719),
  (true, true, 64, 0),
  (true, true, 64, 1),
  (true, true, 64, 3639473996378092127),
  (true, true, 64, 4529156578490921065),
  (true, true, 64, 7651614329695597582),
  (true, true, 64, 9223372036854775807),
  (true, true, 65, -18446744073709551616),
  (true, true, 65, -9223372036854775809),
  (true, true, 65, -9223372036854775808),
  (true, true, 65, -6993569634548634490),
  (true, true, 65, 0),
  (true, true, 65, 1),
  (true, true, 65, 4401118230712199495),
  (true, true, 65, 9223372036854775807),
  (true, true, 65, 9223372036854775808),
  (true, true, 65, 9223372036854775809),
  (true, true, 65, 9331176784048026056),
  (true, true, 65, 12082870960924455827),
  (true, true, 65, 13590692100467194198),
  (true, true, 65, 15928812019898316851),
  (true, true, 65, 18446744073709551615),
  (true, true, 95, -19807040628566084398385987584),
  (true, true, 95, -17472901392511486083756389995),
  (true, true, 95, -11284162515084653650080244358),
  (true, true, 95, -7859349592982909690019275839),
  (true, true, 95, -9223372036854775809),
  (true, true, 95, -9223372036854775808),
  (true, true, 95, 0),
  (true, true, 95, 1),
  (true, true, 95, 9223372036854775807),
  (true, true, 95, 9223372036854775808),
  (true, true, 95, 9223372036854775809),
  (true, true, 95, 18446744073709551615),
  (true, true, 95, 18446744073709551616),
  (true, true, 95, 18446744073709551617),
  (true, true, 95, 10665651248411179316719066879),
  (true, true, 95, 14208364168581102482587030907),
  (true, true, 95, 18259550544773874589053633489),
  (true, true, 95, 19807040628566084398385987583),
  (true, true, 128, -170141183460469231731687303715884105728),
  (true, true, 128, -90168414405494135656117419007420073665),
  (true, true, 128, -35556138354781555517643711485954593113),
  (true, true, 128, -9223372036854775809),
  (true, true, 128, -9223372036854775808),
  (true, true, 128, 0),
  (true, true, 128, 1),
  (true, true, 128, 9223372036854775807),
  (true, true, 128, 9223372036854775808),
  (true, true, 128, 9223372036854775809),
  (true, true, 128, 18446744073709551615),
  (true, true, 128, 18446744073709551616),
  (true, true, 128, 18446744073709551617),
  (true, true, 128, 56167944914254858506681590646914050791),
  (true, true, 128, 69868523222630822525663461276591905837),
  (true, true, 128, 84937045311772563840178904492838577271),
  (true, true, 128, 119635159773366099266132623690177678546),
  (true, true, 128, 170141183460469231731687303715884105727),
  (true, true, 129, -340282366920938463463374607431768211456),
  (true, true, 129, -276873558430728451004908821994961311475),
  (true, true, 129, -260258911265834098130495421628350456836),
  (true, true, 129, -221687973263147867906495134490429338657),
  (true, true, 129, -61786464552968286984472901401057785173),
  (true, true, 129, -9223372036854775809),
  (true, true, 129, -9223372036854775808),
  (true, true, 129, 0),
  (true, true, 129, 1),
  (true, true, 129, 9223372036854775807),
  (true, true, 129, 9223372036854775808),
  (true, true, 129, 9223372036854775809),
  (true, true, 129, 18446744073709551615),
  (true, true, 129, 18446744073709551616),
  (true, true, 129, 18446744073709551617),
  (true, true, 129, 109999159962781004407920538099771590760),
  (true, true, 129, 295728243223125879031500169235460975022),
  (true, true, 129, 340282366920938463463374607431768211455)
]

/-- The sample covers both outcomes: 169 inputs meet `disagrees`, 171 do not. -/
theorem sample_counts :
    (sample.filter fun (s, d, _, x) => disagrees s d x).length = 169 ∧ sample.length = 340 := by
  decide +kernel

/-- **The characterisation, on the sample**: Vellvm and LLVM2Lean give the same bits iff not
`disagrees`. Checked in the kernel on each of the 340 inputs. -/
theorem characterisation_sample :
    ∀ c ∈ sample, (vBits c.1 c.2.1 c.2.2.1 c.2.2.2 = some (lBits c.1 c.2.1 c.2.2.1 c.2.2.2)) ↔
      disagrees c.1 c.2.1 c.2.2.2 = false := by
  have h : sample.all (fun (s, d, w, x) =>
      (vBits s d w x == some (lBits s d w x)) == !disagrees s d x) = true := by decide +kernel
  intro c hc
  have := List.all_eq_true.mp h c hc
  obtain ⟨s, d, w, x⟩ := c
  simp only [beq_iff_eq] at this
  cases hd : disagrees s d x <;> simp_all

/-- The `w`-bit integer range of the operand: `[-2^(w-1), 2^(w-1))` if `signed`, else `[0, 2^w)`. -/
def InRange (signed : Bool) (w : Nat) (x : Int) : Prop :=
  if signed then -(2:Int)^(w-1) ≤ x ∧ x < 2^(w-1) else 0 ≤ x ∧ x < 2^w

/-- **The characterisation for every input** (the statement only; not proved here). For each width
`w ≥ 1` and each `w`-bit operand `x`, Vellvm and LLVM2Lean give the same bits iff not `disagrees`.
`characterisation_sample` checks it on the 340 sample inputs; the proof for all `x` is not given
here (sketch: outside the 32/64-bit range, the wrapped value and `x` lie on opposite sides
of `2^k`, or `±2^(k-1)`, and rounding is monotone). -/
def ItofpAgreeIff : Prop :=
  ∀ (signed dbl : Bool) (w : Nat) (x : Int), 1 ≤ w → InRange signed w x →
    (vBits signed dbl w x = some (lBits signed dbl w x) ↔ disagrees signed dbl x = false)

/-- The D-0033 values: `uitofp i33 4294967297 to float` is 1.0 in Vellvm, 2^32 in LLVM2Lean. -/
theorem u33_values : vBits false false 33 4294967297 = some 0x3f800000 ∧
    lBits false false 33 4294967297 = 0x4f800000 := by decide +kernel

open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %a = uitofp i33 4294967297 to float
  %ab = bitcast float %a to i32
  %ac = icmp eq i32 %ab, 1333788672
  %a1 = zext i1 %ac to i32
  %b = sitofp i64 -4294967297 to float
  %bb = bitcast float %b to i32
  %bc = icmp eq i32 %bb, -813694976
  %b1 = zext i1 %bc to i32
  %b2 = shl i32 %b1, 1
  %c = uitofp i65 18446744073709551617 to double
  %cb = bitcast double %c to i64
  %cc = icmp eq i64 %cb, 4895412794951729152
  %c1 = zext i1 %cc to i32
  %c2 = shl i32 %c1, 2
  %d = sitofp i65 -18446744073709551615 to double
  %db = bitcast double %d to i64
  %dc = icmp eq i64 %db, -4327959241903046656
  %d1 = zext i1 %dc to i32
  %d2 = shl i32 %d1, 3
  %r1 = or i32 %a1, %b2
  %r2 = or i32 %r1, %c2
  %r = or i32 %r2, %d2
  ret i32 %r
}
"

-- The control: the same program with integers inside the 32/64-bit range.
ll_def progControl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %a = uitofp i33 4294967295 to float
  %ab = bitcast float %a to i32
  %ac = icmp eq i32 %ab, 1333788672
  %a1 = zext i1 %ac to i32
  %b = sitofp i64 -2147483648 to float
  %bb = bitcast float %b to i32
  %bc = icmp eq i32 %bb, -822083584
  %b1 = zext i1 %bc to i32
  %b2 = shl i32 %b1, 1
  %c = uitofp i65 18446744073709551615 to double
  %cb = bitcast double %c to i64
  %cc = icmp eq i64 %cb, 4895412794951729152
  %c1 = zext i1 %cc to i32
  %c2 = shl i32 %c1, 2
  %d = sitofp i65 -9223372036854775808 to double
  %db = bitcast double %d to i64
  %dc = icmp eq i64 %db, -4332462841530417152
  %d1 = zext i1 %dc to i32
  %d2 = shl i32 %d1, 3
  %r1 = or i32 %a1, %b2
  %r2 = or i32 %r1, %c2
  %r = or i32 %r2, %d2
  ret i32 %r
}
"

/-- `@main` is the only function, 0. -/
abbrev mainFn : FnId := 0

/-- The returned value of a finished run of the fuelled driver, if it returned. -/
def retOf : Exec.Halt Event MCfg MEnd × Unit → Option Val
  | (.done _ (.ok (.ret v), _), _) => some v
  | _ => none

/-- Whether a finished run of the fuelled driver ended in UB. -/
def isUB : Exec.Halt Event MCfg MEnd × Unit → Bool
  | (.done _ (.error (.ub _), _), _) => true
  | _ => false

theorem retOf_some {r : Exec.Halt Event MCfg MEnd × Unit} {v : Val} (h : retOf r = some v) :
    ∃ out s, r = (.done out (.ok (.ret v), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok rr =>
      cases rr with
      | ret w => simp only [retOf, Option.some.injEq] at h; subst h; exact ⟨out, s, rfl⟩
      | _ => simp [retOf] at h
    | error _ => simp [retOf] at h
  | _ => simp [retOf] at h

theorem isUB_true {r : Exec.Halt Event MCfg MEnd × Unit} (h : isUB r = true) :
    ∃ out why s, r = (.done out (.error (.ub why), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok _ => simp [isUB] at h
    | error o =>
      cases o with
      | ub why => exact ⟨out, why, s, rfl⟩
      | _ => simp [isUB] at h
  | _ => simp [isUB] at h

set_option maxRecDepth 100000

/-- The run of `prog`, evaluated in the kernel. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 15)) := by decide +kernel

/-- The run of `progControl`, evaluated in the kernel. -/
theorem progControl_run : retOf (Exec.run {} progControl (Exec.callSetup progControl mainFn [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 15)) := by decide +kernel

/-- **LLVM2Lean**: the program returns `i32 15` at the entry point (all four conversions correctly
rounded); Vellvm returns `i32 0` (executable evidence). -/
theorem D0033_llvm2lean :
    ∃ evs s, runAt {} prog mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 15))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- **LLVM2Lean**, the control: with integers inside the 32/64-bit range the program returns
`i32 15`, Vellvm's value. -/
theorem D0033_llvm2lean_control :
    ∃ evs s, runAt {} progControl mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 15))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progControl_run
  exact ⟨out.toList, s,
    Exec.runAt_of_done {} progControl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0033
