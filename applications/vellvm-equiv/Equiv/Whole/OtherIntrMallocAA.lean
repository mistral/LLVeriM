import Equiv.Whole.OtherIntrStepF6
import Equiv.Whole.HeapF6Reloc
import Equiv.Whole.F6OracleAAMalloc
import Equiv.Whole.AAStmtProvisional
import Equiv.Whole.AASinkExamples

/-!
# The `malloc` arm at the relocation route

`OtherIntrF6.MallocArm6` at the relocating
request map `Rq6AA`, the relocated address agreement `AdAA R relocK` and an excluded set `Bx` that
contains `BadPlaceAA` (in particular `AAStmtProvisional.Bad6AA`).

The proof is `mallocArm6`'s with three substitutions, and it splits on `c % 16 = 8`, where `c` is
Vellvm's address `RunHypF3.nextAddr σ 8` at the head, inside `RelF6.Reloc.mallocCall_sim6AA`
(HeapF6Reloc):

* the oracle's answers `hok`/`hans` are `F6OracleAAMalloc.mallocAns_AA_if` in place
  of `Rq6`'s: the placement answer is `c + relocK` on the relocated branch (`c % 16 = 8`), `c` on
  the other;
* the placement premise `hplace` is `F6OracleAAMalloc.mallocOk_AA_call` from `¬ BadPlaceAA` in place
  of `¬ Bad6`'s `PlaceOk`: `RelocOk` on the relocated branch, `PlaceOk` at `mallocAlignL` on the other;
* `PlaceInvR R` (the `hP` of `mallocCall_sim6AA`) is `RelF6.AdAA.placeInvR` of `MemF6`'s `addr` and
  `place`; the extra conjunct `PlaceInvR R μ' s'.mem` of `mallocCall_sim6AA`'s side condition is
  dropped by `codeSim6L_side_mono`.

The call-shape decoding, Vellvm's step and the oracle hand-off are `OtherIntrF6.mallocHead6_decode`.

## Named hypotheses (each one's discharger)

| hypothesis | statement | discharged by |
|------------|-----------|---------------|
| `hC`, `hp` | `CorrWith ws (lower p) m`, `InF6 p` | `StepParts6`'s context, as for `mallocArm6` |
| `hprov` | `ProvGe2 p F` | `ProvGe2F6.provGe2_reach6` (premise-free), as for `mallocArm6` |
| `hBx` | `∀ x, ¬ Bx x → ¬ BadPlaceAA F x` | `Bx := Bad6AA (lower p) F`: `mallocArm6Bad6AA` (its second disjunct) |
| `hRc` | at a `Reach6` `malloc` head, `R` holds at Vellvm's next provenance iff `c % 16 = 8` | at the assembly, from `relocAid_of_relocSet` / `relocAid_of_liveF6` |

`hRc` is the definition of the relocated set at a fresh block: `R` is the set of relocated
allocation ids, and a block is relocated exactly when Vellvm's address is `8 mod 16`. It reads
Vellvm's state only. `heap_gap_hRc` shows its biconditional at the two reached heads of heap_gap.ll (not `RelocTest heap_gapP F R` itself, which quantifies over every reached `malloc` head); `mut_hRc_empty` shows that it fails
at `R := ∅`.

The `free` arm at `AdAA`/`Bad6AA` (`FreeHeadArm6`) is the `AdCarry` interface's.
`otherIntrStep6AA` takes it as the hypothesis `hFree`, and it assembles the class step through
`OtherIntrF6.otherIntrStep6_of_arms`.

## Rule 6 (heap_gap.ll, `F6Mutations`)

heap_gap.ll's entry block is `%p = malloc(i64 8)`, `%q = malloc(i64 8)`. Vellvm's two addresses
are `c` and `c + 8` (`nk8_after`), so exactly one of the two heads is relocated (`8 mod 16`) and the
other is `0 mod 16`. Both branches of the split are therefore reached on one program:

* `heap_gap_both_branches`: a reached `malloc(8)` head with `c % 16 = 8` and one with
  `c % 16 = 0`. At each, `¬ BadPlaceAA` holds (`F6OracleAA.notBadPlaceAA_malloc8`), so this module's
  `hplace` instance holds: `RelocOk` at the first and `PlaceOk` at the second (conjuncts of
  `RelocHead`/`PlainHead`). `Rq6AA` answers `c + relocK` at the first and `c` at the second (their last
  conjuncts), and `hRc`'s biconditional holds at both heads at `R := (· = np8 y)` for the relocated
  head `y` (`heap_gap_hRc`; at these two heads only, not `RelocTest` over every reached head).
* Mutations:
  - `mut_hRc_empty`: at `R := ∅`, `hRc` fails at the relocated head (no block is relocated, but
    the address is `8 mod 16`).
  - `mut_placeOk_reloc`: the default route's premise `PlaceOk … mallocAlignL c` fails at the
    relocated head (`c` is not 16-aligned). So the default arm `mallocArm6` does not apply there,
    and the split is needed.
  - `mut_rq6_reloc`: at the relocated head, `Rq6`'s placement answer is `c` and `Rq6AA`'s is
    `c + relocK`, so `OracleFrom6 … Rq6` and `OracleFrom6 … Rq6AA` differ there.

Axioms: every declaration here uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Vellvm.Semantics.Handlers.Local
open Equiv.Bridge (MemMap VState)
open Equiv.Whole.ProvGe2Defs (ProvGe2)
open Equiv.Corr (CorrP CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt FTab)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6 AdAA)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6 RunHypF6)
open Equiv.Whole.F6OracleAA (BadPlaceAA Rq6AA mallocAnsAA)
open Equiv.Whole.RelF6.Reloc (relocK relocK_eq RelocOk PlaceInvR)
open Equiv.Whole.WalkStepF6 (OtherIntrStep6)
open Equiv.Whole.OtherIntrF6 (MallocArm6 FreeHeadArm6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.OtherIntrMallocAA

/-! ## `CodeSim6L` is monotone in its side condition -/

section Block
variable [Who]

/-- **`CodeSim6L` is monotone in `Side`**: how `mallocCall_sim6AA`'s side condition
(`LibSide6 ∧ PlaceInvR R`) is weakened to `LibStep6`'s `LibSide6`. -/
theorem codeSim6L_side_mono {k : Nat} {Side Side' : MemMap → local_env → Env → VState → St → Prop}
    (hSS : ∀ μ' l' ρ' σ' s', Side μ' l' ρ' σ' s' → Side' μ' l' ρ' σ' s')
    {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {μ : MemMap} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    {pre : code dtyp} {isp : List Inst} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (h : WalkLibF6.CodeSim6L k Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp wild Ad) :
    WalkLibF6.CodeSim6L k Side' cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp wild Ad := by
  rcases h with ⟨μ', l', ρ', σ', s', hok, htk, hS⟩ | hub
  · exact .inl ⟨μ', l', ρ', σ', s', hok, htk, hSS _ _ _ _ _ hS⟩
  · exact .inr hub

end Block

/-! ## The `malloc` arm at `Rq6AA` / `AdAA` -/

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The relocation test at a fresh block** (the named hypothesis `hRc`): at every reached
`malloc` head, the relocated set `R` contains Vellvm's next allocation id exactly when Vellvm's
address there is `8 mod 16`. -/
def RelocTest (R : N → Prop) : Prop :=
  ∀ x : VPos, Reach6 p F x → (GlueF4.headMalloc x).isSome = true →
    (R (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) ↔
      Equiv.Whole.RunHypF3.nextAddr x.st.1 8 % 16 = 8)

/-- **The `malloc` arm at the relocation route**: `MallocArm6` at `Rq6AA`, `AdAA R relocK` and
any `Bx` that excludes `BadPlaceAA`, for any `wild`. Proof: `mallocArm6`'s, with `hok`/`hans` from
`mallocAns_AA_if`, `hplace` from `mallocOk_AA_call` and the call lemma `mallocCall_sim6AA`, which
splits on `c % 16 = 8`. -/
theorem mallocArm6AA (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hprov : ProvGe2 p F) {wild : Bool} {R : N → Prop} {Bx : VPos → Prop}
    (hBx : ∀ x, ¬ Bx x → ¬ BadPlaceAA F x) (hRc : RelocTest p F R) :
    MallocArm6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA R relocK) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL n
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMLG hCG hT hst hcode hnc
    hli hPi
  letI : Who := Who.main
  rw [hPi, Option.some.injEq] at hli
  subst hli
  obtain ⟨y, t, sz, nn, anns, pa, cc, rfl, rfl, rfl, h64, -, hIm, hw, hcall, hN, hdc, hdeclM, hrep,
    hthr, ⟨x', hstep⟩, -⟩ :=
    OtherIntrF6.mallocHead6_decode p ws m F genv o hC hp hH hb hvb hsc hcodeV hins hI hT hst hcode hPi
  have hhm : (GlueF4.headMalloc x).isSome = true := by
    unfold GlueF4.headMalloc; rw [hcode]
    simp [Equiv.Sim.MallocSim4.isMallocExp_malloc]
  have hRq : Rq6AA x = [.base .free, .place (mallocAnsAA (Equiv.Whole.RunHypF3.nextAddr x.st.1
      GlueF4.mallocAlign.toNat))] := F6OracleAAMalloc.rq6AA_malloc hhm
  obtain ⟨hok, hans⟩ := F6OracleAAMalloc.mallocAns_AA_if hT hstep rfl hhm
  rw [hst] at hans
  have hL0 := FreeSiteF6.localsLive6_of_liveF6W hinv.1
  rw [hst] at hL0
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hok0 := F6OracleAAMalloc.mallocOk_AA_call (hBx x hB) hcode
  rw [hst] at hok0
  have hun : (Vellvm.Numeric.Integers.unsigned sz (Vellvm.Numeric.Integers.repr sz
      (Vellvm.Semantics.Attributes.denote_int_syntax nn))).toInt = Equiv.Corr.litInt nn % 2 ^ 64 := by
    rw [Equiv.Bridge.Int.unsigned_repr_toInt]
    simp only [Equiv.Corr.litInt]
    simp only [Vellvm.Semantics.Attributes.denote_int_syntax, h64]
  rw [hun] at hok0
  have hplace : ∀ x' dt' fname t' n' anns'' pa', IId y = .IId x' →
      INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), EXP_Integer nn), pa)] anns [] =
        INSTR_Call (dt', .EXP_Ident (.ID_Global (.Name fname))) [((t', .EXP_Integer n'), pa')] anns'' [] →
      if Equiv.Whole.RunHypF3.nextAddr st.1 8 % 16 = 8 then
        RelocOk st.1 (Equiv.Corr.litInt n' % 2 ^ 64).toNat (Equiv.Whole.RunHypF3.nextAddr st.1 8)
      else F6.PlaceOk st.1 (Equiv.Corr.litInt n' % 2 ^ 64).toNat F6.mallocAlignL
        (Equiv.Whole.RunHypF3.nextAddr st.1 8) := by
    intro x' dt' fname t' n' anns'' pa' _ heq
    simp only [instr.INSTR_Call.injEq, Prod.mk.injEq, List.cons.injEq] at heq
    obtain ⟨-, ⟨⟨⟨-, heq⟩, -⟩, -⟩, -⟩ := heq
    injection heq with heq
    subst heq
    exact hok0
  have hRc0 := hRc x hR hhm
  rw [hst] at hRc0
  have hna := OtherIntrF6.not_argvAid_of_provGe2 hprov hR
  rw [hst] at hna
  have hP : PlaceInvR R μ s.mem := RelF6.AdAA.placeInvR hMF.addr hMF.place
  rw [hRq]
  exact codeSim6L_side_mono (fun _ _ _ _ _ h => And.left h)
    (RelF6.Reloc.mallocCall_sim6AA {} cl.f cl.fn lb o genv (RelF4.gsF4 m) hE hIm hPi hN hw hL0 hMF hP
      hfr (RelF4.padOf_padF4 hPd) hAc.1.1 hdc hrep hthr hcall hdeclM hok hplace hRc0 hna hans)

/-- **The `malloc` arm at `Bad6AA`** (`AAStmtProvisional`'s excluded set): `mallocArm6AA` with
`hBx` from `Bad6AA`'s `BadPlaceAA` disjunct. -/
theorem mallocArm6Bad6AA (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hprov : ProvGe2 p F) {wild : Bool} {R : N → Prop} (hRc : RelocTest p F R) :
    MallocArm6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA R relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) :=
  mallocArm6AA p ws m F genv o hC hp hprov (fun _ h hb => h (.inr (.inl hb))) hRc

/-- **The other-intrinsic class at the relocation route** (`OtherIntrStep6` at `Rq6AA`, `AdAA`,
`Bad6AA`): `otherIntrStep6_of_arms` with `mallocArm6Bad6AA`. The `free` arm `hFree` at
`AdAA`/`Bad6AA` is a hypothesis here. -/
theorem otherIntrStep6AA (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    (hprov : ProvGe2 p F) {wild : Bool} {R : N → Prop} (hRc : RelocTest p F R)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hFree : FreeHeadArm6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA R relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F)) :
    OtherIntrStep6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA R relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) :=
  OtherIntrF6.otherIntrStep6_of_arms p ws m F genv o hc hC hp hrun hMPS
    (mallocArm6Bad6AA p ws m F genv o hC hp hprov hRc) hFree

end

/-! ## Rule 6 on heap_gap.ll: both branches of the split, reached -/

section Examples

open Equiv.Whole.F6Mutations (pId qId mallocI8 nk8 np8 malloc8St malloc8_step logAfter_malloc8
  nk8_after hg_facts modF4_hg reach6_main0_entry hgDf hgB0 c8 dv8 atom_c8)
open Equiv.Whole.F6Corpus (heap_gapP heap_gapM lower_heap_gap heap_gapV)
open Equiv.Whole.RunHypF3 (EvalTo nextAddr)
open Equiv.Whole.GlueF4 (headMalloc mallocAlign)

/-- No live Vellvm byte at or above the next key: `[c, c + n)` is free at `c = nk8`. -/
theorem not_live_nk8 (st : FusedS) (j : Nat) :
    ¬ F6.VLiveAt st.1 (Z.ofInt ((nk8 st).toInt + j)) := by
  intro hl
  have hk : read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt ((nk8 st).toInt + j)) ≠ none := by
    intro hn; unfold F6.VLiveAt F6.vmem at hl; rw [hn] at hl; exact absurd hl (by simp)
  have h1 : (Z.ofInt ((nk8 st).toInt + j)).toInt < (nk8 st).toInt :=
    Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV st.1) 8 _ hk
  rw [Z.toInt_ofInt] at h1
  omega

/-- **The relocated branch's `hplace`** at a `malloc(8)` head with `c ≡ 8 mod 16` below the
capacity bound: `RelocOk` at size 8. -/
theorem relocOk_nk8 (st : FusedS) (hrel : (nk8 st).toInt % 16 = 8)
    (hcap : (nk8 st).toInt.toNat + 8 < 2 ^ 47 - relocK) : RelocOk st.1 8 (nk8 st).toInt :=
  ⟨Int.le_of_lt (Equiv.Sim.VMainF1.next_key_pos _ _), hrel, fun j _ => not_live_nk8 st j, hcap⟩

/-- **The other branch's `hplace`** at a `malloc(8)` head with `c ≡ 0 mod 16` below `argvLow`:
`PlaceOk` at size 8 and `mallocAlignL`. -/
theorem placeOk_nk8 (st : FusedS) (h16 : (nk8 st).toInt % 16 = 0)
    (hlow : (nk8 st).toInt.toNat + 8 < F6.argvLow) :
    F6.PlaceOk st.1 8 F6.mallocAlignL (nk8 st).toInt := by
  have h0 : 0 < (nk8 st).toInt := Equiv.Sim.VMainF1.next_key_pos _ _
  have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := rfl
  have hal : F6.mallocAlignL = 16 := rfl
  have hA : F6.argvLow = 2 ^ 46 := rfl
  rw [hA] at hlow
  refine ⟨Int.le_of_lt h0, ⟨by omega, by rw [hal]; omega, by rw [htop]; omega⟩,
    fun j _ => not_live_nk8 st j, by rw [hA]; omega, by omega⟩

/-- `¬ BadPlaceAA` at a `malloc(8)` head on the non-relocated branch, from `PlaceOk` (the companion
of `F6OracleAA.notBadPlaceAA_malloc8`, which is the relocated branch). -/
theorem notBadPlaceAA_malloc8_plain (F : FTab) (y : VPos) (i : raw_id) (mi : List (metadata dtyp))
    (ci : code dtyp) (hyc : y.top.code = mallocI8 i mi :: ci) (h16 : (nk8 y.st).toInt % 16 = 0)
    (hP : F6.PlaceOk y.st.1 8 F6.mallocAlignL (nk8 y.st).toInt) : ¬ BadPlaceAA F y := by
  rintro (⟨id, t, anns, md, c, n, tl, al, hc, -⟩ | ⟨t, e, v, vb, hm, hev, hvb, hif⟩)
  · rw [hyc] at hc; simp at hc
  · have hm8 : headMalloc y = some (DTYPE_Base (DTYPE_I 64), c8) := by
      simp only [GlueF4.headMalloc, hyc]; rw [if_pos (by decide +kernel)]
    rw [hm8] at hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    have hev8 : EvalTo F (some (DTYPE_Base (DTYPE_I 64))) c8 y.st dv8 :=
      fun r _ k => Equiv.Sim.VInstr.VRun_atom r _ _ k _ _ (atom_c8 _)
    obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev8
    have hvb' : vb = DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
        (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))) := by
      simp only [dv8, dvalue_to_dvalue_base] at hvb
      cases hvb; rfl
    subst hvb'
    have e : nextAddr y.st.1 mallocAlign.toNat = (nk8 y.st).toInt := rfl
    rw [e, if_neg (by omega)] at hif
    have hn : (Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
        (Vellvm.Semantics.Attributes.denote_int_syntax
          (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))))))).toNat = 8 := by
      with_unfolding_all decide
    rw [hn] at hif
    exact hif hP

/-- **The relocated branch at a reached head** (`c ≡ 8 mod 16`): a reached `malloc(8)` head, not
`BadPlaceAA`, with `hplace`'s `RelocOk`, and `Rq6AA`'s placement answer `c + relocK`. -/
def RelocHead (p : Equiv.Fragment.Prog) (F : FTab) (y : VPos) : Prop :=
  Reach6 p F y ∧ (∃ i mi ci, y.top.code = mallocI8 i mi :: ci) ∧ (nk8 y.st).toInt % 16 = 8 ∧
    ¬ BadPlaceAA F y ∧ RelocOk y.st.1 8 (nk8 y.st).toInt ∧
    Rq6AA y = [.base .free, .place ((nk8 y.st).toInt.toNat + relocK)]

/-- **The other branch at a reached head** (`c ≡ 0 mod 16`): a reached `malloc(8)` head, not
`BadPlaceAA`, with `hplace`'s `PlaceOk`, and `Rq6AA`'s placement answer `c`. -/
def PlainHead (p : Equiv.Fragment.Prog) (F : FTab) (z : VPos) : Prop :=
  Reach6 p F z ∧ (∃ i mi ci, z.top.code = mallocI8 i mi :: ci) ∧ (nk8 z.st).toInt % 16 = 0 ∧
    ¬ BadPlaceAA F z ∧ F6.PlaceOk z.st.1 8 F6.mallocAlignL (nk8 z.st).toInt ∧
    Rq6AA z = [.base .free, .place (nk8 z.st).toInt.toNat]

theorem relocHead_of {p : Equiv.Fragment.Prog} {F : FTab} {y : VPos} {i : raw_id}
    {mi : List (metadata dtyp)} {ci : code dtyp} (hRy : Reach6 p F y)
    (hyc : y.top.code = mallocI8 i mi :: ci) (hrel : (nk8 y.st).toInt % 16 = 8)
    (hcap : (nk8 y.st).toInt.toNat + 8 < 2 ^ 47 - relocK) : RelocHead p F y := by
  refine ⟨hRy, ⟨i, mi, ci, hyc⟩, hrel,
    F6OracleAA.notBadPlaceAA_malloc8 F y i mi ci hyc hrel hcap, relocOk_nk8 y.st hrel hcap, ?_⟩
  rw [F6OracleAA.rq6AA_malloc8 y i mi ci hyc]
  unfold mallocAnsAA; rw [if_pos hrel]

theorem plainHead_of {p : Equiv.Fragment.Prog} {F : FTab} {z : VPos} {i : raw_id}
    {mi : List (metadata dtyp)} {ci : code dtyp} (hRz : Reach6 p F z)
    (hzc : z.top.code = mallocI8 i mi :: ci) (h16 : (nk8 z.st).toInt % 16 = 0)
    (hlow : (nk8 z.st).toInt.toNat + 8 < F6.argvLow) : PlainHead p F z := by
  have hP := placeOk_nk8 z.st h16 hlow
  refine ⟨hRz, ⟨i, mi, ci, hzc⟩, h16, notBadPlaceAA_malloc8_plain F z i mi ci hzc h16 hP, hP, ?_⟩
  rw [F6OracleAA.rq6AA_malloc8 z i mi ci hzc]
  unfold mallocAnsAA; rw [if_neg (by omega)]

set_option maxRecDepth 100000 in
/-- **Instance (rule 6): both branches of the split, reached on heap_gap.ll.** Its two
`malloc(8)` heads are at Vellvm addresses `c` and `c + 8` (`nk8_after`), so one is relocated
(`RelocHead`: `RelocOk`, answer `c + relocK`) and the other is not (`PlainHead`: `PlaceOk`, answer
`c`), and the two heads allocate different ids (`AASinkExamples.np8_malloc8`). -/
theorem heap_gap_both_branches :
    ∃ F y z, RelocHead heap_gapP F y ∧ PlainHead heap_gapP F z ∧ np8 y.st ≠ np8 z.st := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, c, hcode, hm1⟩ := hg_facts
  obtain ⟨F, x, hR, hx, -, -, hK, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c := by rw [hx, hcode]
  have hd : (8 : Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  have hlb : Equiv.Ops.MemInvInitF4.lowBound (Equiv.Corr.lower heap_gapP) < 2 ^ 20 := by
    rw [lower_heap_gap]; decide +kernel
  have hnk := (Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 8).2
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  have hnk' : (nk8 x.st).toInt ≤ (Equiv.Ops.MemInvInitF4.lowBound (Equiv.Corr.lower heap_gapP) + 13 : Nat) + 8 :=
    hnk
  have hk := relocK_eq
  have hA : F6.argvLow = 2 ^ 46 := rfl
  have h0 : 0 ≤ (nk8 x.st).toInt := Int.le_of_lt (Equiv.Sim.VMainF1.next_key_pos _ _)
  have r1 : Equiv.Whole.RunHypF3.RunsTo F _ x.st () (malloc8St x.st pId) :=
    malloc8_step F pId m1 hm1 x.top.va x.st
  have st1 : VStep6 (Equiv.Corr.lower heap_gapP) F x ⟨{ x.top with code := mallocI8 qId m2 :: c },
      x.callers, malloc8St x.st pId, _⟩ :=
    ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ _ x.callers x.st _ x.log _ (string% "malloc") hxc rfl r1
      (logAfter_malloc8 F pId m1 x.st _ x.log (nk8 x.st) (np8 x.st)
        (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)),
      GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩
  have hR1 := Equiv.Whole.F6Mutations.Reach6.steps hR (.step st1 (.refl _))
  have ha := nk8_after x.st pId
  have hne := Equiv.Whole.AASinkExamples.np8_malloc8 x.st pId
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · refine ⟨F, _, x, relocHead_of hR1 (i := qId) (mi := m2) (ci := c) rfl ?_ ?_,
      plainHead_of hR hxc (by omega) (by rw [hA]; omega), hne⟩
    · show (nk8 (malloc8St x.st pId)).toInt % 16 = 8
      rw [ha]; omega
    · show (nk8 (malloc8St x.st pId)).toInt.toNat + 8 < 2 ^ 47 - relocK
      rw [ha]; omega
  · refine ⟨F, x, _, relocHead_of hR hxc (by omega) (by omega),
      plainHead_of hR1 (i := qId) (mi := m2) (ci := c) rfl ?_ ?_, Ne.symm hne⟩
    · show (nk8 (malloc8St x.st pId)).toInt % 16 = 0
      rw [ha]; omega
    · show (nk8 (malloc8St x.st pId)).toInt.toNat + 8 < F6.argvLow
      rw [ha, hA]; omega

/-- **`hRc`'s biconditional on heap_gap.ll** at `R := (· = np8 y.st)`, the relocated head's fresh
id: at its two reached heads (not `RelocTest` over every reached `malloc` head), `R` holds at Vellvm's next id exactly when Vellvm's address is `8 mod 16`
(`nextAddr σ 8` is `nk8` by `rfl`). -/
theorem heap_gap_hRc : ∃ F y z, RelocHead heap_gapP F y ∧ PlainHead heap_gapP F z ∧
    ((np8 y.st = np8 y.st) ↔ nextAddr y.st.1 8 % 16 = 8) ∧
    ((np8 z.st = np8 y.st) ↔ nextAddr z.st.1 8 % 16 = 8) := by
  obtain ⟨F, y, z, hy, hz, hne⟩ := heap_gap_both_branches
  refine ⟨F, y, z, hy, hz, ⟨fun _ => hy.2.2.1, fun _ => rfl⟩, ⟨fun h => absurd h.symm hne, fun h => ?_⟩⟩
  have e : nextAddr z.st.1 8 = (nk8 z.st).toInt := rfl
  have := hz.2.2.1
  rw [e] at h; omega

/-- **Mutation: `hRc` fails at `R := ∅`** at heap_gap.ll's relocated head. The relocated set
must contain the relocated block's id. -/
theorem mut_hRc_empty : ∃ F y, RelocHead heap_gapP F y ∧
    ¬ ((fun _ : N => False) (np8 y.st) ↔ nextAddr y.st.1 8 % 16 = 8) := by
  obtain ⟨F, y, -, hy, -, -⟩ := heap_gap_both_branches
  exact ⟨F, y, hy, fun h => h.2 hy.2.2.1⟩

/-- **Mutation: the default route's placement fails at the relocated head.** At heap_gap.ll's
relocated head, `PlaceOk … mallocAlignL c` (`mallocArm6`'s `hplace`, from `¬ Bad6`) is false: `c` is
not 16-aligned. So the default arm does not cover that head, and the split is needed. -/
theorem mut_placeOk_reloc : ∃ F y, RelocHead heap_gapP F y ∧
    ¬ F6.PlaceOk y.st.1 8 F6.mallocAlignL (nk8 y.st).toInt := by
  obtain ⟨F, y, -, hy, -, -⟩ := heap_gap_both_branches
  refine ⟨F, y, hy, fun hP => ?_⟩
  have hal := hP.2.1.aligned
  have h8 := hy.2.2.1
  have h0 := hP.1
  have e : F6.mallocAlignL = 16 := rfl
  rw [e] at hal
  omega

/-- **Mutation: `Rq6`'s answer at the relocated head is not `Rq6AA`'s.** `Rq6` answers `c` and
`Rq6AA` answers `c + relocK`, so `OracleFrom6 … Rq6` and `OracleFrom6 … Rq6AA` differ there, and the
`hans` of `mallocCall_sim6AA` is not the default arm's. -/
theorem mut_rq6_reloc : ∃ F y, RelocHead heap_gapP F y ∧ Rq6 y ≠ Rq6AA y := by
  obtain ⟨F, y, -, hy, -, -⟩ := heap_gap_both_branches
  obtain ⟨i, mi, ci, hyc⟩ := hy.2.1
  refine ⟨F, y, hy, ?_⟩
  rw [F6OracleAA.rq6_malloc8 y i mi ci hyc, hy.2.2.2.2.2]
  intro h
  simp only [List.cons.injEq, true_and, and_true] at h
  have hk := relocK_eq
  injection h with h
  omega

end Examples

end Equiv.Whole.OtherIntrMallocAA
