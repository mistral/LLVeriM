import Equiv.Whole.GlueF6Full
import Equiv.Whole.F6TypingLocalsFitMineExamples
import Equiv.Whole.RelF6AdCarryExamples

/-!
# Rule 6 for the entry keys and the glue at any request map

`GlueF6.e3_main0_F6_key_gen`/`e3_main_argc_F6_key_gen`, `GlueF6Full.equiv_F6_of_lock_gen` and
`GlueF6Full.equiv_F6_of_parts_gen` take the request map `Rq` and the oracle `o` as parameters, with
the oracle premise `hOF : OracleFrom6 (VStep6 …) Rq o x0 k` and the library premise `hLib` at `o`.

* **Instance.** At `Rq6` and `oracleOf6 p m file`, `F6Oracle.oracleFrom6_oracleOf6` discharges `hOF`
  at the chosen entry, and the generic lemmas give back the original statements (`e3_main0_F6_key`,
  `e3_main_argc_F6_key`, `equiv_F6_of_lock`, `equiv_F6F_of_parts`), below. `StepParts6F` and
  `BlockLock6` at the default are the ones at `Rq6`, by `rfl`.
* **Mutation.** `hOF` is not request-map-blind: at `uaf_aligned.ll`'s reached `malloc` head
  (`%p = call ptr @malloc(i64 4)` at `@main`'s entry, a `VStep6` library step), an oracle that answers
  the run at `Rq6` cannot answer it at `RqW`, the map that agrees with `Rq6` everywhere except at
  `malloc` heads, where it asks for a placement `1` (`oracleFrom6_wrongRq_uaf`). `RqW` is `RqStd`
  (`rqStd_rqW`), so the failure is exactly at the `malloc` head, the place where `Rq6AA` differs.
  The generic step is `not_oracleFrom6_of_head`: a first request whose answer the oracle does not give
  refutes `OracleFrom6` at any position with a successor.

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

namespace Equiv.Whole.GlueF6RqKeyExamples

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Equiv.Whole.F6CoverageCex (uafAlignedP inF4_uafAligned)
open Equiv.Whole.F6CoverageCexRun (uafAlignedV uafAlignedM lower_uafAligned uaDf uaB0 ua_facts
  modF4_uafAligned mallocI4 mallocSt malloc4_step logAfter_malloc4 hp_malloc)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Instance: the generic lemmas at `Rq6` and `oracleOf6` are the originals -/

/-- **`hOF` and `hstart` at `Rq6`/`oracleOf6`** are what `e3_main0_F6_key`/`e3_main_argc_F6_key`
feed to the `_gen` lemmas (their proofs): `oracleFrom6_oracleOf6` at the chosen entry. -/
example (p : Equiv.Fragment.Prog) (hp : Equiv.Fragment.InF6 p) (m : LLVM2Lean.IR.Module) (file : String)
    (hE : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧ GlueF6.StartsInit6 m e.2.2.2.1 (oracleOf6 p m file) ∧
      OracleFrom6 (VStep6 (lower p) e.1) Rq6 (oracleOf6 p m file) e.2.2.2.2 (initAns6 m e.2.2.2.1).length :=
  F6.oracleFrom6_oracleOf6 hp m file hE

/-- `equiv_F6_of_lock`'s instantiation is `equiv_F6_of_lock_gen` at `RunHypF6`/`oracleOf6`/`Rq6`. -/
example : @GlueF6Full.equiv_F6_of_lock = @GlueF6Full.equiv_F6_of_lock_rq6 true := rfl

/-- `StepParts6F` and `BlockLock6` at the default are those at `Rq6`. -/
example (p ws m) : GlueF6Full.StepParts6F p ws m = GlueF6Full.StepParts6F p ws m Rq6 := rfl
example (p ws m wild) : GlueF6.BlockLock6 p ws m wild = GlueF6.BlockLock6 p ws m wild Rq6 := rfl

/-- `equiv_F6F_of_parts`' lock at the default `Rq` is `blockLockF6F_of_parts` at `Rq6`. -/
example (p ws m) (hC : CorrWith ws (lower p) m) (hS : GlueF6Full.StepParts6F p ws m) :
    GlueF6.BlockLock6 p ws m true := GlueF6Full.blockLockF6F_of_parts (Rq := Rq6) p ws m hC hS

/-! ## Mutation: `hOF` at a wrong request map fails at a reached `malloc` head -/

/-- **A first request the oracle does not answer refutes `OracleFrom6`** at a position with a
successor. -/
theorem not_oracleFrom6_of_head {α : Type _} {S : α → α → Prop} {Rq : α → List Req6} {o : FVM.Orc}
    {x y : α} {k : Nat} (hs : S x y) {r : Req6} {rs : List Req6} (hx : Rq x = r :: rs)
    (hne : o.int k ≠ r.ans) : ¬ OracleFrom6 S Rq o x k := by
  intro h
  have := h _ _ (ReadsTo6.step hs (ReadsTo6.refl y)) 0 (by simp [hx])
  exact hne (by simpa [hx] using this)

/-- **The wrong request map**: `Rq6` except at `malloc` heads, where it asks for placement `1`. -/
def RqW (x : VPos) : List Req6 :=
  if (GlueF4.headMalloc x).isSome then [.place 1] else Rq6 x

/-- `RqW` is standard: it differs from `Rq6` only at `malloc` heads. -/
theorem rqStd_rqW : RqStd RqW := fun x h => by simp [RqW, h]

/-- **A reached `malloc` head with a `VStep6` successor** (`uaf_aligned.ll`, `@main`'s first
instruction `%p = call ptr @malloc(i64 4)`): `Rq6` asks `[.base .free, .place …]` there. -/
theorem mallocHead_uaf : ∃ F x y, Reach6 uafAlignedP F x ∧ VStep6 (lower uafAlignedP) F x y ∧
    (GlueF4.headMalloc x).isSome = true ∧
    Rq6 x = [.base .free, .place (nextAddr x.st.1 GlueF4.mallocAlign.toNat).toNat] := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, m3, m4, c, hcode, hm1, -⟩ := ua_facts
  obtain ⟨F, x, hR, -⟩ := Equiv.Whole.F6Mutations.reach6_main0_entry uafAlignedP uafAlignedM uaDf uaB0
    modF4_uafAligned (by rw [lower_uafAligned]; decide +kernel) (by rw [lower_uafAligned]; decide +kernel)
    (by rw [lower_uafAligned, hgl]; decide) (by rw [lower_uafAligned, hgl]; decide)
    (by rw [lower_uafAligned, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold uaDf uafAlignedV; rfl) hargs hfind
  obtain ⟨fv, a, s0, x0, hR0, he, -⟩ := F6TypingLocalsFitMineExamples.entry_of_reach6 hR
  obtain ⟨df, b0, bs, vs', σ1, σ2, va, hdf', -, -, hb0, -, -, -, rfl⟩ := he
  rw [lower_uafAligned, hdf, List.mem_singleton] at hdf'
  subst hdf'
  rw [hfind] at hb0
  cases hb0
  let fr := entryFrm uaDf uaB0 (some va)
  let st := callStV s0 σ2 bs
  let rest := Equiv.Whole.F6CoverageCexRun.storeI m2 :: Equiv.Whole.FreeF4Examples.freeI 1 m3 ::
    Equiv.Whole.F6CoverageCexRun.loadI (EXP_Ident (ID_Local Equiv.Whole.F6Mutations.pId)) m4 :: c
  have hxc : fr.code = mallocI4 m1 :: rest := hcode
  have hl : Equiv.Whole.GlueF4.LibCallStep F ⟨fr, [], st, fun _ => none⟩
      ⟨{ fr with code := rest }, [], mallocSt st, _⟩ :=
    Equiv.Whole.GlueF4.LibCallStep.intr fr _ _ [] st _ (fun _ => none) _ (string% "malloc") hxc rfl
      (malloc4_step F m1 hm1 fr.va st)
      (logAfter_malloc4 F m1 st _ (fun _ => none) _ _ (hp_malloc st))
  have hlo : Equiv.Whole.GlueF4.LibHeadOK (lower uafAlignedP) ⟨fr, [], st, fun _ => none⟩ :=
    Equiv.Whole.GlueF4.LibHeadOK.of_intr hxc rfl
  have h6 : VStep6 (lower uafAlignedP) F ⟨fr, [], st, fun _ => none⟩ _ := ⟨.inr ⟨hl, hlo⟩, rfl⟩
  have hM : GlueF4.isMallocExp Equiv.Whole.F6Mutations.mallocE = true := by decide +kernel
  have hH : (GlueF4.headMalloc ⟨fr, [], st, fun _ => none⟩).isSome = true := by
    show (GlueF4.headMalloc ⟨fr, [], st, fun _ => none⟩).isSome = true
    unfold GlueF4.headMalloc
    rw [show (⟨fr, [], st, fun _ => none⟩ : VPos).top.code = mallocI4 m1 :: rest from hxc]
    simp [hM]
  refine ⟨F, _, _, hR0, h6, hH, ?_⟩
  unfold Rq6
  rw [show (⟨fr, [], st, fun _ => none⟩ : VPos).top.code = mallocI4 m1 :: rest from hxc]
  exact if_pos hH

/-- **Mutation of `hOF`'s request map** (rule 6): at `uaf_aligned.ll`'s reached `malloc` head, an
oracle answering the runs at `Rq6` from counter `k` does not answer them at the standard but
`malloc`-wrong `RqW`. `Rq6`'s first request there is `.base .free` (answer `0`); `RqW`'s is
`.place 1`. -/
theorem oracleFrom6_wrongRq_uaf : ∃ F x, Reach6 uafAlignedP F x ∧ (GlueF4.headMalloc x).isSome = true ∧
    ∀ (o : FVM.Orc) (k : Nat), OracleFrom6 (VStep6 (lower uafAlignedP) F) Rq6 o x k →
      ¬ OracleFrom6 (VStep6 (lower uafAlignedP) F) RqW o x k := by
  obtain ⟨F, x, y, hR, hs, hH, hRq⟩ := mallocHead_uaf
  refine ⟨F, x, hR, hH, fun o k h6 hW => ?_⟩
  have h0 : o.int k = 0 := by
    have := h6 _ _ (ReadsTo6.step hs (ReadsTo6.refl y)) 0 (by simp [hRq])
    simpa [hRq, Req6.ans, Equiv.Ops.FOracle.Req.ans] using this
  exact not_oracleFrom6_of_head (S := VStep6 (lower uafAlignedP) F) hs (r := .place 1) (rs := []) (by simp [RqW, hH])
    (by rw [h0]; simp [Req6.ans]) hW

/-! ## The address invariant `Ad` and the excuse `Bx`

`BlockLock6`, `e3_main0_F6_key_gen`/`e3_main_argc_F6_key_gen` and `equiv_F6_of_lock_gen` take `Ad`
(`MemF6.addr`'s invariant) and `Bx` (the excuse in `StepF6`) with the premises
`hNB : ∀ F x, Reach6 p F x → ¬ Bx F x`, `hNG` (no `ExcusedVG`, `GlueF6Bx.not_excusedVG_of_runHypF6X`)
and `hAd0 : ∀ ι mem, Ad0 ι mem → Ad ι mem`, where `Ad0` is the entry's agreement (`EntryMain0F6 p m
(Ad := Ad0)`/`EntryArgcF6 … (Ad := Ad0)`, the `MemF6` conjunct at entry) and `Ad` carries along the run
(`[AdCarry Ad E New]`, `hAC` in `equiv_F6_of_lock_gen`).

* **Instance.** At `Ad := AddrAgreeNoArgv`, `Bx := Bad6 (lower p)` the lock is the default one (`rfl`),
  `Ad0 := AddrAgreeNoArgv`, `hAd0` is the identity and `hNB` is `runHypF6_not_bad6`; the originals `e3_main0_F6_key`,
  `e3_main_argc_F6_key` and `equiv_F6_of_lock_rq6` are these instances (their proofs).
* **Mutation.** `Bx := fun _ _ => True` makes `hNB` false at `null_load.ll`'s reached position, and the
  default `Bx` is live there too (`Bad6` holds; `null_load.ll` fails `RunHypF6`). `Ad := fun _ _ => False`
  refutes `hAd0`: the empty pointer map satisfies `AddrAgreeNoArgv` at every memory.
* **The relocation route.** At `Ad := AdAA R K` the entry agreement is
  `Ad0AA R` (`AddrAgreeNoArgv`, no mapped id in `R`, `RegionsR R`), and `hAd0` is
  `adAA_of_noArgv` (`hAd0_AA`), at any `R`. Instance: `Ad0AA` holds at an entry state with `R := (· = 3)`
  non-empty and only `argv`'s id mapped, so `hAd0` gives `AdAA` there; `equiv_F6_of_lock_gen`
  elaborates at `Ad := AdAA R K`, `Ad0 := Ad0AA R`, `hAC := adCarry_AA R K`. Mutations: the earlier
  premise, `AddrAgreeNoArgv → AdAA R K` at every map, is false (`not_hAd0_noArgv_AA`, a mapped
  relocated id at Vellvm's base), and `Ad0AA`'s no-mapped-`R` conjunct fails at that state
  (`not_ad0AA_reloc`).
-/

section AdBx
open Equiv.Whole.F6CoverageCex (nullLoadP)

/-- `BlockLock6` at its defaults is the one at `Rq6`, `AddrAgreeNoArgv` and `Bad6 (lower p)`. -/
example (p ws m wild) : GlueF6.BlockLock6 p ws m wild =
    GlueF6.BlockLock6 p ws m wild (Rq := Rq6) (Ad := RelF6.AddrAgreeNoArgv)
      (Bx := fun F => GlueF6Step.Bad6 (lower p) F) := rfl

/-- **`hNB` at the default `Bx`** is `runHypF6_not_bad6` (what `e3_main0_F6_key` passes). -/
example (p : Equiv.Fragment.Prog) (h : RunHypF6 p) :
    ∀ F x, Reach6 p F x → ¬ (fun F => GlueF6Step.Bad6 (lower p) F) F x :=
  fun _ _ hx => GlueF6Step.runHypF6_not_bad6 h hx

/-- **`hNG`** from `RunHypF6` (what `e3_main0_F6_key` passes). -/
example (p : Equiv.Fragment.Prog) (h : RunHypF6 p) :
    ∀ F x cv, Reach6 p F x → ¬ ExcusedVG (VSteps6 (lower p) F) F x cv :=
  fun _ _ cv hx => GlueF6Bx.not_excusedVG_of_runHypF6X ((F6.runHypF6_iff_X p).1 h) hx cv

/-- **Mutation of `hNB`**: at `Bx := fun _ _ => True` it fails at a reached position of
`null_load.ll`. -/
theorem not_hNB_true : ¬ ∀ F x, Reach6 nullLoadP F x → ¬ (fun (_ : FTab) (_ : VPos) => True) F x := by
  obtain ⟨F, x, hx, -⟩ := Equiv.Whole.F6CoverageCexRun.nullLoad_reach_bad
  exact fun h => h F x hx trivial

/-- **The default `Bx` is live**: `Bad6` holds at a reached position of `null_load.ll`, so `hNB` at the
default is a real premise (refuted there; `null_load.ll` is not `RunHypF6`). -/
theorem not_hNB_default : ¬ ∀ F x, Reach6 nullLoadP F x → ¬ GlueF6Step.Bad6 (lower nullLoadP) F x := by
  obtain ⟨F, x, hx, hB, -⟩ := GlueF6Bx.Examples.bad6_reached_nullLoad
  exact fun h => h F x hx hB

/-- **`hAd0` at the default `Ad`** is the identity. -/
example : ∀ ι mem, RelF6.AddrAgreeNoArgv ι mem → RelF6.AddrAgreeNoArgv ι mem := fun _ _ h => h

/-- The empty pointer map satisfies `AddrAgreeNoArgv` at every memory. -/
theorem addrAgreeNoArgv_empty (mem : LLVM2Lean.IR.Mem) : RelF6.AddrAgreeNoArgv Equiv.Bridge.PtrMap.empty mem :=
  fun _ _ _ _ _ hb _ => by simp [Equiv.Bridge.PtrMap.empty] at hb

/-- **Mutation of `hAd0`**: `Ad := fun _ _ => False` fails it (at the empty map and any memory). -/
theorem not_hAd0_false (mem : LLVM2Lean.IR.Mem) :
    ¬ ∀ ι mem, RelF6.AddrAgreeNoArgv ι mem → (fun (_ : Equiv.Bridge.PtrMap) (_ : LLVM2Lean.IR.Mem) => False) ι mem :=
  fun h => h _ mem (addrAgreeNoArgv_empty mem)

end AdBx

/-! ## The entry agreement at the relocation route -/

section Ad0
open Equiv.Bridge (PtrMap)
open LLVM2Lean.IR (Mem)
open Equiv.Whole.RelF6 (AdAA AddrAgreeNoArgv adAA_of_noArgv)
open Equiv.Whole.RelF6.AddrExceptExamples (R K μR heapAt reloc_unmoved_fails)
open Equiv.Whole.RelF6.AdCarryExamples (μA entry_regions blockOf_μA entry_needs_unmapped_R)
open Equiv.Whole.RelF6.Reloc (RegionsR)

/-- The entry statements at their default `Ad` are the earlier ones (`AddrAgreeNoArgv`). -/
example (p m) : GlueF6.EntryMain0F6 p m = GlueF6.EntryMain0F6 p m (Ad := AddrAgreeNoArgv) := rfl
example (p m file) : GlueF6.EntryArgcF6 p m file = GlueF6.EntryArgcF6 p m file (Ad := AddrAgreeNoArgv) := rfl

/-- **The relocation route's entry agreement**: F6's `argv`-free agreement, no mapped id relocated,
and the placement regions (`adAA_of_noArgv`'s premises). -/
def Ad0AA (R : N → Prop) (ι : PtrMap) (m : Mem) : Prop :=
  AddrAgreeNoArgv ι m ∧ (∀ aid e, ι.blockOf aid = some e → ¬ R aid) ∧ RegionsR R ι m

/-- **`hAd0` at the relocation route**, at any `R` and `K`. -/
theorem hAd0_AA (R : N → Prop) (K : Int) : ∀ ι m, Ad0AA R ι m → AdAA R K ι m :=
  fun _ _ ⟨h, hR, hg⟩ => adAA_of_noArgv hR h hg

/-- **Instance**: `Ad0AA` at an entry state (only `argv`'s id `1` mapped, at Vellvm's base) with the
non-empty relocated set `R = (· = 3)`. -/
theorem ad0AA_entry : Ad0AA R μA.ι (heapAt 24) :=
  ⟨entry_needs_unmapped_R.1, fun aid _ hb hr => by
    obtain ⟨rfl, -, -⟩ := blockOf_μA hb; exact absurd hr (by decide), entry_regions⟩

/-- `hAd0_AA` gives the relocation route's agreement at that entry state. -/
example : AdAA R K μA.ι (heapAt 24) := hAd0_AA R K _ _ ad0AA_entry

/-- **`equiv_F6_of_lock_gen` at the relocation route's `Ad`**: the generic glue takes `AdAA R K`
with `Ad0AA R` at entry, `hAC := adCarry_AA R K` and `hAd0 := hAd0_AA R K`. -/
example (RH : Equiv.Fragment.Prog → Prop) (O : Equiv.Fragment.Prog → LLVM2Lean.IR.Module → String → FVM.Orc)
    (Rq : Equiv.Fragment.Prog → VPos → List Req6) :=
  GlueF6Full.equiv_F6_of_lock_gen RH O Rq (wild := true) (Ad := fun _ => AdAA R K)
    (Ad0 := fun _ => Ad0AA R) (Bx := fun p F => GlueF6Step.Bad6 (lower p) F)
    (fun _ => RelF6.adCarry_AA R K)

/-- **`equiv_F6_of_parts_gen` at the relocation route's `Ad`**: the step parts are taken at
`StepParts6F … (Rq p) (AdAA R K) Bx`, with the same `Ad0`/`hAC` as the lock route. -/
example (RH : Equiv.Fragment.Prog → Prop) (O : Equiv.Fragment.Prog → LLVM2Lean.IR.Module → String → FVM.Orc)
    (Rq : Equiv.Fragment.Prog → VPos → List Req6) :=
  GlueF6Full.equiv_F6_of_parts_gen RH O Rq (Ad := fun _ => AdAA R K)
    (Ad0 := fun _ => Ad0AA R) (Bx := fun p F => GlueF6Step.Bad6 (lower p) F)
    (fun _ => RelF6.adCarry_AA R K)

/-- **Mutation**: the earlier premise, `AddrAgreeNoArgv → AdAA R K` at every map and memory,
is false: a mapped relocated id at Vellvm's own base satisfies `AddrAgreeNoArgv` but not
`RelocAgree`. -/
theorem not_hAd0_noArgv_AA : ¬ ∀ ι m, AddrAgreeNoArgv ι m → AdAA R K ι m :=
  fun h => reloc_unmoved_fails.2 (h _ _ reloc_unmoved_fails.1).2.1

/-- **Mutation**: `Ad0AA`'s no-mapped-`R` conjunct fails at that state (id `3` mapped and relocated). -/
theorem not_ad0AA_reloc : ¬ Ad0AA R μR.ι (heapAt 24) :=
  fun ⟨_, hR, _⟩ => hR (N.ofNat 3) (1, Z.ofInt 24) (by decide +kernel) rfl

end Ad0

end Equiv.Whole.GlueF6RqKeyExamples
