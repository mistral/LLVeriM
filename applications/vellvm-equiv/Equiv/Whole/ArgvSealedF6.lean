import Equiv.Whole.RelF6Defs
import Equiv.Whole.F6Mutations
import Equiv.Corr.FactsF6
import Equiv.Corr.FragmentF3Examples
import Equiv.Whole.UBFreeF4VecPadOnly
import Equiv.Whole.CallPremState
import Equiv.FragmentXExamples
import Equiv.Whole.PrefixLockDefBmap
import Equiv.Sim.InstrF6Ptr
import Equiv.Whole.AidsDeep
import Equiv.Whole.ArgvSealedPremsF6

/-!
# No pointer into `argv` leaves `argv`'s own blocks

`MemF6.addr` is `AddrAgree` outside `RelF6.ArgvAid` (`AddrAgreeNoArgv`): LLVM2Lean places
`argv` at the oracle's `argvLow`, Vellvm at `8`/`16`
(`build_main_args`, `TopLevel.lean:210`, allocation ids `1` and `2`). Every `.code` use of the address
invariant at a pointer operand therefore needs that pointer's allocation not to be `argv`'s. This
file supplies it, on Vellvm's side only.

**The invariant** `ArgvSealed q x`: no pointer into an `ArgvHolder` block (provenance `1` or `2`, or
the bottom frame's varargs block `mainVa`, which stores `argv`'s pointer) is held anywhere a program
of the fragment can read it from. The varargs aid is included so that the invariant is inductive: a
leaked pointer to that block would let a `load` read `argv`'s pointer.
* *Locals*: in every frame of `x` (`UBFreeF4VecPadOnly.frames`), a binding whose value carries an
  `ArgvHolder` id (at any depth, `DVALUE_B` payloads included: `AidsDeep.dvAidsDeep`) is `@main`'s
  `argv` parameter itself (`ArgvBinding`: the frame runs a definition `d` with `argvOf d = some y`).
  F6 keeps `argvUnused` (`x3Ok`; `FactsF6.argvUnusedD_of_inF6`), so no instruction mentions that
  local (`instr_not_mentions_argv`).
* *Memory*: a byte of Vellvm's memory carries no `ArgvHolder` id (`GlueF4.mbAids`), unless it
  lies in `argv`'s own blocks (its allocation id is an `ArgvAid`: the array's byte points at the
  string) or in the bottom frame's varargs block (`mainVa`): when `@main` declares fewer than two
  parameters, the varargs struct stores `mainArgs`, `argv`'s pointer included (`VMainEntry`). Nothing
  reads that block: F6 has no `va_start`, and the pointer to it is the frame's `va`, never a value.
* *Globals*: no global's value carries an `ArgvHolder` id (`dvAidsDeep`; they are allocated after
  `argv`, and `CorrWith` rejects pointer-valued initialisers that are not globals' addresses).

Locals and globals count *deep* ids: a `DVALUE_B` leaf's payload can be a pointer chunk
(`BYTE_Pointer`) or hold `Bit_ptr` bits, and storing it emits bytes with that pointer's id
(`ser_aids_needs_noBV`). With `dvAidsDeep` the `store` case of the step needs no typing premise. The
corollaries for consumers (`argvSealed_opd`, `argvSealed_opd_ptr`, `argvSealed_notArgvVal`)
keep their `RelF3.dvAids` statements, through `AidsDeep.dvAids_sub_deep`.

**Entry** (`argvSealed_entry`, proved): at `VPre`, `build_main_args`' bytes and `argv`'s locals
are `argv`'s own; everything else in the initial state is the premise `hS0 : EntrySealedP p`
(`EntrySealed`: no global's value and no byte outside `argv`'s blocks carries an `ArgvAid`, and the
provenance counter is past `2`). Its discharge from `CorrWith`/`InF6` is for the initial state, where
initialisers are globals' addresses or pointer-free.

**Preservation** (`argvSealed_reach6`) along `Reach6`, under `NoWildAccess p` (F6's clause 3, a
premise of `equiv_F6_stmt`): without it, `inttoptr 8` followed by a `load ptr` reads `argv`'s array
byte, a pointer into the string, into a local. With it every accessed pointer has one allocation id,
which is not an `ArgvAid` by the corollary, so a `load`/`memcpy` reads bytes outside `argv`'s blocks
and a `store` writes an operand's value. The step's named premises are in `ArgvSealedPremsF6`
(`OpDeepAids`, `ProvGe2`). The step is the per-byte instance of the generic Vellvm memory-keeping
case split over every head form. `argvSealed_step` and `argvSealed_reach6` are in
`ArgvSealedRunF6.lean` (same namespace): the step is `ArgvSealedStepF6.argvSealed_step'` with `hPM`
discharged by the runner lift.

**The corollary for `MemF6.addr`'s consumers** (`argvSealed_opd`, `argvSealed_opd_ptr`): at a
`Reach6` position of an F6 program, every operand of the head instruction evaluates to a value
with no `ArgvAid` (`argvSealed_eval` gives no `ArgvHolder` deep id, which is stronger); at a pointer
`ptrOf v = some (c, aid)`, `¬ ArgvAid aid`. It goes through `argvSealed_eval`, stated for an F5 atom
(`atomD5`): F6's instructions take only atoms as operands (`atomD5_of_opd`, from `instrX 6`), and an
atom's value is a local's, a global's or a constant's (`sealed_atom5`).

Rule 6 (`Examples`):
* `ArgvSealed`: `argvSealed_empty` (instance, an empty state); `not_argvSealed_byte` (mutation:
  one byte of allocation `3` pointing into allocation `1`) and `argvSealed_vaByte` (instance: the
  same byte when allocation `3` is the varargs block) for the memory clause;
  `argvSealed_argvBinding` / `not_argvSealed_argcBinding` for the locals clause, on `mainargs.ll`:
  `argv`'s pointer bound to `%argv` in `@main`'s frame is sealed, the same pointer bound to `%argc`
  is not; `not_argvSealed_global` for the globals clause.
* `EntrySealedP`: `entrySealedP_mainArgs` (instance: `mainargs.ll`, by evaluating its initial
  state); `entrySealedP_PA` (`ArgvSealedF6EntryExamples.lean`: `entry_f4_align.ll`, with a
  global, through `entrySealedP_of_modF4`). Mutations: `not_entrySealed_global` (a global bound
  to `argv`'s pointer), `not_entrySealed_byte` (a byte owned outside `argv`'s blocks holding id `1`;
  ownership and globals clauses hold), `not_entrySealed_counter` (a global holding id `counter + 1`,
  not an `ArgvAid`; memory empty, so only the `≤ counter` bound fails).
* The premise `InF6 p` (through `argvUnused`): `argv_load.ll` (`load i64, ptr %argv`) is not in F6
  (`not_inF6_argvLoad`), so the corollary says nothing about its `%argv` operand.
-/

namespace Equiv.Whole.ArgvSealedF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Corr (CorrP lower)
open Equiv.Whole.RunHypF3 (FTab VPos VFrm EvalTo ptrOf)
open Equiv.Whole.F6
open Equiv.Whole.RelF6 (ArgvAid)
open Equiv.Whole.ProvGe2Defs (ProvGe2)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Definitions -/

/-- **`y` is `@main`'s `argv` parameter in a frame with block map `bm`**: `bm` is the block map of a
definition `d` of `q` whose `argvOf` is `y`. -/
def ArgvBinding (q : mcfg dtyp) (bm : rmap (block dtyp)) (y : raw_id) : Prop :=
  ∃ d ∈ q.m_definitions, bm = ocfg_map (blks (df_instrs d)) ∧ Equiv.Corr.argvOf d = some y

/-- **The bottom frame's varargs pointer**: `@main`'s, the last caller's, or the top frame's when
there is no caller. -/
def mainVa (x : VPos) : Option ptr :=
  (x.callers.getLast?.map (·.frm.va)).getD x.top.va

/-- **A block whose bytes may hold `argv`'s pointers**: `argv`'s own two allocations, and the bottom
frame's varargs block (`mainVa`). -/
def ArgvHolder (x : VPos) (aid : N) : Prop :=
  ArgvAid aid ∨ ∃ va, mainVa x = some va ∧ Equiv.Bridge.VPtr.aid? va = some aid

/-- **No pointer into `argv` leaves `argv`'s own blocks** (module docstring): locals (but `@main`'s
`argv` parameter), memory bytes (but `ArgvHolder` blocks') and globals carry no `ArgvHolder` aid:
neither `argv`'s (`ArgvAid`) nor the bottom frame's varargs block's (the varargs block stores
`argv`'s pointer, so a pointer to it must not leak either). -/
def ArgvSealed (q : mcfg dtyp) (x : VPos) : Prop :=
  (∀ fs ∈ Equiv.Whole.UBFreeF4VecPadOnly.frames x, ∀ (y : raw_id) (v : dvalue),
    Maps.lookup y (Equiv.Sim.VInstr.locals fs.2) = some v →
    (∃ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ArgvHolder x k) → ArgvBinding q fs.1 y) ∧
  (∀ (a : Z) (mb : Vellvm.Semantics.MemoryBytes.memory_byte) (aid : Option N),
    read_byte_raw_mem (vmem x.st.1) a = some (mb, aid) → (∀ k, aid = some k → ¬ ArgvHolder x k) →
    ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ ArgvHolder x k) ∧
  (∀ (g : raw_id) (v : dvalue), Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some v →
    ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ¬ ArgvHolder x k)

/-! ## Vellvm's state before `@main`'s frame -/

/-- **`argv` is sealed in Vellvm's state before `@main`'s frame** (`s0`, after `build_main_args`
and `build_global_environment`): every byte has an owner, and a byte owned outside `argv`'s
blocks, as well as every global's value, carries only allocation ids that are not `argv`'s and are
at most `s0`'s provenance counter (so not the varargs block that `@main`'s call allocates next). -/
def EntrySealed (s0 : FusedS) : Prop :=
  (∀ (a : Z) (b : Vellvm.Semantics.MemoryBytes.memory_byte × Option N),
    read_byte_raw_mem (vmem s0.1) a = some b → ∃ w, b.2 = some w) ∧
  (∀ (a : Z) (mb : Vellvm.Semantics.MemoryBytes.memory_byte) (w : N),
    read_byte_raw_mem (vmem s0.1) a = some (mb, some w) → ¬ ArgvAid w →
    ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ ArgvAid k ∧ k.toNat ≤ s0.1.state_provenance.toNat) ∧
  (∀ (g : raw_id) (v : dvalue), Maps.lookup g s0.2.2 = some v →
    ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ¬ ArgvAid k ∧ k.toNat ≤ s0.1.state_provenance.toNat)

/-- **`EntrySealed` at every `VPre` state of `p`**: the named premise of `argvSealed_entry`. Its
discharge is a corollary of the initial-pointer-bytes invariant (every pointer byte of Vellvm's
initial memory is `argv`'s, null or a `genv`-bound global's). -/
def EntrySealedP (p : Equiv.Fragment.Prog) : Prop :=
  ∀ s0, Equiv.Ops.MemInvInitF4.VPre (lower p) s0 → EntrySealed s0

/-! ## Preservation along `Reach6` -/

/-- `@main`'s varargs frame binds `argv`'s pointer only to `argvOf df`. -/
theorem entry_locals {q : mcfg dtyp} {df : definition dtyp (cfg dtyp)} {pa : ptr}
    {bs : List (local_id × (dtyp × dvalue))} {vs : List (dtyp × dvalue)}
    (hdf : df ∈ q.m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hcomb : combine_lists_varargs (df_args df) (Equiv.Sim.VInstr.mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret (bs, vs))
    (y : raw_id) (v : dvalue)
    (hl : Maps.lookup y (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) (Maps.empty : rmap dvalue)
      (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) bs)) = some v)
    (hk : Equiv.Whole.AidsDeep.dvAidsDeep v ≠ []) :
    ArgvBinding q (ocfg_map (blks (df_instrs df))) y := by
  have h0 : ∀ y, Maps.lookup y (Maps.empty : rmap dvalue) = none := fun y => Std.TreeMap.getElem?_emptyc
  rcases hd : df_args df with _ | ⟨c, _ | ⟨w, _ | ⟨u, rest⟩⟩⟩ <;> rw [hd] at hcomb
  · cases hcomb; simp [h0] at hl
  · cases hcomb
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      Equiv.Sim.RMLaw.lookup_add] at hl
    split at hl
    · cases hl; exact absurd rfl hk
    · rw [h0] at hl; cases hl
  · cases hcomb
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      Equiv.Sim.RMLaw.lookup_add] at hl
    split at hl
    · cases hl; exact absurd rfl hk
    · split at hl
      · rename_i hw; subst hw; cases hl
        refine ⟨df, hdf, rfl, ?_⟩
        have hm : Equiv.Fragment.isMain (dc_name (df_prototype df)) = true := by
          rw [hn, Equiv.Sim.VMainF1.main_str]; simp [Equiv.Fragment.isMain]
        simp [Equiv.Corr.argvOf, hm, hd]
      · rw [h0] at hl; cases hl
  · cases hcomb

/-- **Entry**: at `Reach6`'s entry position, `argv`'s pointer is only in `@main`'s `argv` parameter,
in `argv`'s array and in `@main`'s varargs block. `hS0` (`EntrySealedP`) is the fact about the state
before `@main`'s frame; the frame's varargs block is fresh, its store writes only that block, and the
only argument that can hold `argv`'s pointer is `argvOf`'s. -/
theorem argvSealed_entry {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p)
    (he : Equiv.Whole.RunHypF3.VMainEntry (lower p) F fv a s0 x0)
    (h1 : GlueF4.EntryPinF4 (lower p) s0) (h2 : GlueF4.GenvPin (lower p) s0)
    (h3 : Equiv.Whole.RunHypF3.ArgsPin a) (h4 : GlueF4.PinF4 (lower p) F s0 a) :
    ArgvSealed (lower p) x0 := by
  obtain ⟨hV, -, -, rfl⟩ := h4
  obtain ⟨hown, hmem, hglob⟩ := hS0 s0 hV
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, -, hcomb, hA, hS, rfl⟩ := he
  -- the varargs block
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl, Equiv.Ops.AllocaAux.bytes_eq] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  injection hva with hva
  injection hva with hva
  subst hva
  generalize hpv : Vellvm.Semantics.Interfaces.Provenance.next_provenance s0.1.state_provenance = aid at *
  have hlt : s0.1.state_provenance.toNat < aid.toNat := by
    rw [← hpv]; exact Equiv.Ops.next_provenance_toNat_gt _
  obtain ⟨wb, hw⟩ := Equiv.Ops.runMemE_store_write σ1 _ _ aid _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS)
  have hpres := Equiv.Ops.MemInvInitF4.write_bytes_pres σ1 _ aid wb hw
  clear hA hS hw
  generalize Vellvm.Semantics.Handlers.next_key_with_alignment _ _ = adr at *
  generalize hby : List.replicate _ _ = bytes at hσ1
  subst hby hσ1
  have hH : ∀ k, ArgvHolder ⟨Equiv.Whole.RunHypF3.entryFrm df b0 (some (adr, some [aid])), [],
      Equiv.Sim.VInstr.callStV s0 σ2 bs,
      fun _ => none⟩ k ↔ ArgvAid k ∨ k = aid := by
    intro k
    constructor
    · rintro (hk | ⟨va, hva, hk⟩)
      · exact .inl hk
      · cases hva; cases hk; exact .inr rfl
    · rintro (hk | rfl)
      · exact .inl hk
      · exact .inr ⟨_, rfl, rfl⟩
  have hlow : ∀ k : N, ¬ ArgvAid k ∧ k.toNat ≤ s0.1.state_provenance.toNat →
      ¬ (ArgvAid k ∨ k = aid) := by
    rintro k ⟨h1, h2⟩ (h | rfl)
    · exact h1 h
    · omega
  refine ⟨?_, ?_, ?_⟩
  · -- locals: only `@main`'s arguments, and only `argvOf`'s holds a pointer
    intro fs hfs y v hv hk
    simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, List.map_nil, List.mem_singleton] at hfs
    subst hfs
    obtain ⟨k, hk, -⟩ := hk
    exact entry_locals hdf hn hcomb y v hv (List.ne_nil_of_mem hk)
  · -- memory: the varargs block's bytes are `aid`'s; the others are `s0`'s
    intro z mb o hz ho k hk
    rw [hH]
    have hm := (hpres z).1
    change read_byte_raw_mem (Equiv.Ops.memV σ2) z = _ at hz
    rw [hz] at hm
    rcases Equiv.Ops.read_allocStack_poison
        { state_memory_stack := Equiv.Sim.VInstr.pushMS s0.1.state_memory_stack, state_provenance := aid }
        (aid, adr, _) z with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      exact absurd ((hH aid).2 (.inr rfl)) (ho aid hm)
    · rw [e] at hm
      change Option.map Prod.snd (some (mb, o)) = Option.map Prod.snd (read_byte_raw_mem (vmem s0.1) z) at hm
      cases h0 : read_byte_raw_mem (vmem s0.1) z with
      | none => rw [h0] at hm; cases hm
      | some b =>
        obtain ⟨mb0, o0⟩ := b
        rw [h0] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        subst hm
        obtain ⟨w, hw⟩ := hown z _ h0
        simp only at hw; subst hw
        have hwa : ¬ (ArgvAid w ∨ w = aid) := fun h => ho w rfl ((hH w).2 h)
        have e2 := ((hpres z).2 w ((congrArg (Option.map Prod.snd) e).trans (by
            change Option.map Prod.snd (read_byte_raw_mem (vmem s0.1) z) = _; rw [h0]; rfl))
          (fun h => hwa (.inr h))).trans e
        rw [hz] at e2
        change _ = read_byte_raw_mem (vmem s0.1) z at e2
        rw [h0] at e2
        simp only [Option.some.injEq, Prod.mk.injEq] at e2
        obtain ⟨rfl, -⟩ := e2
        exact hlow k (hmem z _ w h0 (fun h => hwa (.inl h)) k hk)
  · -- globals: `s0`'s
    intro g v hv k hk
    rw [hH]
    exact hlow k (hglob g v hv k hk)

/-! `argvSealed_step` and `argvSealed_reach6` (with the corollaries `argvSealed_opd`,
`argvSealed_opd_ptr`, `argvSealed_notArgvVal`) are in `ArgvSealedRunF6.lean`, same namespace: the step
is assembled from the case lemmas of `ArgvSealedStepF6`, which imports this file. -/

/-! ## The corollary: operands carry no `ArgvAid` -/

/-! ## Operands of F6 instructions are F5 atoms -/

section Opds
open Equiv.FragX Equiv.Fragment Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs

theorem tatom_atomX {k : Nat} {gl : List global_id} {x : typ × exp typ} (h : tatom k gl x = true) :
    atomX k gl x.2 = true := by
  rcases x with ⟨t, e⟩; simp only [tatom, Bool.and_eq_true] at h; exact h.2

theorem intAtom_atomX6 {gl : List global_id} {x : typ × exp typ} (h : intAtom x = true) :
    atomX 6 gl x.2 = true := tatom_atomX (intAtom_tatom h)

theorem opOk_opds {fr : Bool} {gl : List global_id} {e : exp typ} (h : opOk fr e = true) :
    ∀ o ∈ opOpds e, atomX 6 gl o.2 = true := by
  intro o ho
  match e, h with
  | OP_IBinop _ t a b, h | OP_ICmp _ _ t a b, h =>
    simp only [opOk, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl
    · exact atom_atomX h.1.2
    · exact atom_atomX h.2
  | OP_Conversion c t a t', h =>
    simp only [opOpds, List.mem_singleton] at ho; subst ho
    rcases c with c | c | _ | _ <;> (try cases c) <;> simp [opOk] at h <;> exact atom_atomX h.1.2
  | OP_Select fm (tc, c) x y, h =>
    simp only [opOk, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact atom_atomX h.1.1.2
    · exact intAtom_atomX6 h.1.2
    · exact intAtom_atomX6 h.2
  | OP_Freeze x, h =>
    simp only [opOk, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_singleton] at ho; subst ho; exact intAtom_atomX6 h.2

theorem opF2_opds {fr : Bool} {gl : List global_id} {e : exp typ} (h : opF2 6 fr gl e = true) :
    ∀ o ∈ opOpds e, atomX 6 gl o.2 = true := by
  intro o ho
  match e, h with
  | OP_IBinop _ t a b, h | OP_ICmp _ _ t a b, h =>
    simp only [opF2, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl
    · exact h.1.2
    · exact h.2
  | OP_Conversion c t a t', h =>
    simp only [opOpds, List.mem_singleton] at ho; subst ho
    rcases c with c | c | _ | _ <;> (try cases c) <;> simp [opF2] at h <;> exact h.2
  | OP_Select fm (tc, c) x y, h =>
    simp only [opF2, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact h.1.1.2
    · exact tatom_atomX h.1.2
    · exact tatom_atomX h.2
  | OP_ExtractValue v _, h =>
    simp only [opF2] at h
    simp only [opOpds, List.mem_singleton] at ho; subst ho; exact tatom_atomX h
  | OP_InsertValue v x _, h =>
    simp only [opF2, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl
    · exact tatom_atomX h.1
    · exact tatom_atomX h.2
  | OP_ExtractElement v i, h =>
    simp only [opF2, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl
    · exact tatom_atomX h.1.1.2
    · exact h.2
  | OP_InsertElement v x i, h =>
    simp only [opF2, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact tatom_atomX h.1.1.1.2
    · exact tatom_atomX h.1.1.2
    · exact h.2
  | OP_ShuffleVector v w m, h =>
    simp only [opF2, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact tatom_atomX h.1.1.1.2
    · exact tatom_atomX h.1.1.2
    · exact h.2
  | OP_Freeze x, h =>
    simp only [opF2, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_singleton] at ho; subst ho; exact tatom_atomX h.1.2

theorem opF3_opds {gl : List global_id} {e : exp typ} (h : opF3 6 gl e = true) :
    ∀ o ∈ opOpds e, atomX 6 gl o.2 = true := by
  intro o ho
  match e, h with
  | OP_GetElementPtr _ t (pt, p) idxs, h =>
    simp only [opF3, Bool.and_eq_true, List.all_eq_true] at h
    simp only [opOpds, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact h.1.1.1.2
    · exact (h.1.2 o ho).2

theorem opF5_opds {gl : List global_id} {e : exp typ} (h : opF5 6 gl e = true) :
    ∀ o ∈ opOpds e, atomX 6 gl o.2 = true := by
  intro o ho
  match e, h with
  | OP_FBinop _ _ _ a b, h | OP_FCmp _ _ _ a b, h =>
    simp only [opF5, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl
    · exact h.1.2
    · exact h.2
  | OP_Fneg _ (_, a), h =>
    simp only [opF5, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_singleton] at ho; subst ho; exact h.2
  | OP_Conversion c t a t', h =>
    simp only [opOpds, List.mem_singleton] at ho; subst ho
    rcases c with c | c | _ | _ <;> (try cases c) <;> (try cases t) <;> simp_all [opF5]

theorem opF6_opds {gl : List global_id} {e : exp typ} (h : opF6 6 gl e = true) :
    ∀ o ∈ opOpds e, atomX 6 gl o.2 = true := by
  intro o ho
  match e, h with
  | OP_ICmp _ _ t a b, h =>
    simp only [opF6, Bool.and_eq_true] at h
    simp only [opOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl
    · exact h.1.2
    · exact h.2
  | OP_Conversion c t a t', h =>
    simp only [opOpds, List.mem_singleton] at ho; subst ho
    rcases c with c | c | _ | _ <;> (try cases c) <;> simp [opF6] at h <;> exact h.2

theorem opX_opds {fr : Bool} {gl : List global_id} {e : exp typ} (h : opX 6 fr gl e = true) :
    ∀ o ∈ opOpds e, atomX 6 gl o.2 = true := by
  unfold opX at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((h | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩
  · exact opOk_opds h
  · exact opF2_opds h
  · exact opF3_opds h
  · exact opF5_opds h
  · exact opF6_opds h

theorem callX_opds {env : Env} {ha : Bool} {id : instr_id} {i : instr typ}
    (h : callX 6 env ha id i = true) : ∀ o ∈ instrOpds i, atomX 6 env.gl o.2 = true := by
  intro o ho
  match i, h with
  | INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs, h =>
    simp only [callX, Bool.and_eq_true, List.all_eq_true] at h
    simp only [instrOpds, List.mem_map] at ho
    obtain ⟨⟨a, at'⟩, ha, rfl⟩ := ho
    exact tatom_atomX (h.1.1.1.1.2 _ ha).1

theorem instrF3_opds {gl : List global_id} {i : instr_id × instr typ}
    (h : instrF3 6 gl i = true) : ∀ o ∈ instrOpds i.2, atomX 6 gl o.2 = true := by
  intro o ho
  rcases i with ⟨id, i⟩
  cases i
  case INSTR_Load t p anns =>
    rcases p with ⟨pt, p⟩
    cases id <;> simp only [instrF3, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [instrOpds, List.mem_singleton] at ho; subst ho; exact h.1.2
  case INSTR_Store v p anns =>
    rcases v with ⟨t, v⟩; rcases p with ⟨pt, p⟩
    cases id <;> simp only [instrF3, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [instrOpds, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl
    · exact h.1.1.1.2
    · exact h.1.2
  case INSTR_Op => cases id <;> simp [instrF3] at h
  case INSTR_Call => simp [instrF3] at h
  all_goals simp [instrOpds] at ho

theorem instrX_opds {fr : Bool} {env : Env} {ha : Bool} {i : instr_id × instr typ}
    (h : instrX 6 fr env ha i = true) : ∀ o ∈ instrOpds i.2, atomX 6 env.gl o.2 = true := by
  rcases i with ⟨id, i⟩
  unfold instrX at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨-, h⟩
  · cases i
    case INSTR_Op op =>
      cases id
      case IId => exact opOk_opds (by simpa [instrOk] using h)
      case IVoid => simp [instrOk] at h
    case INSTR_Call => simp [instrOk] at h
    case INSTR_Load => cases id <;> simp [instrOk] at h
    case INSTR_Store => cases id <;> simp [instrOk] at h
    all_goals intro o ho; simp [instrOpds] at ho
  · cases i
    case INSTR_Op op =>
      cases id
      case IId => exact opX_opds h
      case IVoid => simp at h
    case INSTR_Call => exact callX_opds (by simpa using h)
    all_goals simp at h
  · exact instrF3_opds h

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes in
theorem atomD5_of_opd {p : Prog} (hp : InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (lower p).m_definitions)
    {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp}
    {md : Equiv.Corr.VMd} (hi : ((id, i), md) ∈ vb.blk_code) {o : dtyp × exp dtyp}
    (ho : o ∈ Equiv.Corr.instrOpdsD i) :
    Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (lower p)) o.2 = true := by
  obtain ⟨d0, hd0, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd
  obtain ⟨rt, -, hbs, -⟩ := Equiv.Corr.FactsF6.defX6_parts (Equiv.Corr.FactsF6.defX6_of_inF6 hp hd0)
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hvb
  obtain ⟨b, hb, rfl⟩ := hvb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨-, rfl⟩, -⟩ := he
  have hbx := hbs b hb
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at hbx
  have hx := instrX_opds (hbx.1.2 _ hm).1
  rw [Equiv.Corr.LowerF4.globNamesD_lower]
  change Equiv.Corr.atomD5 (Equiv.Corr.FactsF6.envOf p).gl o.2 = true
  have key : ∀ o0 ∈ instrOpds i0, o.2 = ft_exp (typ_to_dtyp
      (List.flatMap type_defs_of (resolve_module_refs p))) o0.2 →
      Equiv.Corr.atomD5 (Equiv.Corr.FactsF6.envOf p).gl o.2 = true := by
    intro o0 ho0 he
    rw [he]
    exact Equiv.Corr.LowerF5.atomD5_ft (List.flatMap type_defs_of (resolve_module_refs p))
      _ o0.2 (Equiv.Corr.FactsF6.atomX_six (Equiv.Corr.FactsF6.envOf p).gl _ (hx o0 ho0))
  cases i0 with
  | INSTR_Op e =>
    simp only [resolve_instr, tfmap, Equiv.Corr.instrOpdsD] at ho
    rw [Equiv.Corr.LowerF3.opOpds_ft, List.mem_map] at ho
    obtain ⟨o0, ho0, rfl⟩ := ho
    exact key o0 ho0 (by simp [ft_exp.ftexp])
  | INSTR_Call f cargs anns obs =>
    simp only [resolve_instr, tfmap, Equiv.Corr.instrOpdsD] at ho
    have hm := Equiv.Corr.LowerF3.merge_callee_attrs_fst (callee_attrs p) f cargs anns
    simp only [List.map_map, List.mem_map, Function.comp] at ho
    obtain ⟨⟨a, at'⟩, ha, rfl⟩ := ho
    refine key a ?_ ?_
    · simp only [instrOpds]
      rw [← hm, List.mem_map]; exact ⟨_, ha, rfl⟩
    · simp
  | INSTR_Load ty p' anns =>
    simp only [resolve_instr, tfmap, Equiv.Corr.instrOpdsD, List.mem_singleton] at ho
    exact key p' (by simp [instrOpds]) (by rw [ho])
  | INSTR_Store v p' anns =>
    simp only [resolve_instr, tfmap, Equiv.Corr.instrOpdsD, List.mem_cons,
      List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact key v (by simp [instrOpds]) rfl
    · exact key p' (by simp [instrOpds]) rfl
  | _ => simp [resolve_instr, tfmap, Equiv.Corr.instrOpdsD] at ho

end Opds

/-! ## Evaluating an atom under `ArgvSealed` -/

section Atoms
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim.InstrF2 Equiv.Whole.RelF3 Vellvm.Semantics.VellvmIntegers Equiv.Whole.RelF4
open Equiv.Sim.VInstr Equiv.Whole.AidsDeep
set_option linter.unusedSimpArgs false

theorem float_lit_np (dt : dtyp) (f : float_syntax) (v : dvalue)
    (h : denote_float_syntax_as_float dt f = raise_ret v) : dvAids v = [] := by
  unfold denote_float_syntax_as_float at h
  eou_peel <;> subst h <;> rfl

theorem float_lit_deep (dt : dtyp) (f : float_syntax) (v : dvalue)
    (h : denote_float_syntax_as_float dt f = raise_ret v) : dvAidsDeep v = [] := by
  unfold denote_float_syntax_as_float at h
  eou_peel <;> subst h <;> rfl

theorem int_lit_deep (dt : dtyp) (n : int_syntax) (v : dvalue)
    (h : denote_int_syntax_as_int dt n = raise_ret v) : dvAidsDeep v = [] := by
  unfold denote_int_syntax_as_int at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h

theorem null_deep : dvAidsDeep (DVALUE_Base (DVALUE_Pointer null)) = [] := rfl

mutual
theorem keepS_atom5 (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD5 gl e = true) : KeepS ctx (denote_exp' (some dt) e) := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => rw [Equiv.Sim.Call.denote_exp'_global]; exact KeepS.gread ctx g
    | ID_Local x => rw [denote_exp'_local]; exact KeepS.lread ctx x
  | EXP_Integer n => rw [denote_exp'_int]; exact KeepS.eou ctx _
  | EXP_Float f => rw [Equiv.Sim.OpdF5.denote_exp'_float]; exact KeepS.eou ctx _
  | EXP_Bool b => cases b
                  · rw [denote_exp'_false]; exact KeepS.ret ctx _
                  · rw [denote_exp'_true]; exact KeepS.ret ctx _
  | EXP_Null => rw [Equiv.Sim.InstrF3.denote_exp'_null]; exact KeepS.ret ctx _
  | EXP_Zero_initializer => rw [denote_exp'_zero]; exact KeepS.eou ctx _
  | EXP_Undef => rw [denote_exp'_undef]; exact KeepS.ret ctx _
  | EXP_Poison => rw [denote_exp'_poison]; exact KeepS.ret ctx _
  | EXP_Struct es =>
    rw [denote_exp'_struct]
    exact KeepS.bind (keepS_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | EXP_Array es =>
    rw [denote_exp'_array]
    exact KeepS.bind (keepS_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | EXP_Vector es =>
    rw [denote_exp'_vector]
    exact KeepS.bind (keepS_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | EXP_Cstring es =>
    rw [denote_exp'_cstring]
    exact KeepS.bind (keepS_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
theorem keepS_atom5L (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD5L gl es = true) :
    KeepS ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  match es, h with
  | [], _ => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact KeepS.ret ctx _
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact KeepS.bind (keepS_atom5 ctx gl t e h.1.2) fun _ =>
      KeepS.bind (keepS_atom5L ctx gl es h.2) fun _ => KeepS.ret ctx _
end

mutual
theorem sealed_atom5 (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos) (hS : ArgvSealed q x)
    (dt : dtyp) (e : exp dtyp) (h : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true)
    (hm : ∀ y, ArgvBinding q x.top.bmap y → Equiv.Corr.mentionsD y e = false) (s1 : FusedS) (v : dvalue)
    (hev : TauTo (VRun ctx (denote_exp' (some dt) e) x.st) (Ret (s1, v))) :
    ∀ k ∈ dvAidsDeep v, ¬ ArgvHolder x k := by
  intro k ha
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global] at hev
      exact hS.2.2 g v (vrun_gread_ret hev) k ha
    | ID_Local y =>
      rw [denote_exp'_local] at hev
      intro hk
      have hb := hS.1 _ List.mem_cons_self y v (vrun_lread_ret hev) ⟨k, ha, hk⟩
      have := hm y hb
      simp [Equiv.Corr.mentionsD] at this
  | EXP_Integer n =>
    rw [denote_exp'_int] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [int_lit_deep _ _ _ hr] at ha; cases ha
  | EXP_Float f =>
    rw [Equiv.Sim.OpdF5.denote_exp'_float] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [float_lit_deep _ _ _ hr] at ha; cases ha
  | EXP_Bool b =>
    cases b
    · rw [denote_exp'_false] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; simp [dvAidsDeep] at ha
    · rw [denote_exp'_true] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; simp [dvAidsDeep] at ha
  | EXP_Null =>
    rw [Equiv.Sim.InstrF3.denote_exp'_null] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    rw [null_deep] at ha; cases ha
  | EXP_Zero_initializer =>
    rw [denote_exp'_zero] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [deep_default _ _ hr] at ha; cases ha
  | EXP_Undef => rw [denote_exp'_undef] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; rw [deep_poison] at ha; cases ha
  | EXP_Poison => rw [denote_exp'_poison] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; rw [deep_poison] at ha; cases ha
  | EXP_Struct es =>
    rw [denote_exp'_struct] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := deep_canon ha
    exact sealed_atom5L ctx q x hS es (by simpa [Equiv.Corr.atomD5] using h)
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hm y hy) s' vs h1 w hw k ha
  | EXP_Array es =>
    rw [denote_exp'_array] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := deep_canon ha
    exact sealed_atom5L ctx q x hS es (by simpa [Equiv.Corr.atomD5] using h)
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hm y hy) s' vs h1 w hw k ha
  | EXP_Vector es =>
    rw [denote_exp'_vector] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := deep_canon ha
    exact sealed_atom5L ctx q x hS es (by simpa [Equiv.Corr.atomD5] using h)
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hm y hy) s' vs h1 w hw k ha
  | EXP_Cstring es =>
    rw [denote_exp'_cstring] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    simp only [dvAidsDeep] at ha
    obtain ⟨w, hw, ha⟩ := mem_dvAidsDeepL_iff.1 ha
    exact sealed_atom5L ctx q x hS es (by simpa [Equiv.Corr.atomD5] using h)
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hm y hy) s' vs h1 w hw k ha
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
theorem sealed_atom5L (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos) (hS : ArgvSealed q x)
    (es : List (dtyp × exp dtyp)) (h : Equiv.Corr.atomD5L (Equiv.Corr.globNamesD q) es = true)
    (hm : ∀ y, ArgvBinding q x.top.bmap y → Equiv.Corr.mentionsDL y es = false)
    (s1 : FusedS) (vs : List dvalue)
    (hev : TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) x.st)
      (Ret (s1, vs))) :
    ∀ w ∈ vs, ∀ k ∈ dvAidsDeep w, ¬ ArgvHolder x k := by
  match es, h with
  | [], _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    intro w hw; cases hw
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s', a, h1, h2⟩ := vrun_bind_ret hev
    have hs' := keepS_atom5 ctx _ t e h.1.2 _ _ _ h1; subst hs'
    obtain ⟨s'', as, h3, h4⟩ := vrun_bind_ret h2
    obtain ⟨rfl, -⟩ := vrun_ret_ret h4
    have hm' : ∀ y, ArgvBinding q x.top.bmap y →
        Equiv.Corr.mentionsD y e = false ∧ Equiv.Corr.mentionsDL y es = false := fun y hy => by
      simpa [Equiv.Corr.mentionsDL] using hm y hy
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact sealed_atom5 ctx q x hS t e h.1.2 (fun y hy => (hm' y hy).1) _ _ h1
    · exact sealed_atom5L ctx q x hS es h.2 (fun y hy => (hm' y hy).2) _ _ h3 w hw
end

end Atoms

/-- **Evaluation under `ArgvSealed`**: an F5 atom (`atomD5`, the operands of F6's instructions:
`atomD5_of_opd`) that mentions no `argv` binding of the top frame evaluates, at a sealed position,
to a value with no `ArgvHolder` aid (`argv`'s or the bottom frame's varargs block's). -/
theorem argvSealed_eval {q : mcfg dtyp} {F : FTab} {x : VPos} {dt : dtyp} {e : exp dtyp}
    {v : dvalue} (h : ArgvSealed q x) (ha : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true)
    (hm : ∀ y, ArgvBinding q x.top.bmap y → Equiv.Corr.mentionsD y e = false)
    (he : EvalTo F (some dt) e x.st v) : ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ¬ ArgvHolder x k :=
  sealed_atom5 _ q x h dt e ha hm _ v (Equiv.Whole.RunHypF3Reach.RunsTo.vrun he)

/-- **An operand of an instruction mentions only what the instruction mentions.** -/
theorem mentionsD_of_instrOpdsD {y : raw_id} {i : instr dtyp} {o : dtyp × exp dtyp}
    (ho : o ∈ Equiv.Corr.instrOpdsD i) (hi : Equiv.Corr.instrMentionsD y i = false) :
    Equiv.Corr.mentionsD y o.2 = false := by
  have hL : ∀ {l : List (dtyp × exp dtyp)}, Equiv.Corr.mentionsDL y l = false → o ∈ l →
      Equiv.Corr.mentionsD y o.2 = false := by
    intro l hl ho
    induction l with
    | nil => cases ho
    | cons a r ih =>
      simp only [Equiv.Corr.mentionsDL, Bool.or_eq_false_iff] at hl
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hl.1
      · exact ih hl.2 ho
  cases i with
  | INSTR_Op e =>
    cases e <;> simp only [Equiv.Corr.instrOpdsD, Equiv.Corr.opOpdsD, List.mem_cons, List.mem_nil_iff,
      or_false] at ho <;>
      simp only [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hi <;>
      first
        | (rcases ho with rfl | rfl <;> simp_all)
        | (rcases ho with rfl | rfl | rfl <;> simp_all)
        | (subst ho; simp_all)
        | (rcases ho with rfl | ho; · exact hi.1
           exact hL hi.2 ho)
  | INSTR_Call f args _ _ =>
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at hi
    have := hi.2 a ha
    simpa using this
  | INSTR_Load _ p _ =>
    simp only [Equiv.Corr.instrOpdsD, List.mem_singleton] at ho
    subst ho; exact hi
  | INSTR_Store v p _ =>
    simp only [Equiv.Corr.instrOpdsD, List.mem_cons, List.mem_nil_iff, or_false] at ho
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at hi
    rcases ho with rfl | rfl
    · exact hi.1
    · exact hi.2
  | _ => simp [Equiv.Corr.instrOpdsD] at ho

/-! ## Rule 6 -/

namespace Examples

/-- A Vellvm state with empty memory and the local frame `l`. -/
def stL (l : Vellvm.Semantics.Handlers.Local.local_env) : FusedS :=
  (⟨empty_memory_stack, (initial_state : Equiv.Bridge.VState).state_provenance⟩,
    ((Vellvm.Semantics.Handlers.Stack.Build_stack_frame l none none, []), Maps.empty))

/-- The position with top frame `fr`, no caller and state `s`. -/
def posAt (fr : VFrm) (s : FusedS) : VPos := ⟨fr, [], s, fun _ => none⟩

/-- `argv`'s pointer, `(8, {1})` (Vellvm's `build_main_args`). -/
def argvPtr : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))

theorem lookup_empty (y : raw_id) : Maps.lookup y (Maps.empty : rmap dvalue) = none :=
  Std.TreeMap.getElem?_emptyc

/-- **Instance**: an empty state (no binding, no byte, no global) is sealed, at any program and
frame. -/
theorem argvSealed_empty (q : mcfg dtyp) (fr : VFrm) : ArgvSealed q (posAt fr (stL Maps.empty)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fs hfs y v hv
    simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, posAt, List.map_nil, List.mem_singleton] at hfs
    subst hfs
    simp [stL, Equiv.Sim.VInstr.locals, lookup_empty] at hv
  · intro a mb aid hr
    have : read_byte_raw_mem (vmem (stL Maps.empty).1) a = none := Std.TreeMap.getElem?_emptyc
    change read_byte_raw_mem (vmem (stL Maps.empty).1) a = _ at hr
    rw [this] at hr; cases hr
  · intro g v hv
    change Maps.lookup g (Maps.empty : rmap dvalue) = some v at hv
    rw [lookup_empty] at hv; cases hv

/-- `x` with one `BYTE_Pointer` byte to `argvPtr`, in allocation `3`, written at address `0`. -/
def argvByte (x : VPos) : VPos :=
  { x with st := ({ x.st.1 with state_memory_stack := { x.st.1.state_memory_stack with
      Memory_stack_memory := set_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory
        (Z.ofInt 0) (BYTE_Pointer (Z.ofInt 8, some [N.ofNat 1]) 0,
          some (N.ofNat 3)) } }, x.st.2) }

/-- **Mutation** (memory clause): one byte of allocation `3` (not `argv`'s, and no frame has a
varargs block) pointing into `argv`'s array breaks `ArgvSealed`. -/
theorem not_argvSealed_byte (q : mcfg dtyp) (fr : VFrm) (hva : fr.va = none) :
    ¬ ArgvSealed q (argvByte (posAt fr (stL Maps.empty))) := by
  rintro ⟨-, h, -⟩
  refine h (Z.ofInt 0) (BYTE_Pointer (Z.ofInt 8, some [N.ofNat 1]) 0) (some (N.ofNat 3)) ?_ ?_ (N.ofNat 1) ?_
    (.inl (.inl rfl))
  · simp only [argvByte, vmem, read_byte_raw_mem, set_byte_raw_mem, Equiv.Bridge.IM_find_add', ite_true]
  · rintro k hk (hA | ⟨va, hv, -⟩)
    · cases hk; rcases hA with hA | hA <;> exact absurd hA (by decide)
    · simp [mainVa, argvByte, posAt, hva] at hv
  · simp [Equiv.Whole.GlueF4.mbAids, Equiv.Bridge.VPtr.aid?]

/-- **Instance** (memory clause): the same byte, when allocation `3` is the
bottom frame's varargs block (`mainVa`, where `VMainEntry` stores `mainArgs`), is sealed. -/
theorem argvSealed_vaByte (q : mcfg dtyp) (fr : VFrm)
    (hva : fr.va = some (Z.ofInt 16, some [N.ofNat 3])) :
    ArgvSealed q (argvByte (posAt fr (stL Maps.empty))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fs hfs y v hv
    simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, argvByte, posAt, List.map_nil,
      List.mem_singleton] at hfs
    subst hfs
    simp [stL, Equiv.Sim.VInstr.locals, lookup_empty] at hv
  · intro a mb aid hr hn
    by_cases ha : a = Z.ofInt 0
    · subst ha
      simp only [argvByte, vmem, read_byte_raw_mem, set_byte_raw_mem, Equiv.Bridge.IM_find_add',
        ite_true, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact absurd (.inr ⟨(Z.ofInt 16, some [N.ofNat 3]), by simp [mainVa, argvByte, posAt, hva], rfl⟩)
        (hn (N.ofNat 3) rfl)
    · have : read_byte_raw_mem (vmem (argvByte (posAt fr (stL Maps.empty))).st.1) a = none := by
        simp only [argvByte, vmem, read_byte_raw_mem, set_byte_raw_mem, Equiv.Bridge.IM_find_add',
          Ne.symm ha, ite_false]
        exact Std.TreeMap.getElem?_emptyc
      rw [this] at hr; cases hr
  · intro g v hv
    change Maps.lookup g (Maps.empty : rmap dvalue) = some v at hv
    rw [lookup_empty] at hv; cases hv

open Equiv.Corr.FragmentF3Examples (argcL argvL)

/-- `mainargs.ll`'s `@main`. -/
def maD : definition dtyp (cfg dtyp) := Equiv.Corr.FragmentF3Examples.mainArgs.m_definitions.head!

/-- A frame of `mainargs.ll`'s `@main`. -/
def maFr : VFrm := ⟨ocfg_map (blks (df_instrs maD)), none, init (df_instrs maD), [], maD.df_instrs.blks.head!.blk_term⟩

theorem argvOf_maD : Equiv.Corr.argvOf maD = some argvL := by decide +kernel

theorem argcL_ne_argvL : argcL ≠ argvL := by decide +kernel

theorem ma_defs : Equiv.Corr.FragmentF3Examples.mainArgs.m_definitions = [maD] := by
  unfold maD Equiv.Corr.FragmentF3Examples.mainArgs; rfl

theorem maD_mem : maD ∈ Equiv.Corr.FragmentF3Examples.mainArgs.m_definitions := by
  rw [ma_defs]; exact List.mem_singleton_self _

/-- **Instance** (locals clause): `argv`'s pointer bound to `%argv` in `@main`'s frame is sealed
(`ArgvBinding`). -/
theorem argvSealed_argvBinding :
    ArgvSealed Equiv.Corr.FragmentF3Examples.mainArgs
      (posAt maFr (stL (Maps.add argvL argvPtr Maps.empty))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fs hfs y v hv _
    simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, posAt, List.map_nil, List.mem_singleton] at hfs
    subst hfs
    simp only [stL, Equiv.Sim.VInstr.locals, Equiv.Sim.RMLaw.lookup_add, lookup_empty] at hv
    split at hv
    · subst y; exact ⟨maD, maD_mem, rfl, argvOf_maD⟩
    · cases hv
  · intro a mb aid hr
    have : read_byte_raw_mem (vmem (stL (Maps.add argvL argvPtr Maps.empty)).1) a = none :=
      Std.TreeMap.getElem?_emptyc
    change read_byte_raw_mem (vmem (stL (Maps.add argvL argvPtr Maps.empty)).1) a = _ at hr
    rw [this] at hr; cases hr
  · intro g v hv
    change Maps.lookup g (Maps.empty : rmap dvalue) = some v at hv
    rw [lookup_empty] at hv; cases hv

/-- **Mutation** (locals clause): the same pointer bound to `%argc` breaks `ArgvSealed`; only `argv`'s
own parameter is exempt. -/
theorem not_argvSealed_argcBinding :
    ¬ ArgvSealed Equiv.Corr.FragmentF3Examples.mainArgs
      (posAt maFr (stL (Maps.add argcL argvPtr Maps.empty))) := by
  rintro ⟨h, -, -⟩
  obtain ⟨d, hd, -, hy⟩ := h _ List.mem_cons_self argcL argvPtr
    (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
    ⟨N.ofNat 1, by simp [argvPtr, Equiv.Whole.AidsDeep.dvAidsDeep, Equiv.Bridge.VPtr.aid?], .inl (.inl rfl)⟩
  have hd' : d = maD := by
    rw [ma_defs] at hd; exact List.mem_singleton.mp hd
  subst hd'
  rw [argvOf_maD] at hy
  exact argcL_ne_argvL (Option.some.inj hy).symm

/-- The empty state with one global `g` bound to `argvPtr`. -/
def stG (g : raw_id) : FusedS :=
  ((stL Maps.empty).1, ((stL Maps.empty).2.1, Maps.add g argvPtr Maps.empty))

/-- **Mutation** (globals clause): a global holding `argv`'s pointer breaks `ArgvSealed`. -/
theorem not_argvSealed_global (q : mcfg dtyp) (fr : VFrm) (g : raw_id) :
    ¬ ArgvSealed q (posAt fr (stG g)) := by
  rintro ⟨-, -, h⟩
  exact h g argvPtr (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (N.ofNat 1)
    (by simp [argvPtr, Equiv.Whole.AidsDeep.dvAidsDeep, Equiv.Bridge.VPtr.aid?]) (.inl (.inl rfl))


/-! ### `EntrySealedP` (the premise `hS0` of `argvSealed_entry`) -/

open Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4

def maQ := lower Equiv.FragmentXExamples.mainArgsP
def maDecl : declaration dtyp := (maQ.m_definitions[0]!).df_prototype
set_option maxRecDepth 100000 in
theorem maQ_eD : maQ.m_declarations ++ maQ.m_definitions.map df_prototype = [maDecl] := by
  have h1 : maQ.m_declarations.length = 0 := by unfold maQ; decide +kernel
  have h2 : maQ.m_definitions.length = 1 := by unfold maQ; decide +kernel
  unfold maDecl
  match e1 : maQ.m_declarations, e2 : maQ.m_definitions, h1, h2 with
  | [], [d], _, _ => rfl
set_option maxRecDepth 100000 in
theorem maQ_glob : maQ.m_globals = [] := by
  have : maQ.m_globals.length = 0 := by unfold maQ; decide +kernel
  exact List.eq_nil_of_length_eq_zero this
set_option maxRecDepth 100000 in
theorem maQ_ba : mcfg_block_addresses maQ = [] := by
  have : (mcfg_block_addresses maQ).length = 0 := by unfold maQ; decide +kernel
  exact List.eq_nil_of_length_eq_zero this
set_option maxRecDepth 100000 in
theorem maDecl_name : dc_name maDecl = Name (string.ofString "main") := by unfold maDecl maQ; decide +kernel

open Equiv.Whole.ArgvSealedF6 Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.InterpretationStack
open Equiv.Whole.RelF6 (ArgvAid)

def ptrT : dtyp := DTYPE_Base DTYPE_Pointer

set_option maxRecDepth 100000 in
/-- `build_global_environment` on `mainargs.ll`: one pointer slot for `@main`, nothing else. -/
theorem genv_ma (s1 : FusedS) :
    TopRet (build_global_environment maQ) s1 (allocBind s1 (Name (string.ofString "main")) ptrT) () := by
  unfold build_global_environment
  rw [maQ_eD, maQ_ba, maQ_glob]
  have hd : TopRet (allocate_declarations [maDecl]) s1 (allocBind s1 (Name (string.ofString "main")) ptrT) () := by
    unfold allocate_declarations allocate_declaration; simp only [Vellvm.Utils.ListUtil.loop_monad]
    rw [maDecl_name]
    have hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (Name (string.ofString "main")) = false := by
      decide +kernel
    simp only [hi, Bool.false_eq_true, ite_false]
    exact TopRet.seq (TopRet.seq (TopRet.alloca _ 1 none s1 rfl) (TopRet.gwrite _ _ _)) (TopRet.ret () _)
  generalize allocBind s1 (Name (string.ofString "main")) ptrT = s2 at hd ⊢
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) s2 s2 () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have r1 : TopRet (allocate_globals []) s2 s2 () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  have r2 : TopRet (initialize_globals []) s2 s2 () := by
    unfold initialize_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  exact TopRet.seq hd (TopRet.seq r0 (TopRet.seq r1 r2))

def argvO : Option N → Bool
  | some k => k == N.ofNat 1 || k == N.ofNat 2
  | none => false

theorem a4_owners : (Vellvm.Utils.IntMaps.IM.elements (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4)).all
    (fun p => argvO p.2.2) = true := by decide +kernel

theorem a4_read {z : Z} {b : byte}
    (h : read_byte_raw_mem (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4) z = some b) :
    ∃ w, b.2 = some w ∧ ArgvAid w := by
  have hm : ((z, b) : Vellvm.Utils.IntMaps.IM.key × _) ∈
      Std.TreeMap.toList (cmp := Vellvm.Utils.IntMaps.IM.cmp) (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4) :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.2 h
  have := List.all_eq_true.1 a4_owners _ hm
  revert this
  obtain ⟨mb, o⟩ := b
  cases o with
  | none => simp [argvO]
  | some w =>
    intro hw
    refine ⟨w, rfl, ?_⟩
    simp only [argvO, Bool.or_eq_true, beq_iff_eq] at hw
    exact hw

theorem ptr_bytes_noAids : ∀ mb ∈ Vellvm.Utils.ListUtil.concat_acc
    (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes ptrT)), Equiv.Whole.GlueF4.mbAids mb = [] := by
  decide +kernel

theorem a4_prov : Equiv.Ops.MemInvVOnlyExamples.a4.state_provenance.toNat = 2 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Instance** (`EntrySealedP`): on `mainargs.ll`
(`i32 @main(i32 %argc, ptr %argv)`, no globals), every `VPre` state is sealed. `build_main_args`'
bytes are all `argv`'s (ids 1 and 2, kernel evaluation of `a4`), `@main`'s slot holds poison, and
`@main`'s genv pointer has id 3 = the provenance counter. -/
theorem entrySealedP_mainArgs : EntrySealedP Equiv.FragmentXExamples.mainArgsP := by
  intro s0 hV
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1' h1
  obtain ⟨rfl, -⟩ := TopRet_det h2 (genv_ma s1')
  have hprov := allocBind_prov s1' (Name (string.ofString "main")) ptrT
  rw [h4, a4_prov] at hprov
  have hnil : ∀ x, Maps.lookup x s1'.2.2 = none := fun x => hA.2.2.2.1 x (by simp)
  have hpa : (Vellvm.Semantics.Interfaces.Provenance.next_provenance s1'.1.state_provenance).toNat = 3 := by
    exact hprov
  have hna : ∀ k : N, k.toNat = 3 → ¬ ArgvAid k := by
    rintro k hk (rfl | rfl) <;> exact absurd hk (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro z b hz
    change read_byte_raw_mem (Equiv.Ops.memV (allocBind s1' _ ptrT).1) z = _ at hz
    unfold allocBind at hz; simp only at hz
    rw [read_alloc] at hz
    split at hz
    · cases hz; exact ⟨_, rfl⟩
    · rw [h4] at hz; obtain ⟨w, hw, -⟩ := a4_read hz; exact ⟨w, hw⟩
  · intro z mb w hz hw k hk
    change read_byte_raw_mem (Equiv.Ops.memV (allocBind s1' _ ptrT).1) z = _ at hz
    unfold allocBind at hz; simp only at hz
    rw [read_alloc] at hz
    split at hz
    · cases hz
      rw [ptr_bytes_noAids _ (List.getElem_mem _)] at hk; cases hk
    · rw [h4] at hz; obtain ⟨w', hw', ha⟩ := a4_read hz; cases hw'; exact absurd ha hw
  · intro g v hv k hk
    by_cases hg : g = Name (string.ofString "main")
    · subst hg
      rw [Equiv.Ops.MemInvInitF4.lookup_allocBind_self] at hv
      cases hv
      simp only [Equiv.Whole.AidsDeep.dvAidsDeep, Equiv.Bridge.VPtr.aid?, Option.toList,
        List.mem_singleton] at hk
      subst hk
      exact ⟨hna _ hpa, by omega⟩
    · rw [Equiv.Ops.MemInvInitF4.lookup_allocBind_ne _ _ (Ne.symm hg), hnil] at hv; cases hv

theorem inF6_mainArgs : Equiv.Fragment.InF6 Equiv.FragmentXExamples.mainArgsP := by decide +kernel

/-- **Mutation** (`EntrySealed`'s globals clause): the empty state with a global bound to `argv`'s
pointer is not sealed. -/
theorem not_entrySealed_global (g : raw_id) : ¬ EntrySealed (stG g) := by
  rintro ⟨-, -, h⟩
  exact (h g argvPtr (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (N.ofNat 1)
    (by simp [argvPtr, Equiv.Whole.AidsDeep.dvAidsDeep, Equiv.Bridge.VPtr.aid?])).1 (.inl rfl)

/-- The empty state with one byte at address `0`, owned by allocation `3` (not `argv`'s), holding a
pointer into `argv`'s array (`argvByte`'s byte). -/
def stB : FusedS := (argvByte (posAt maFr (stL Maps.empty))).st

theorem stB_read (a : Z) (b : Vellvm.Semantics.MemoryBytes.memory_byte × Option N)
    (h : read_byte_raw_mem (vmem stB.1) a = some b) :
    a = Z.ofInt 0 ∧ b = (BYTE_Pointer (Z.ofInt 8, some [N.ofNat 1]) 0, some (N.ofNat 3)) := by
  by_cases ha : a = Z.ofInt 0
  · subst ha
    simp only [stB, argvByte, posAt, vmem, read_byte_raw_mem, set_byte_raw_mem,
      Equiv.Bridge.IM_find_add', ite_true, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · have : read_byte_raw_mem (vmem stB.1) a = none := by
      simp only [stB, argvByte, posAt, vmem, read_byte_raw_mem, set_byte_raw_mem,
        Equiv.Bridge.IM_find_add', Ne.symm ha, ite_false]
      exact Std.TreeMap.getElem?_emptyc
    rw [this] at h; cases h

/-- **Mutation** (`EntrySealed`'s byte clause): a byte owned by
allocation `3` (outside `argv`'s blocks) that holds `argv`'s allocation id `1`. The ownership and
globals clauses hold; only the byte clause fails. -/
theorem not_entrySealed_byte :
    (∀ (a : Z) (b : Vellvm.Semantics.MemoryBytes.memory_byte × Option N),
      read_byte_raw_mem (vmem stB.1) a = some b → ∃ w, b.2 = some w) ∧
    (∀ (g : raw_id) (v : dvalue), Maps.lookup g stB.2.2 = some v → False) ∧
    ¬ EntrySealed stB := by
  refine ⟨fun a b h => ⟨_, ((stB_read a b h).2 ▸ rfl : b.2 = some (N.ofNat 3))⟩, ?_, ?_⟩
  · intro g v hv
    change Maps.lookup g (Maps.empty : rmap dvalue) = some v at hv
    rw [lookup_empty] at hv; cases hv
  · rintro ⟨-, h, -⟩
    exact (h (Z.ofInt 0) (BYTE_Pointer (Z.ofInt 8, some [N.ofNat 1]) 0) (N.ofNat 3)
      (by simp only [stB, argvByte, posAt, vmem, read_byte_raw_mem, set_byte_raw_mem,
        Equiv.Bridge.IM_find_add', ite_true])
      (by rintro (h | h) <;> exact absurd h (by decide)) (N.ofNat 1)
      (by simp [Equiv.Whole.GlueF4.mbAids, Equiv.Bridge.VPtr.aid?])).1 (.inl rfl)

/-- The empty state with provenance counter `2` (as after `build_main_args`) and one global `g`
bound to a pointer of allocation `3 = counter + 1`, the id `@main`'s varargs block gets next. -/
def stV (g : raw_id) : FusedS :=
  ({ (stL Maps.empty).1 with state_provenance := N.ofNat 2 },
    ((stL Maps.empty).2.1, Maps.add g (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 3])))
      Maps.empty))

/-- **Mutation** (`EntrySealed`'s `≤ counter` bound): a global holding a
pointer to allocation `counter + 1`. The memory is empty (ownership and byte clauses hold), and the
global's ids are not `ArgvAid`s; only the bound fails. It is the bound `argvSealed_entry` uses
(`hlow`): `counter + 1` is `@main`'s varargs aid, an `ArgvHolder` at entry. -/
theorem not_entrySealed_counter (g : raw_id) :
    (∀ a, read_byte_raw_mem (vmem (stV g).1) a = none) ∧
    (∀ (g' : raw_id) (v : dvalue), Maps.lookup g' (stV g).2.2 = some v →
      ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ¬ ArgvAid k) ∧
    ¬ EntrySealed (stV g) := by
  refine ⟨fun a => Std.TreeMap.getElem?_emptyc, ?_, ?_⟩
  · intro g' v hv k hk
    by_cases hg : g' = g
    · subst hg
      simp only [stV, Equiv.Sim.RMLaw.lookup_add_eq, Option.some.injEq] at hv
      subst hv
      simp only [Equiv.Whole.AidsDeep.dvAidsDeep, Equiv.Bridge.VPtr.aid?, Option.toList,
        List.mem_singleton] at hk
      subst hk
      rintro (h | h) <;> exact absurd h (by decide)
    · simp only [stV] at hv
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hg), lookup_empty] at hv; cases hv
  · rintro ⟨-, -, h⟩
    have := (h g _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (N.ofNat 3)
      (by simp [Equiv.Whole.AidsDeep.dvAidsDeep, Equiv.Bridge.VPtr.aid?])).2
    exact absurd this (by simp [stV]; decide)

/-- **Control** (the `InF6` premise, through `argvUnused`): `argv_load.ll` reads `%argv` and is not in
F6, so `argvSealed_opd` does not apply to its `%argv` operand. -/
theorem not_inF6_argvLoad : ¬ Equiv.Fragment.InF6 Equiv.FragmentXExamples.argvLoadP :=
  fun h => Equiv.FragmentXExamples.not_inF6fr_argvLoad h.inF6fr

end Examples

end Equiv.Whole.ArgvSealedF6
