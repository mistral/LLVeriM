import Equiv.Whole.F5
import Equiv.Whole.FnF4Defs
import Equiv.Ops.FloatOracleList
import Equiv.FragmentXMono
import Equiv.Sim.OpdF5

/-!
# The flagship theorem for F6: statement, machine, run hypotheses, witness oracle

**Status: proved**:
`GlueF6FullParts.equiv_F6F : F6Full.equiv_F6F_stmt` (GlueF6FullParts.lean:330), and
`F6Full.equiv_F6F_iff : equiv_F6F_stmt ↔ F6.equiv_F6_stmt` is `Iff.rfl` (F6Full.lean:64); axioms
propext, Classical.choice, Quot.sound. The argc premise is dropped by `equiv_F6F_noArgc`
(ArgvStrSimTopLeaves.lean:143).

`equiv_F6_stmt` is the statement of `equiv_F6` as a `Prop`.
This file states it and proves nothing about it; the proof is the one above, in other files. No
statement here is assumed anywhere, and `main` has no `sorry`.

```
equiv_F6 : InF6 p → CorrP p m → FileOk file → ArgcFileOk m file → RunHypF6 p →
  ∃ f args, startL m file = some (f, args) ∧
    ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6 p m file)))
```

* **Notion: E3 with the witness named** (`equiv_F6_stmt.E3`). LLVM2Lean's addresses are the
  oracle's (`Mem.place`); Vellvm's are its bump allocator's. E1/E2 fail on any program that
  observes an address (D-0020: `ptrtoint`, a pointer stored and read back as an integer).
  `oracleOf6` answers each placement with Vellvm's address for the same block, so `AddrAgree` holds
  along the run; NaN picks with Vellvm's candidate (F5's `pickAns`); `allocSucceeds` with `0`.
* **`equiv_F6a_stmt`**: the same over `InF6a` (`InF6` plus `noIntToPtr`), the first proof's
  headline (`equiv_F6_stmt.F6a`).
* **Coverage statements**: `runHypF6_of_F4_stmt`, `runHypF6_of_F5_stmt`, with
  `CorrP`, `AddrAdmissible`, `NoWildAccess` and `NoDanglingObs` as premises (F4's run hypotheses admit
  a load through `null` and a use-after-free, `F6CoverageCex`); `StoreInRange`, `NoUnnamedAddrObs`,
  `NoPtrMix` and `NoInboundsWild` are derived. Clause 7 is derived only for F4/F5
  (`F6Cover.noInboundsWild_F45`) and on F6a (`noInboundsWild_of_F6a_proof`); on full F6, with
  `inttoptr`, it is an assumption.
* **Clause 7, `NoInboundsWild`**: no reached `inbounds` gep off a nonzero
  wildcard base (D-0007 case B). It is the last conjunct of `RunHypF6`; `RunHypF6₇` is the text
  before it. On F6a it is a theorem
  (`F6FullNoInbF6a.noInboundsWild_of_F6a_proof`), so F6a's headline over `RunHypF6₇` holds
  (`HeadlineF6NoInb.equiv_F6a_run7`).
* **`oracleOf6 p m file`**: `initAns6` (globals, functions, declarations by name at Vellvm's entry
  environment; label blocks `0`; `argv`'s two reads in the reserved region at `argvLow`), then
  `runAns6` of `Rq6` over Vellvm's run
  in F6's machine (`VStep6`) from the entry (`Entry6`, chosen). `Req6` embeds F5's `FOracle.Req`
  with `.place c`; `ReadsTo6`/`runAns6` copy `RelF5Reads.ReadsTo`/`oracleRun`.

**Open points** (each also at its definition):
1. Sizes (`pad_gap_eq.ll`): `PlaceOk` reads Vellvm's live bytes, so
   `AddrAdmissible` now excludes every `alloca` and global whose LLVM2Lean `allocSize` is not
   Vellvm's `Store_size` (D-0026: `i24`, `<3 x i8>`, …). Without that, an earlier block's LLVM2Lean
   padding could hold Vellvm's next block and the statement would be false. A finer clause (track
   LLVM2Lean's ranges) is possible later; this one is the simple sound form.
2. `argv` (`argv_alloca.ll`): not at Vellvm's blocks; `oracleOf6` puts LLVM2Lean's two blocks in
   a reserved region at `argvLow = 2^46`, and `AddrAdmissible` keeps every Vellvm placement below it.
3. `BadWild` is coarse: every access through a pointer
   with no single allocation id is excluded, the wildcard (`inttoptr`) and the empty provenance (a
   `load ptr` of integer bytes, which is in F6a) alike. The finer "inside one live block" exception
   was unsound: LLVM2Lean resolves an `inttoptr` against the integer's *contributor*, so
   `inttoptr (ptrtoint a + k)` landing in another live block is *unsupported* there and defined in
   Vellvm (`i2p_contrib.ll`). The `inttoptr` round trips that do agree (`wild_inside.ll`,
   `wild_inbounds.ll`) are therefore mutations.
4. The request type and run oracle are local (`Req6`, `runAns6`).
5. N2: no answer is `1` (`Req6.Ok`); `PlaceOk` excludes a Vellvm address `1` (`c ≠ 1`), so every
   `.place` answer of `oracleOf6` is `Ok` (vacuous in practice: Vellvm places from 8 up).
6. N3: `CallPin` in `Reach6` (below).
7. The reuse case of a dangling pointer (Vellvm UB by provenance, LLVM2Lean `reusedRead`
   *unsupported*) is excluded by `NoDanglingObs`.
8. Library calls need no `BadWild`/`BadDangling` arm: F6's `puts` takes a module global
   (`libArgsOkD`, `EXP_Ident`) and `free` is `FreeOk`'s. `NoUnnamedAddrObs` counts
   only constant `unnamed_addr` globals, as LLVM2Lean does; its null filter is syntactic, a
   conservative over-exclusion. `puts`'s string read is an observation, though: a string byte that
   is an `unnamed_addr` pointer's byte is printed by Vellvm and refused by LLVM2Lean's `readCStr`
   (*unsupported*; `pg_uainit`, `f6/unnamed_puts.ll`), so `BadUnnamedObs` has a
   third arm, `BadUnnamedPuts`.
9. `nofree` (`nofree_free.ll`): F6 drops F4's syntactic `freeOk` only
   in a module with no `nofree` definition (`FragX.noNofreeDef`, a fragment clause). A `nofree`
   function freeing a block older than its call is UB in LLVM2Lean (`StG.fnNofreeOnly`) and defined
   in Vellvm (D-0023); `FreeOk` does not see it. With a `nofree` definition, F6 keeps `freeOk`.
10. Mixed pointer bytes: a `load` of a `ptr` leaf over bytes that carry pointer bits but are
   not one pointer's eight in order (`foreign_int.ll` in F6a, `nullmix.ll`) gives Vellvm a
   `nil_prov` address and LLVM2Lean
   *unsupported* (`addrRead`), at every oracle. An access through it is `BadWild`; a `ptrtoint`/`icmp`
   of it was not excluded, so `NoPtrMix` (clause 6) is new. It reads the loaded bytes only, as
   LLVM2Lean's `Fixed.leafHidesAddr` does.
11. Pun pointers stored back (`nullpun.ll`): a `load ptr` of integer bytes gives Vellvm a
   `nil_prov` pointer whose later `store` writes `BYTE_Pointer`
   bytes, where LLVM2Lean writes integer bytes. A 4-byte `memcpy` of `null`'s bytes over them is one
   pointer's eight bytes to Vellvm and mixed fragments to LLVM2Lean (*unsupported*). Arm 1 cannot see
   that on Vellvm's state, so `NoPtrMix`'s arm 2 (`BadIntPtrLoad`) excludes the pun `load ptr` itself.
   It is conservative: puns only compared (`ptrmix_intbytes.ll`, `pun_noderef.ll`) are excluded too.

* **Machine: `Reach6`.** It is `GlueF4.Reach4` with `VStep4`'s `VStep` alternative strengthened
  by `RunHypF3.CallPin`: at a `call` head, the next position is the
  entry of the definition the instruction names (`@f`, `dc_name`), with the instruction's own
  operands evaluated in `x.st`. F6 still has no indirect call (`Fragment.callOk`: `@f` only), but
  it makes function addresses observable and storable (`ptrtoint`, pointers in memory), so the
  callee/operand link is stated, not inferred from `TauTo`. `CallPin` only shrinks the machine,
  so `Reach6 ⊆ Reach4` (`reach4_of_reach6`) and F4's six clauses carry over
  (`runHypF4At_reach6`).
* **Run hypotheses: `RunHypF6`.** F4's six clauses over `Reach6` (`FnF4.RunHypF4At`, the same
  definitions, not copies), and six new clauses, each `∀ F x, Reach6 p F x → ¬ BadX`:
  1. `AddrAdmissible` (`BadPlace`, `BadPlaceInit`): Vellvm's address for each new block is one
     LLVM2Lean's `Mem.place` returns for that answer.
  2. `StoreInRange` (`BadStoreRange`, D-0045-b; `BadPtrIntRange`, its `ptrtoint` variant).
  3. `NoWildAccess` (`BadWild`, D-0038).
  4. `NoUnnamedAddrObs` (`BadUnnamedObs`: a `ptrtoint`/`icmp`, a non-`ptr` load, or a `puts`
     string read (`BadUnnamedPuts`) of an `unnamed_addr` pointer's address).
  5. `NoDanglingObs` (`BadDangling`, narrowed to accesses).
  6. `NoPtrMix` (`BadPtrMix`): no `ptr` leaf loaded over bytes that are not one pointer's eight in
     order: arm 1 `BadFragPtrLoad` (pointer bytes, mixed) or arm 2 `BadIntPtrLoad` (no pointer bytes).
* **Pointer puns (D-0020)**: no clause (`AddrAgree`); pun `load ptr` of integer
  bytes: clause 6 arm 2.
-/

namespace Equiv.Whole.F6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap)
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos VStep EvalTo VMainEntry ptrOf CallPin headAccess
  nextAddr declAlign AllocaCount)
open Equiv.Whole.GlueF4 (NoLibHead LibHeadOK LibCallStep EntryPinF4 GenvPin PinF4 VStep4 VSteps4
  Reach4 headStore headMalloc mallocAlign headMemIntr intrAccesses headFree logG)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## F6's run machine -/

/-- **A step of F6's machine**: `VStep4` with the `VStep` alternative pinned at calls
(`CallPin`). -/
def VStep6 (q : mcfg dtyp) (F : FTab) (x y : VPos) : Prop :=
  ((VStep q F x y ∧ NoLibHead q x ∧ CallPin q F x y) ∨ (LibCallStep F x y ∧ LibHeadOK q x)) ∧
    y.st.2.2 = x.st.2.2

/-- Reflexive-transitive closure of `VStep6 q F`. -/
inductive VSteps6 (q : mcfg dtyp) (F : FTab) : VPos → VPos → Prop where
  | refl (x : VPos) : VSteps6 q F x x
  | step {x y z : VPos} : VStep6 q F x y → VSteps6 q F y z → VSteps6 q F x z

/-- **A position of `p`'s run in F6's machine**: `Reach4`'s entry and pins, then `VSteps6`. -/
def Reach6 (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) : Prop :=
  ∃ fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) ∧
    VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 ∧ VSteps6 (Equiv.Corr.lower p) F x0 x ∧
    EntryPinF4 (Equiv.Corr.lower p) s0 ∧
    GenvPin (Equiv.Corr.lower p) s0 ∧ Equiv.Whole.RunHypF3.ArgsPin a ∧ PinF4 (Equiv.Corr.lower p) F s0 a

theorem VStep6.vstep4 {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep6 q F x y) :
    VStep4 q F x y := by
  rcases h with ⟨⟨hs, hn, -⟩ | hl, hg⟩
  · exact ⟨.inl ⟨hs, hn⟩, hg⟩
  · exact ⟨.inr hl, hg⟩

theorem VSteps6.vsteps4 {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps6 q F x y) :
    VSteps4 q F x y := by
  induction h with
  | refl x => exact .refl x
  | step h1 _ ih => exact .step h1.vstep4 ih

/-- **`Reach6 ⊆ Reach4`**: `CallPin` only shrinks the machine. -/
theorem reach4_of_reach6 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach6 p F x) :
    Reach4 p F x :=
  let ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  ⟨fv, a, s0, x0, ht, he, hs.vsteps4, h1, h2, h3, h4⟩

/-- F4's six clauses over `Reach4` give them over `Reach6`. -/
theorem runHypF4At_reach6 {p : Equiv.Fragment.Prog} (h : GlueF4.RunHypF4 p) :
    FnF4.RunHypF4At (Equiv.Corr.lower p) (Reach6 p) := by
  rw [FnF4.runHypF4_eq_at] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun F x hx => h1 F x (reach4_of_reach6 hx), fun F x hx => h2 F x (reach4_of_reach6 hx),
    fun F x hx => h3 F x (reach4_of_reach6 hx), fun F x hx => h4 F x (reach4_of_reach6 hx),
    fun F x hx => h5 F x (reach4_of_reach6 hx), fun F x hx => h6 F x (reach4_of_reach6 hx)⟩

/-! ## Vellvm's live bytes and allocations -/

/-- Vellvm's memory map in state `σ`. -/
def vmem (σ : state) : memory := Memory_stack_memory (state_memory_stack σ)

/-- **Address `a` holds a live byte in Vellvm's memory** (an allocation's byte that is neither
popped nor freed: Vellvm removes them from the map). -/
def VLiveAt (σ : state) (a : Z) : Prop := (read_byte_raw_mem (vmem σ) a).isSome

/-- **Allocation `aid` is live in Vellvm** at `σ`: some byte of the map carries it. -/
def VLiveAid (σ : state) (aid : N) : Prop := ∃ a mb, read_byte_raw_mem (vmem σ) a = some (mb, some aid)

/-! ## Clause 1: AddrAdmissible -/

/-- **The reserved region for LLVM2Lean's `argv` blocks** (`argvSetup`): `oracleOf6` answers its
two reads `argvLow` and `argvLow + 2^33` (the string, at most `2^32` bytes by `FileOk`, then the
16-byte array), and `AddrAdmissible` keeps every block Vellvm places, with its LLVM2Lean size,
below `argvLow`. Both are below the layout's top `2^47`. -/
def argvLow : Nat := 2 ^ 46

/-- **LLVM2Lean's placement accepts Vellvm's address** for a new block of `size` bytes aligned to
`align` at Vellvm's state `σ`, with `c` Vellvm's address for it. The exact form is
`Mem.place m live size align c = some c` when `Layout.Admissible` holds over
the alive ranges (`Layout.decode_complete`; the `hwm ≤ c` case of `place` is contained in it, since
every block ends at or below the high-water mark). The alive ranges are read on Vellvm's side,
as its live bytes: under F6's relation (`AddrAgree ∧ LiveAgree`) LLVM2Lean's alive blocks are at
Vellvm's addresses of the same allocations. Reading Vellvm's bytes is exact because `BadPlace` and
`BadPlaceInit` exclude every block whose LLVM2Lean size (`Ty.allocSize`) differs from Vellvm's
(`Store_size`, D-0026): otherwise an earlier block's LLVM2Lean padding, which Vellvm does not map,
could hold Vellvm's next block (`pad_gap_eq.ll`). Vellvm-only blocks (the
varargs block, `argv`'s, the 8 bytes per function) only make the check stricter. The last conjunct
keeps the block below `argvLow`, where `oracleOf6` places LLVM2Lean's `argv` blocks; the last
rules out the address `1`, the one answer `Req6.Ok` refuses (open point 5). -/
def PlaceOk (σ : state) (size align : Nat) (c : Int) : Prop :=
  0 ≤ c ∧ LLVM2Lean.IR.Layout.Static LLVM2Lean.IR.Mem.layout size align c.toNat ∧
    (∀ j : Nat, j < size → ¬ VLiveAt σ (Z.ofInt (c + j))) ∧ c.toNat + size < argvLow ∧ c ≠ 1

/-- LLVM2Lean's alignment of an `alloca` of `t` with declared alignment `anns`: `alignOr t a` for
the alignment `a` the front end records. With `align a`, that is `a` (`alignOr`'s ABI fallback for
`a = 0`). Without `align`, the front end records the type's preferred alignment
(`align.getD t.prefAlign`, LLVM2Lean/Frontend/Elab/Func.lean:1416; `InstRel.alloca`'s
`AlignRel anns [t.prefAlign]`), which for a struct is at least 8 (`Ty.prefAlign`, D-0050), not the
ABI alignment Vellvm places it at (`declAlign`). So an `alloca {i8}` whose Vellvm address is not
8-aligned is a `BadPlace` (D-0050, both-allowed), not a block LLVM2Lean would put elsewhere
unnoticed. -/
def allocaAlignL (t : dtyp) (anns : List (annotation dtyp)) : Option Nat :=
  (Equiv.Bridge.toTy? t).map fun tl =>
    match Vellvm.Semantics.Attributes.explicit_alignment anns with
    | some a => if a = 0 then tl.abiAlign else a.toNat
    | none => tl.prefAlign

/-- LLVM2Lean's alignment of a `malloc` block (`Libc`'s default, `Layout.Cfg.maxAlign`). -/
def mallocAlignL : Nat := LLVM2Lean.IR.Mem.layout.maxAlign

/-- **An allocation whose Vellvm address LLVM2Lean would not take** at the head of `x`: an
`alloca` of `n` elements of `t` (LLVM2Lean: `n * Ty.allocSize`, at `alignOr`), or a `malloc` of
`req` bytes (LLVM2Lean: at `mallocAlignL`), with `c` Vellvm's next address at its own alignment
(`nextAddr`). D-0039 (heap alignment 8 vs 16) is this clause's main exclusion; D-0050 (a struct
`alloca` without `align`: Vellvm at the ABI alignment, LLVM2Lean at `prefAlign`, at least 8) is
the `alloca` arm's. An `alloca` of a
type whose LLVM2Lean alloc size is not Vellvm's store size (D-0026: `i24`, `<3 x i8>`, …) is excluded
outright (see `PlaceOk`). -/
def BadPlace (F : FTab) (x : VPos) : Prop :=
  (∃ (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
      (c : code dtyp) (n : N) (tl : LLVM2Lean.IR.Ty) (al : Nat),
    x.top.code = ((IId id, INSTR_Alloca t anns), md) :: c ∧ AllocaCount F anns x.st n ∧
    Equiv.Bridge.toTy? t = some tl ∧ allocaAlignL t anns = some al ∧
    (tl.allocSize ≠ (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∨
      ¬ PlaceOk x.st.1 (n.toNat * tl.allocSize) al (nextAddr x.st.1 (declAlign t anns).toNat))) ∨
  (∃ (t : dtyp) (e : exp dtyp) (v : dvalue) (vb : dvalue_base),
    headMalloc x = some (t, e) ∧ EvalTo F (some t) e x.st v ∧
    dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb ∧
    ¬ PlaceOk x.st.1 (Z.to_N (dvalue_base_int_unsigned vb)).toNat mallocAlignL
      (nextAddr x.st.1 mallocAlign.toNat))

/-- LLVM2Lean's alignment of a defined global (`Global.blockAlign` for a definition with an
initialiser, not `odr`, in no section: every F6 global). -/
def globalAlignL (g : global dtyp) (tl : LLVM2Lean.IR.Ty) : Nat :=
  match g_align g with
  | some a => max (Vellvm.Semantics.Attributes.denote_int_syntax a).toInt.toNat tl.abiAlign
  | none => tl.globalAlign

/-- **Module initialisation in LLVM2Lean's order** (`initModule`, `Run.lean:93`): the globals in
module order, each at Vellvm's address from the entry environment `s0.2.2`, must be admissible
against the globals placed before it (`Layout.Admissible` over their ranges at LLVM2Lean's sizes),
and each function and declaration address (size 0) must pass `Layout.Static`; each global has
the same size on both sides (D-0026, see `PlaceOk`), and every block ends below `argvLow`.
`argv`'s two blocks (`argvSetup`) are not at Vellvm's (`build_main_args` gives an 8-byte array and a
short string; LLVM2Lean's array is 16 bytes): `oracleOf6` puts them in the reserved region at
`argvLow`, above every block Vellvm places (`argv_alloca.ll`). F6 keeps
`argvUnused` (`x3Ok`), so `argv` is outside `AddrAgree`. The intrinsic declarations (`llvm.mem*`)
and `malloc`/`free` have no entry in Vellvm's global environment (`build_global_environment` skips
`is_intrinsic` names), so the declaration disjunct is vacuous for them and `initAns6` answers `0`:
LLVM2Lean places them at its bump pointer. They stay outside `AddrAgree`, since no F6 instruction
takes their address (`libArgsOkD`). -/
def BadPlaceInit (q : mcfg dtyp) (s0 : FusedS) : Prop :=
  (∃ (pre : List (global dtyp)) (g : global dtyp) (post : List (global dtyp)) (tl : LLVM2Lean.IR.Ty)
      (gv : dvalue) (c : Z) (aid : N),
    q.m_globals = pre ++ g :: post ∧ Equiv.Bridge.toTy? g.g_typ = some tl ∧
    Maps.lookup g.g_ident s0.2.2 = some gv ∧ ptrOf gv = some (c, aid) ∧
    (tl.allocSize ≠ (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ).toNat ∨
      argvLow ≤ c.toInt.toNat + tl.allocSize ∨
    ¬ LLVM2Lean.IR.Layout.Admissible LLVM2Lean.IR.Mem.layout
      ((pre.filterMap fun h => do
        let th ← Equiv.Bridge.toTy? h.g_typ
        let hv ← Maps.lookup h.g_ident s0.2.2
        let (hc, _) ← ptrOf hv
        pure (⟨hc.toInt.toNat, th.allocSize⟩ : LLVM2Lean.IR.Layout.Range)))
      tl.allocSize (globalAlignL g tl) c.toInt.toNat)) ∨
  (∃ (f : function_id) (fv : dvalue) (c : Z) (aid : N),
    (f ∈ q.m_definitions.map (fun d => dc_name (df_prototype d)) ∨
      f ∈ q.m_declarations.map dc_name) ∧
    Maps.lookup f s0.2.2 = some fv ∧ ptrOf fv = some (c, aid) ∧
    (argvLow ≤ c.toInt.toNat ∨ ¬ LLVM2Lean.IR.Layout.Static LLVM2Lean.IR.Mem.layout 0 1 c.toInt.toNat))

/-- **AddrAdmissible** (clause 1). -/
def AddrAdmissible (p : Equiv.Fragment.Prog) : Prop :=
  (∀ F fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
    VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 → PinF4 (Equiv.Corr.lower p) F s0 a →
    ¬ BadPlaceInit (Equiv.Corr.lower p) s0) ∧
  (∀ F x, Reach6 p F x → ¬ BadPlace F x)

/-! ## Clause 2: StoreInRange -/

/-- The pointer leaves of a Vellvm value. -/
def ptrLeaves : dvalue → List ptr
  | DVALUE_Base (DVALUE_Pointer a) => [a]
  | DVALUE_Base _ => []
  | DVALUE_Struct _ fs => ptrLeavesL fs
  | DVALUE_Array _ es => ptrLeavesL es
where
  ptrLeavesL : List dvalue → List ptr
  | [] => []
  | v :: vs => ptrLeaves v ++ ptrLeavesL vs

/-- **A stored pointer outside `[0, 2^64)`** (D-0045-b) at the head of `x`: Vellvm stores the
unbounded address, LLVM2Lean's encoding wraps it. -/
def BadStoreRange (F : FTab) (x : VPos) : Prop :=
  ∃ (id : instr_id) (t : dtyp) (ev : exp dtyp) (pa : dtyp × exp dtyp) (anns : List (annotation dtyp))
      (md : List (metadata dtyp)) (c : code dtyp) (v : dvalue) (a : ptr),
    x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c ∧ EvalTo F (some t) ev x.st v ∧
    a ∈ ptrLeaves v ∧ ¬ (0 ≤ a.1.toInt ∧ a.1.toInt < 2 ^ 64)

/-- **A wide `ptrtoint` of a pointer outside `[0, 2^64)`** (D-0045, the `ptrtoint` variant):
the head of `x` is `ptrtoint ptr e to iN` with `N > 64`, and Vellvm's address of
`e` is outside `[0, 2^64)`. LangRef zero-extends the address to `iN`. Vellvm's address is an unbounded
`Z` (a `getelementptr` off `null` or an object can leave `[0, 2^64)`), so it gives that `Z` modulo
`2^N`; LLVM2Lean's address is a 64-bit word, zero-extended. At `N ≤ 64` both truncate to the same
bits, so only the wide case differs (`ptrint_wrap.ll`: Vellvm `ret 4294967295`, LLVM2Lean `ret 0`).
F4 and F5 have no `ptrtoint` (`opF6` only), so the arm never fires there. -/
def BadPtrIntRange (F : FTab) (x : VPos) : Prop :=
  ∃ (id : instr_id) (t : dtyp) (e : exp dtyp) (sz : positive) (md : List (metadata dtyp)) (c : code dtyp)
      (a : ptr),
    x.top.code = ((id, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e (DTYPE_Base (DTYPE_I sz)))), md) :: c ∧
    64 < sz.toNat ∧ EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer a)) ∧
    ¬ (0 ≤ a.1.toInt ∧ a.1.toInt < 2 ^ 64)

/-- **StoreInRange** (clause 2): no stored pointer leaf (`BadStoreRange`,
D-0045-b) and no wide `ptrtoint` operand (`BadPtrIntRange`) outside
`[0, 2^64)`. -/
def StoreInRange (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach6 p F x → ¬ BadStoreRange F x ∧ ¬ BadPtrIntRange F x

/-! ## Clause 3: NoWildAccess -/

/-- The pointer operands accessed at the head of `x`: a `load`/`store`'s address, or a memory
intrinsic's accessed operands (`intrAccesses`). -/
def headAccessOps (x : VPos) : List (dtyp × exp dtyp) :=
  (match headAccess x with
    | some (_, _, du, e) => [(du, e)]
    | none => []) ++
  (match headMemIntr x with
    | some (i, args) => (intrAccesses i args).map Prod.fst
    | none => [])

/-- **An access through a pointer with no single allocation id** (D-0038, `noprovAccess`):
an accessed pointer operand of the head of `x` (a `load`/`store`
address, or a memory intrinsic's pointer operand, `headAccessOps`) evaluates to a pointer whose
provenance is not one allocation id (`VPtr.aid? = none`). That covers three Vellvm provenances:
* the wildcard `none` (`inttoptr` always gives `wildcard_prov`, `Memory.lean:169`);
* the empty set `some []` (`nil_prov`: a `load ptr` of integer bytes, `MemoryBytes.lean:395`), which
  Vellvm's `access_allowed` refuses (UB) and LLVM2Lean cannot resolve (*unsupported*): the pun
  `store (ptrtoint %a); load ptr; load` is in F6a and would otherwise make the statement false;
* a set of several ids.
**Coarse on purpose.** A wildcard access inside one live block can agree on both
sides (`wild_inside.ll`, an `inttoptr` round trip), but LLVM2Lean resolves the integer against its
*contributor* (the pointer of its `ptrtoint` slice), which Vellvm's state does not record: when
`inttoptr (ptrtoint a + k)` lands inside another live block `b`, Vellvm reads `b` and LLVM2Lean is
*unsupported* (`i2p_contrib.ll`). A Vellvm-side "inside one live block" exception
would admit that program, so every such access is excluded; a contributor-aware exception needs a
ghost of LLVM2Lean's provenance. A null access is also excluded: the constant
`null` (`EXP_Null`, in F6's operands from F3) has provenance `nil_prov = some []`, so a `load`/`store`
through it is `BadWild` (UB on both sides; `F6CoverageCex.nullLoadP`). -/
def BadWild (F : FTab) (x : VPos) : Prop :=
  ∃ (o : dtyp × exp dtyp) (a : ptr), o ∈ headAccessOps x ∧
    EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer a)) ∧
    Equiv.Bridge.VPtr.aid? a = none

/-- **NoWildAccess** (clause 3). -/
def NoWildAccess (p : Equiv.Fragment.Prog) : Prop := ∀ F x, Reach6 p F x → ¬ BadWild F x

/-! ## Clause 4: NoUnnamedAddrObs -/

/-- **`aid` is the allocation of an `unnamed_addr` constant global or defined function of `q`** (its
pointer in the global environment of `s`), as LLVM2Lean marks its blocks `unnamed`
(`Frontend/Elab/Module.lean:194-197`: `isConstant && unnamedAddr.isSome` for globals, either
`unnamed_addr` or `local_unnamed_addr`). -/
def UnnamedAid (q : mcfg dtyp) (s : FusedS) (aid : N) : Prop :=
  ∃ (n : raw_id) (gv : dvalue) (c : Z),
    ((∃ g ∈ q.m_globals, g.g_ident = n ∧ g.g_constant = true ∧ (g_unnamed_addr g).isSome) ∨
      (∃ d ∈ q.m_definitions, dc_name (df_prototype d) = n ∧
        (dc_unnamed_addr (df_prototype d)).isSome)) ∧
    Maps.lookup n s.2.2 = some gv ∧ ptrOf gv = some (c, aid)

/-- The operands at the head of `x` that observe a pointer's address: the operand of a
`ptrtoint`, and each operand of an `icmp` on pointers that is not the null constant. -/
def headAddrObs (x : VPos) : List (dtyp × exp dtyp) :=
  match x.top.code with
  | ((_, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e _)), _) :: _ => [(t, e)]
  | ((_, INSTR_Op (OP_ICmp _ _ t a b)), _) :: _ =>
      [(t, a), (t, b)].filter fun o => match o.2 with
        | EXP_Null => false
        | _ => true
  | _ => []

/-- **`puts` reads a byte of an `unnamed_addr` pointer** at the head of `x` (probes
`pg_uainit`/`pg_ua`/`pg_ua4`): the head is a call of the library
function `puts` (bound at `fv` in `F`) on a pointer `sp`; the bytes `0 … k-1` of the string load as
non-zero `i8`s (Vellvm's `i8_str_index`, the prefix of `GlueF4.BadPutsByte`), and byte `k` of
Vellvm's memory is a `BYTE_Pointer` byte of a pointer into an `UnnamedAid`. Vellvm reads it as an
`i8` (the address byte) and prints it; LLVM2Lean's `Mem.readCStr` loads it with an `i8` `loadU`,
which `Fixed.loadRefusal` refuses (*unsupported*, "load of address bits the semantics does not
give"). The string form of the second arm of `BadUnnamedObs`. -/
def BadUnnamedPuts (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  ∃ (iid : instr_id) (dt : dtyp) (f : exp dtyp) (t : dtyp) (e : exp dtyp)
      (pa : List param_attr) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp)) (cc : code dtyp)
      (fv : dvalue) (sp : ptr) (k : Nat) (aid' : Option N) (pp : ptr) (idx : N) (c : Z) (aid : N),
    x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc ∧
    EvalTo F none f x.st fv ∧ lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation ∧
    EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp)) ∧
    (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      Equiv.Whole.RunHypF3.RunsTo F (GlueF4.strByteLoad sp (Z.of_nat j)) x.st (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) ∧
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) = some (BYTE_Pointer pp idx, aid') ∧
    ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aid) ∧ UnnamedAid q x.st aid

/-- **An observation of an `unnamed_addr` address** at the head of `x`: a `ptrtoint` of, or an
`icmp` against a non-null of, a pointer into an `unnamed_addr` global or function (LLVM2Lean:
*unsupported* `ptrtoint`, `ptrIcmp`'s unnamed case), or a non-`ptr` load of bytes of such a pointer
(LLVM2Lean: `resolveByte`'s poison). The null filter of `headAddrObs` is syntactic (`EXP_Null`)
where LLVM2Lean's is dynamic (address `0`): a conservative over-exclusion (`gep null 0`). -/
def BadUnnamedObs (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  (∃ (o : dtyp × exp dtyp) (v : dvalue) (c : Z) (aid : N), o ∈ headAddrObs x ∧
    EvalTo F (some o.1) o.2 x.st v ∧ ptrOf v = some (c, aid) ∧ UnnamedAid q x.st aid) ∨
  (∃ (t : dtyp) (k : N) (du : dtyp) (e : exp dtyp) (v : dvalue) (a : Z) (j : Nat) (mb : dvalue_bv 8)
      (aid' : Option N) (pp : ptr) (idx : N) (c : Z) (aid : N),
    headAccess x = some (t, k, du, e) ∧ (∃ id anns md cc, x.top.code =
      ((IId id, INSTR_Load t (du, e) anns), md) :: cc) ∧ t ≠ DTYPE_Base DTYPE_Pointer ∧
    EvalTo F (some du) e x.st v ∧ (∃ b, v = DVALUE_Base (DVALUE_Pointer b) ∧ b.1 = a) ∧
    j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∧
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + j)) = some (mb, aid') ∧
    mb = BYTE_Pointer pp idx ∧ ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aid) ∧
    UnnamedAid q x.st aid) ∨
  BadUnnamedPuts q F x

/-- **NoUnnamedAddrObs** (clause 4, a run clause, not a decider change). -/
def NoUnnamedAddrObs (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach6 p F x → ¬ BadUnnamedObs (Equiv.Corr.lower p) F x

/-! ## Clause 5: NoDanglingObs (narrowed to accesses) -/

/-- **An access through a dangling pointer** at the head of `x`: an accessed pointer operand
(`load`, `store`, memory intrinsic) has an allocation id that is no longer live in Vellvm's
memory (a popped `alloca` or a freed block). `ptrtoint`/`icmp` of a dangling pointer are allowed
(both models keep the dead block's address). -/
def BadDangling (F : FTab) (x : VPos) : Prop :=
  ∃ (o : dtyp × exp dtyp) (v : dvalue) (c : Z) (aid : N), o ∈ headAccessOps x ∧
    EvalTo F (some o.1) o.2 x.st v ∧ ptrOf v = some (c, aid) ∧ ¬ VLiveAid x.st.1 aid

/-- **NoDanglingObs** (clause 5). -/
def NoDanglingObs (p : Equiv.Fragment.Prog) : Prop := ∀ F x, Reach6 p F x → ¬ BadDangling F x

/-! ## Clause 6: NoPtrMix (a `ptr` load over bytes that are not one pointer's) -/

mutual
/-- **The offsets of the `ptr` leaves of `t`** in Vellvm's layout (`acc_dvalue_to_memory_bytes_h`):
struct fields at `vOffs` (`Ops.vAlign`, alloc-size steps), array elements at their alloc size,
vector elements at their store size. Empty iff `t` has no `ptr` part (`ptrOffs_nil_of_ptrFree`). -/
def ptrOffs : dtyp → List N
  | DTYPE_Base DTYPE_Pointer => [0]
  | DTYPE_Base _ => []
  | DTYPE_Struct pk fs => ptrOffsL pk fs 0
  | DTYPE_Array v n t =>
      let s := if v then Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp t
        else Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp t
      (List.range n.toNat).flatMap fun i => (ptrOffs t).map (· + N.ofNat i * s)
/-- `ptrOffs` of the fields `fs` of a struct (packed iff `pk`), the current field at `o`. -/
def ptrOffsL (pk : Bool) : List dtyp → N → List N
  | [], _ => []
  | d :: ds, o => (ptrOffs d).map (· + Equiv.Ops.vAlign pk d o) ++
      ptrOffsL pk ds (Equiv.Ops.vAlign pk d o + Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp d)
end

mutual
/-- **A type with no `ptr` part has no `ptr` leaf offset**: below F6, `memTyOk` admits no
`TYPE_Pointer`, so every `load` type of an F4/F5 program has `ptrOffs = []` and `BadPtrMix` is
empty there (the clause-6 case of `runHypF6_of_F4_stmt`). -/
theorem ptrOffs_nil_of_ptrFree : ∀ t : dtyp, Equiv.Corr.ptrFreeD t = true → ptrOffs t = []
  | DTYPE_Base b, h => by cases b <;> simp_all [Equiv.Corr.ptrFreeD, ptrOffs]
  | DTYPE_Struct pk fs, h => by
      simp only [ptrOffs]; exact ptrOffsL_nil_of_ptrFree pk fs 0 (by simpa [Equiv.Corr.ptrFreeD] using h)
  | DTYPE_Array v n t, h => by
      have := ptrOffs_nil_of_ptrFree t (by simpa [Equiv.Corr.ptrFreeD] using h)
      simp [ptrOffs, this]
theorem ptrOffsL_nil_of_ptrFree : ∀ (pk : Bool) (fs : List dtyp) (o : N),
    Equiv.Corr.ptrFreeDL fs = true → ptrOffsL pk fs o = []
  | _, [], _, _ => by simp [ptrOffsL]
  | pk, d :: ds, o, h => by
      simp only [Equiv.Corr.ptrFreeDL, Bool.and_eq_true] at h
      simp [ptrOffsL, ptrOffs_nil_of_ptrFree d h.1, ptrOffsL_nil_of_ptrFree pk ds _ h.2]
end

/-- **Some byte carries pointer bits**: a `BYTE_Pointer`, or a `BYTE_Mixed` with a `Bit_ptr`. -/
def HasPtrByte (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) : Prop :=
  ∃ mb ∈ bs, (∃ pp idx, mb = BYTE_Pointer pp idx) ∨
    (∃ bits pp i, mb = BYTE_Mixed bits ∧ Bit_ptr pp i ∈ bits)

/-- **The 8 bytes are one pointer's, in order**: `BYTE_Pointer pp 0`, …, `BYTE_Pointer pp 7`. -/
def OnePtrBytes (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) : Prop :=
  ∃ pp : ptr, bs = (List.range 8).map fun i => BYTE_Pointer pp (N.ofNat i)

/-- **The 8 Vellvm bytes under a `ptr` leaf of the reached `load`**: the head of `x` is a `load t`
from `b` (`EvalTo`), `t` has a `ptr` leaf at offset `o` (`ptrOffs`), and `bs` are the 8 live bytes of
Vellvm's memory at `b + o` (`read_byte_raw_mem`). Both arms of `BadPtrMix` read them. -/
def PtrLeafBytes (F : FTab) (x : VPos) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) : Prop :=
  ∃ (id : raw_id) (t du : dtyp) (e : exp dtyp) (anns : List (annotation dtyp))
      (md : List (metadata dtyp)) (cc : code dtyp) (b : ptr) (o : N),
    x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc ∧
    EvalTo F (some du) e x.st (DVALUE_Base (DVALUE_Pointer b)) ∧ o ∈ ptrOffs t ∧
    (List.range 8).mapM (fun j => (read_byte_raw_mem (vmem x.st.1)
      (Z.ofInt (b.1.toInt + o.toNat + j))).map Prod.fst) = some bs

/-- **Arm 1: a `ptr` load over bytes that are not one pointer's** (`foreign_int.ll`, `nullmix.ll`):
the 8 bytes under a
`ptr` leaf (`PtrLeafBytes`) carry pointer bits (`HasPtrByte`) but are not one pointer's eight bytes in
order (`OnePtrBytes`). Vellvm's `memory_bytes_to_pointer` (`MemoryBytes.lean:397-403`) then falls
back to `memory_bytes_to_address_ptr`, an address with `nil_prov`, a value; LLVM2Lean's
`Fixed.leafHidesAddr` (`.ptr` arm: a leaf holding a fragment but not `p.frags as`) refuses the load
(`addrRead`, *unsupported*) at every oracle, since it reads the bytes only. An access through the
loaded pointer is already `BadWild` (`foreign.ll`, `mixoff.ll`); a `ptrtoint`/`icmp` of it is not,
so this arm is needed.
* Conservative: a pointer's bytes in `BYTE_Mixed` form, or pointer bytes beside poison bytes, are
  excluded too (Vellvm accepts the first and poisons the second; F6 writes neither: `memTyOk` has no
  sub-byte vectors).
* `nullmix.ll` (DIFFERENCES.md D-0045-b controls, "no claim") is this case: the two nulls differ in
  provenance (`wildcard_prov` from `inttoptr`, `nil_prov` from `EXP_Null`). -/
def BadFragPtrLoad (F : FTab) (x : VPos) : Prop :=
  ∃ bs, PtrLeafBytes F x bs ∧ HasPtrByte bs ∧ ¬ OnePtrBytes bs

/-- **Arm 2: a `ptr` load over bytes with no pointer bits** (the pun `load ptr` itself;
`nullpun.ll`): the 8 bytes under a `ptr` leaf
(`PtrLeafBytes`) hold no pointer bits (`¬ HasPtrByte`). Vellvm builds a `nil_prov` pointer from the
integer (`memory_bytes_to_address_ptr`); LLVM2Lean builds a provenance-less `.noprov` value. The two
agree on the loaded address, but not on what a later store of that pointer puts in memory: Vellvm
writes the `BYTE_Pointer` bytes of a `nil_prov` pointer, LLVM2Lean writes integer bytes. A partial
`memcpy` of another provenance-less pointer's bytes (`null`) over them then gives Vellvm one
pointer's eight bytes (`OnePtrBytes`, so arm 1 does not fire) and LLVM2Lean integer bytes beside
`.val` fragments, which it refuses (`addrRead`, "mixed pointer fragments", *unsupported* at every
oracle; `nullpun.ll`, `nullpun5.ll`). Arm 1 cannot see that state on Vellvm's side, so the arm
excludes the pun load that starts it.
* The arm also excludes programs on which both sides agree: a pun `load ptr` whose pointer is only
  compared or converted (`ptrmix_intbytes.ll`, `pun_noderef.ll`, `nullpun_ctl.ll`). This is the price
  of a byte-level clause. An access through the pun pointer was already `BadWild` (`pun_self.ll`).
* Uninitialised or poison bytes under the leaf (`BYTE_Mixed` of `Bit_psn`) are in the arm too:
  conservative, since Vellvm gives poison there. -/
def BadIntPtrLoad (F : FTab) (x : VPos) : Prop :=
  ∃ bs, PtrLeafBytes F x bs ∧ ¬ HasPtrByte bs

/-- **A `ptr` load whose bytes are not one pointer's eight bytes in order** (clause 6): arm 1 (`BadFragPtrLoad`, pointer bytes but not one pointer's) or arm 2
(`BadIntPtrLoad`, no pointer bytes). Together the two arms are `PtrLeafBytes F x bs ∧ ¬ OnePtrBytes bs`
(`badPtrMix_iff`): the only `ptr` loads left are those of one pointer's eight bytes in order. -/
def BadPtrMix (F : FTab) (x : VPos) : Prop := BadFragPtrLoad F x ∨ BadIntPtrLoad F x

/-- **One pointer's bytes have pointer bits.** -/
theorem hasPtrByte_of_onePtrBytes {bs : List Vellvm.Semantics.MemoryBytes.memory_byte}
    (h : OnePtrBytes bs) : HasPtrByte bs := by
  obtain ⟨pp, rfl⟩ := h
  exact ⟨BYTE_Pointer pp (N.ofNat 0), List.mem_map.2 ⟨0, by simp, rfl⟩, Or.inl ⟨pp, _, rfl⟩⟩

/-- **The two arms together**: a `ptr` leaf over bytes that are not one pointer's eight in order. -/
theorem badPtrMix_iff (F : FTab) (x : VPos) :
    BadPtrMix F x ↔ ∃ bs, PtrLeafBytes F x bs ∧ ¬ OnePtrBytes bs := by
  constructor
  · rintro (⟨bs, h, -, h1⟩ | ⟨bs, h, h2⟩)
    · exact ⟨bs, h, h1⟩
    · exact ⟨bs, h, fun h1 => h2 (hasPtrByte_of_onePtrBytes h1)⟩
  · rintro ⟨bs, h, h1⟩
    by_cases h2 : HasPtrByte bs
    · exact Or.inl ⟨bs, h, h2, h1⟩
    · exact Or.inr ⟨bs, h, h2⟩

/-- **NoPtrMix** (clause 6). -/
def NoPtrMix (p : Equiv.Fragment.Prog) : Prop := ∀ F x, Reach6 p F x → ¬ BadPtrMix F x

/-- **A `load` of a type with no `ptr` part is not `BadPtrMix`** (the clause-6 step of the F4/F5
coverage: `memTyOk` below F6 gives `ptrFreeD`). -/
theorem not_badPtrMix_of_ptrFree (F : FTab) (x : VPos) (id : raw_id) (t du : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (cc : code dtyp)
    (hc : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (ht : Equiv.Corr.ptrFreeD t = true) : ¬ BadPtrMix F x := by
  rw [badPtrMix_iff]
  rintro ⟨bs, ⟨id', t', du', e', anns', md', cc', b, o, hc', -, ho, -⟩, -⟩
  rw [hc] at hc'
  simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Load.injEq] at hc'
  obtain ⟨⟨⟨-, ht', -⟩, -⟩, -⟩ := hc'
  subst ht'
  rw [ptrOffs_nil_of_ptrFree t ht] at ho
  exact List.not_mem_nil ho

/-! ## Clause 7: NoInboundsWild -/

/-- **An `inbounds` `getelementptr` off a nonzero wildcard address** (D-0007 case B):
`RunHypF3.BadInboundsNull` with the base `(a, none)` (Vellvm's wildcard
provenance, `Provenance.lean:56`, made only by `inttoptr`, `Memory.lean:169`) in place of
`(a, some [])`. The gep is `inbounds`, the base address is nonzero, Vellvm's `gep_steps` succeeds and
the indices are not all zero. Vellvm checks `inbounds` only at address 0 (`gep_flags_violated`,
`Operations/Gep.lean:204-208`), so it gives a value; LLVM2Lean's `noprov` base need not be in an
object (with `I2PStamp`/`noprovWild`, it may be resolved against a contributor), so
`inbounds` can make it poison (`IR/Sem/Gep.lean:161-183`). Not `Bad`: address 0 (poison on both
sides), a flagless or `nusw`/`nuw`-only gep, all-zero indices, a base with an allocation id.
**Coarse on purpose**, like `BadWild`: a wildcard `inbounds` gep whose LLVM2Lean contributor keeps
it in bounds is excluded too (`D-0007-wild-live-inb.ll`, `prv_gep_inbounds_sole`). -/
def BadInboundsWild (F : FTab) (x : VPos) : Prop :=
  ∃ (id : raw_id) (fl : gep_flags) (t du : dtyp) (e : exp dtyp) (idxs : List (dtyp × exp dtyp))
      (md : List (metadata dtyp)) (c : code dtyp) (a : Z) (vs : List dvalue) (steps : List (Z × Z)),
    x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs)), md) :: c ∧
    fl.gep_inbounds = true ∧ EvalTo F (some du) e x.st (Equiv.Ops.vptr (a, none)) ∧
    a.toInt ≠ 0 ∧
    idxs.length = vs.length ∧ (∀ ie w, (ie, w) ∈ idxs.zip vs → EvalTo F (some ie.1) ie.2 x.st w) ∧
    Vellvm.Semantics.Operations.Gep.gep_steps t vs = Vellvm.Semantics.EOU.raise_ret (some steps) ∧
    (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false

/-- **NoInboundsWild** (clause 7): no reachable position of F6's machine is `BadInboundsWild`.
On F6a it is a theorem, not an assumption: `F6FullNoInbF6a.noInboundsWild_of_F6a_proof`
(`InF6a p → CorrP p m → NoInboundsWild p`). -/
def NoInboundsWild (p : Equiv.Fragment.Prog) : Prop := ∀ F x, Reach6 p F x → ¬ BadInboundsWild F x

/-! ## The run hypotheses -/

/-- **F6's run hypotheses before clause 7**:
F4's six clauses over `Reach6` and F6's clauses 1–6, the text of `RunHypF6` before
`NoInboundsWild` joined it. Named so that the F6a headline can be stated over it with clause 7
discharged (`HeadlineF6NoInb.equiv_F6a_run7`). -/
def RunHypF6₇ (p : Equiv.Fragment.Prog) : Prop :=
  FnF4.RunHypF4At (Equiv.Corr.lower p) (Reach6 p) ∧ AddrAdmissible p ∧ StoreInRange p ∧
    NoWildAccess p ∧ NoUnnamedAddrObs p ∧ NoDanglingObs p ∧ NoPtrMix p

/-- **F6's run hypotheses**: F4's six clauses over `Reach6`, and the seven F6 clauses. Clause 7
(`NoInboundsWild`) is appended as the last conjunct, so the projections of clauses 1–5 are
unchanged; `runHypF6_iff` gives the form `RunHypF6₇ p ∧ NoInboundsWild p`. -/
def RunHypF6 (p : Equiv.Fragment.Prog) : Prop :=
  FnF4.RunHypF4At (Equiv.Corr.lower p) (Reach6 p) ∧ AddrAdmissible p ∧ StoreInRange p ∧
    NoWildAccess p ∧ NoUnnamedAddrObs p ∧ NoDanglingObs p ∧ NoPtrMix p ∧ NoInboundsWild p

/-- `RunHypF6` is `RunHypF6₇` and clause 7. -/
theorem runHypF6_iff (p : Equiv.Fragment.Prog) : RunHypF6 p ↔ RunHypF6₇ p ∧ NoInboundsWild p :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩,
   fun ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- `RunHypF6` gives `RunHypF6₇`. -/
theorem RunHypF6.run7 {p : Equiv.Fragment.Prog} (h : RunHypF6 p) : RunHypF6₇ p :=
  ((runHypF6_iff p).1 h).1

/-- **F6's run hypotheses with clause 1 replaced**:
`RunHypF6`'s text with `AddrAdmissible p` (clause 1) replaced by `Adm`, every other conjunct in
place. The relocation route states its variant over `RunHypF6X (its admissibility) p`; at
`Adm := AddrAdmissible p` it is `RunHypF6` (`runHypF6_iff_X`, `Iff.rfl`). -/
def RunHypF6X (Adm : Prop) (p : Equiv.Fragment.Prog) : Prop :=
  FnF4.RunHypF4At (Equiv.Corr.lower p) (Reach6 p) ∧ Adm ∧ StoreInRange p ∧
    NoWildAccess p ∧ NoUnnamedAddrObs p ∧ NoDanglingObs p ∧ NoPtrMix p ∧ NoInboundsWild p

/-- `RunHypF6` is `RunHypF6X` at `AddrAdmissible p`, definitionally. -/
theorem runHypF6_iff_X (p : Equiv.Fragment.Prog) : RunHypF6 p ↔ RunHypF6X (AddrAdmissible p) p :=
  Iff.rfl

/-- `RunHypF6X`'s clause 3, `NoWildAccess` (a named projection, stable if a conjunct is added). -/
theorem RunHypF6X.noWild {Adm : Prop} {p : Equiv.Fragment.Prog} (h : RunHypF6X Adm p) :
    NoWildAccess p := h.2.2.2.1

/-- `RunHypF6X`'s clause 4, `NoUnnamedAddrObs`. -/
theorem RunHypF6X.noUnnamed {Adm : Prop} {p : Equiv.Fragment.Prog} (h : RunHypF6X Adm p) :
    NoUnnamedAddrObs p := h.2.2.2.2.1

/-- `RunHypF6X`'s clause 7, `NoInboundsWild`. -/
theorem RunHypF6X.noInbWild {Adm : Prop} {p : Equiv.Fragment.Prog} (h : RunHypF6X Adm p) :
    NoInboundsWild p := h.2.2.2.2.2.2.2

/-! ## The witness oracle `oracleOf6` -/

/-- As the witness answers it: F5's requests
(`FOracle.Req`: a NaN `pick`, or a read answered `0`) and a **placement** read answered with the
address `c` Vellvm gave the same block. A local type embedding `Req`, so F5's matches on `Req` are
unchanged (question (a)); the local embedding uses `RelF5Reads`. -/
inductive Req6 where
  | base (r : Equiv.Ops.FOracle.Req)
  | place (c : Nat)

/-- The answer to one read. -/
def Req6.ans : Req6 → Nat
  | .base r => r.ans
  | .place c => c

/-- A well-formed request: F5's condition, and a placement answer other than `1` (`1` is the
answer at which `allocSucceeds` and the decoders fail; open point N2). -/
def Req6.Ok : Req6 → Prop
  | .base r => r.Ok
  | .place c => c ≠ 1

section Reads
universe u
variable {α : Type u} (S : α → α → Prop) (Rq : α → List Req6)

/-- **The requests of a run of `S` from `x` to `z`**, in order (`RelF5Reads.ReadsTo` over `Req6`). -/
inductive ReadsTo6 : α → List Req6 → α → Prop where
  | refl (x : α) : ReadsTo6 x [] x
  | step {x y z : α} {rs : List Req6} : S x y → ReadsTo6 y rs z → ReadsTo6 x (Rq x ++ rs) z

/-- **The `n`-th answer of the runs of `S` from `x0`** (`RelF5Reads.oracleRun`'s `int` over
`Req6`): the answer of the `n`-th request of some run from `x0` long enough to make it, `0` if none
is. The runs from `x0` make prefix-comparable requests on a deterministic machine (Vellvm's
determinism, `ReadsDet`), so the choice does not matter.
A request of a step whose LLVM2Lean side stops without reading (an `alloca` of `maxAlloc` bytes or
more is UB before `allocaStep`'s read) is never consumed: Vellvm's run stops at the same head
-/
noncomputable def runAns6 (x0 : α) (n : Nat) : Nat :=
  haveI := Classical.propDecidable
  if h : ∃ rs z, ReadsTo6 S Rq x0 rs z ∧ n < rs.length then
    ((Classical.choose h)[n]'(Classical.choose_spec (Classical.choose_spec h)).2).ans
  else 0

end Reads

/-- Vellvm's `float`/`double` value as LLVM2Lean's bits of format `f`. -/
def fbitsAt : (f : LLVM2Lean.IR.FTy) → dvalue → Option (BitVec f.width)
  | .double, DVALUE_Base (DVALUE_Double d) => some (Equiv.Bridge.Float.toBits64 d)
  | .float, DVALUE_Base (DVALUE_Float d) => some (Equiv.Bridge.Float.toBits32 d)
  | _, _ => none

/-- The format of a Vellvm floating-point type (`float`, `double`; F5's `fpArith?`). -/
def ftyOf : dtyp → Option LLVM2Lean.IR.FTy
  | DTYPE_Base (DTYPE_FP fp) => Equiv.Corr.fpArith? fp
  | _ => none

/-- **A `pick` among `cs` whose result is Vellvm's `r`**: a read iff `pick` reads at `runL`'s
configuration (`FpCfg`'s default, `pickReads`: two or more candidates), answered by `r`'s index
(`Req.nan cs i`, answer `pickAns cs i`). If `r` is not a candidate the index is `cs.length` and the
request is not `Ok`: that is D-0011's claim (`vellvm_mem_cands`), a proof obligation. -/
def nanReq {w : Nat} (cs : List (BitVec w)) (r : BitVec w) : List Req6 :=
  if 2 ≤ cs.length then [.base (.nan cs (cs.idxOf r))] else []

/-- **The NaN requests of an F5 operation** at locals `l` and globals `genv` (empty fast-math
flags, `opF5`): `fadd`…`fdiv` (`fbinCands`) and `fptrunc`/`fpext` (`fpcastCands`), at LLVM2Lean's
default `NanDefault`. `fneg` (one candidate under empty flags), `fcmp`, the integer conversions and
`bitcast` do not read. Operands are evaluated with F5's `OpdF5.atomVal5`, which covers every F5
atom, float literals (`EXP_Float`) included: a literal operand still makes `pick` read
(`fdiv double 0.0, 0.0`). -/
def opReqs (l : Vellvm.Semantics.Handlers.Local.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) : exp dtyp → List Req6
  | OP_FBinop fop _ dt a b =>
      match ftyOf dt, Equiv.Corr.fbinopTr fop, Equiv.Sim.OpdF5.atomVal5 l genv (some dt) a,
        Equiv.Sim.OpdF5.atomVal5 l genv (some dt) b with
      | some f, some op, some v1, some v2 =>
          match fbitsAt f v1, fbitsAt f v2, eval_fop fop dt v1 v2 with
          | some x, some y, .raise_ret r =>
              match fbitsAt f r with
              | some rb => nanReq (LLVM2Lean.IR.fbinCands ({} : LLVM2Lean.IR.FpCfg).nan op {} f x y) rb
              | none => []
          | _, _, _ => []
      | _, _, _, _ => []
  | OP_Conversion (CONV_Pure c) dt a dt' =>
      let isFp := match c with | Fpext _ | Fptrunc _ => true | _ => false
      match isFp, ftyOf dt, ftyOf dt', Equiv.Sim.OpdF5.atomVal5 l genv (some dt) a with
      | true, some s, some d, some v =>
          match fbitsAt s v, Vellvm.Semantics.Operations.Conversion.convert_pure c dt v dt' with
          | some x, .raise_ret r =>
              match fbitsAt d r with
              | some rb => nanReq (LLVM2Lean.IR.fpcastCands ({} : LLVM2Lean.IR.FpCfg).nan {} s d x) rb
              | none => []
          | _, _ => []
      | _, _, _, _ => []
  | _ => []

/-- **The requests of the head of `x`**, in LLVM2Lean's order for the same instruction:
* `alloca`: one placement, at Vellvm's next address (`nextAddr`, the address `BadPlace` checks);
* `malloc`: `allocSucceeds` (answered `0`), then one placement at Vellvm's address;
* an F5 operation: its NaN read, if `pick` reads (`opReqs`);
* nothing else reads (F6 has no `freeze`, `calloc`, `stacksave` or `byval`). -/
def Rq6 (x : VPos) : List Req6 :=
  match x.top.code with
  | ((IId _, INSTR_Alloca t anns), _) :: _ =>
      [.place (nextAddr x.st.1 (declAlign t anns).toNat).toNat]
  | ((IId _, INSTR_Op op), _) :: _ => opReqs (locals x.st) (Equiv.Sim.VInstr.globals x.st) op
  | _ =>
      if (headMalloc x).isSome then
        [.base .free, .place (nextAddr x.st.1 mallocAlign.toNat).toNat]
      else []

/-- **A request map that is `Rq6` away from `malloc` heads**.
The relocation route answers `malloc`'s placement differently (`Rq6AA`); every other head asks what
`Rq6` asks. The class-step definitions take a defaulted `Rq` (no `RqStd` premise); their producer
theorems at a non-malloc class take `RqStd Rq` as a hypothesis, discharged once per `Rq`. -/
def RqStd (Rq : VPos → List Req6) : Prop := ∀ x, headMalloc x = none → Rq x = Rq6 x

/-- `Rq6` is standard. -/
theorem rqStd_rq6 : RqStd Rq6 := fun _ _ => rfl

/-- **The initial answers**, in `initModule`'s order (`Run.lean:93`), then `argv`'s:
* each global, then each function, then each declaration (`allocCode`): Vellvm's address for the
  same name in the entry environment `env` (`0` if it has none);
* each function's `addrCount` label blocks: `0` (F6 has no `blockaddress`; the block is empty);
* `argv` (`argvSetup`, only for `main(i32, ptr)`): its two reads answered `argvLow` and
  `argvLow + 2^33`, the reserved region above every block Vellvm places (`BadPlaceInit`).
Globals are looked up by name. That relies on `CorrP` (`GlobalRel` needs a `Name`): an anonymous
global (`@0`) would be answered `0`. A relaxation of `CorrP` to anonymous globals must change this
lookup. -/
def initAns6 (m : LLVM2Lean.IR.Module) (env : FusedS) : List Nat :=
  let addr (s : String) : Nat :=
    match Maps.lookup (Name (string.ofString s)) env.2.2 with
    | some v => match ptrOf v with
      | some (c, _) => c.toInt.toNat
      | none => 0
    | none => 0
  let argv : List Nat :=
    match (Equiv.Whole.mainIdx m).bind (m.funcs[·]?) with
    | some fn => if fn.ty == ⟨[.int 32, .ptr], .int 32, false⟩ then [argvLow, argvLow + 2 ^ 33] else []
    | none => []
  m.globals.toList.map (fun g => addr g.name) ++ m.funcs.toList.map (fun f => addr f.name) ++
    m.decls.toList.map (fun d => addr d.name) ++
    m.funcs.toList.flatMap (fun fn => List.replicate fn.addrCount 0) ++ argv

/-- **The entry of `p`'s run in F6's machine** (`Reach6`'s existential, as a predicate on
`(F, fv, a, s0, x0)`). -/
def Entry6 (p : Equiv.Fragment.Prog)
    (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos) : Prop :=
  TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg e.1 (DTYPE_Base (DTYPE_I 32)) e.2.1 e.2.2.1) e.2.2.2.1)
        mainK) ∧
    VMainEntry (Equiv.Corr.lower p) e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 ∧
    EntryPinF4 (Equiv.Corr.lower p) e.2.2.2.1 ∧ GenvPin (Equiv.Corr.lower p) e.2.2.2.1 ∧
    Equiv.Whole.RunHypF3.ArgsPin e.2.2.1 ∧ PinF4 (Equiv.Corr.lower p) e.1 e.2.2.2.1 e.2.2.1

/-- **F6's witness oracle**:
at an entry of `p`'s run (`Entry6`, chosen), the initial answers `initAns6` from the entry
environment, then the answers of the requests (`Rq6`) of Vellvm's run in F6's machine from the
entry position (`runAns6 (VStep6 …)`). Environment answers are `0`. Without an entry (Vellvm's run
does not reach `main`), `Orc.zero`. `file` does not change the answers (`argv`'s two reads are
answered `argvLow` and `argvLow + 2^33`, whatever the file). The entry is a `Classical.choose`
among `Entry6`'s witnesses `(F, fv, a, s0, x0)`, which are not unique a priori: the proof of
`equiv_F6` must show that the answers do not depend on that choice (every entry has the same
environment and the same run of `VStep6`), or work at the chosen entry throughout. -/
noncomputable def oracleOf6 (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (_file : String) :
    FVM.Orc :=
  haveI := Classical.propDecidable
  if h : ∃ e, Entry6 p e then
    let e := Classical.choose h
    let ini := initAns6 m e.2.2.2.1
    { int := fun n => if n < ini.length then ini.getD n 0
        else runAns6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 e.2.2.2.2 (n - ini.length)
      env := fun _ => 0 }
  else FVM.Orc.zero

/-! ## The statement -/

/-- **F6's parameter types**: F5's (`scalarParamsD5`). Pointer parameters are already in it;
F6 adds pointer results (`protoX 6`). **Not a premise of `equiv_F6_stmt`/`equiv_F6a_stmt`**
: no part of the F6 assembly
reads it, since `callDef6` admits aggregate arguments itself (`CallDefF6.argsOKrP_aggP`). It stays
as the name of the taps' `sp5` column. -/
abbrev scalarParamsD6 (p : Equiv.Fragment.Prog) : Bool := Equiv.Corr.scalarParamsD5 p

/-- **The statement of `equiv_F6`** (addresses; E3 with the witness named). See the module
docstring. A `Prop`; nothing assumes it. -/
def equiv_F6_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF6 p → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → RunHypF6 p →
    ∃ f args, startL m file = some (f, args) ∧
      ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6 p m file)))

/-- `equiv_F6_stmt` gives E3 at every pair it covers. -/
theorem equiv_F6_stmt.E3 (h : equiv_F6_stmt) {ι : PtrMap} {p : Equiv.Fragment.Prog}
    {m : LLVM2Lean.IR.Module} {file : String} (h1 : Equiv.Fragment.InF6 p)
    (h3 : CorrP p m) (h4 : FileOk file)
    (h5 : GlueF3.ArgcFileOk m file) (h6 : RunHypF6 p) : E3 ι p m file :=
  let ⟨f, a, hs, oV, hV, hA⟩ := h ι p m file h1 h3 h4 h5 h6
  ⟨f, a, hs, oV, hV, _, hA⟩

/-- **No `inttoptr`** in any instruction of `p` (F6's `opF6` admits it only as an `INSTR_Op`). -/
def noIntToPtr (p : Equiv.Fragment.Prog) : Bool :=
  (Equiv.Fragment.defs p).all fun d => (Equiv.FragX.blocksOf d).all fun b => b.blk_code.all fun
    | ((_, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) _ _ _)), _) => false
    | _ => true

/-- **F6a**: F6 without `inttoptr`. It is not free of pointers without a
single allocation id: a `load ptr` of integer bytes gives the empty provenance,
so `NoWildAccess` stays a clause of F6a's statement too. -/
def InF6a (p : Equiv.Fragment.Prog) : Prop := Equiv.Fragment.InF6 p ∧ noIntToPtr p = true

/-- **The statement of `equiv_F6a`**: `equiv_F6_stmt` over `InF6a`. -/
def equiv_F6a_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    InF6a p → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → RunHypF6 p →
    ∃ f args, startL m file = some (f, args) ∧
      ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6 p m file)))

/-- `equiv_F6_stmt` gives `equiv_F6a_stmt`. -/
theorem equiv_F6_stmt.F6a (h : equiv_F6_stmt) : equiv_F6a_stmt :=
  fun ι p m file h1 => h ι p m file h1.1

/-! ## Coverage statements -/

/-- **F4's programs**: on an F4 program in correspondence (`CorrP p m`), F4's run hypotheses,
`AddrAdmissible`, `NoWildAccess` and `NoDanglingObs` give `RunHypF6`. Clauses 2 and 4 follow from F4
(no pointer stores, no `ptrtoint`/pointer `icmp`); they rest on value typing, which only `CorrP p m`
gives (`f4?` checks constructs, not types: `F6CoverageCex.storeIllTypedP`, `unnamedIcmpP`). Clause 6
follows from F4's `load` types: `memTyOk` admits no `ptr` below F6, so every `load` type has no `ptr`
leaf (`ptrOffs_nil_of_ptrFree`) and `BadPtrMix` needs one; F4 memory may hold pointer bytes (`argv`),
but no F4 `load` reads them as a `ptr`. Clauses 1, 3 and 5 are premises. F4's run hypotheses exclude neither an access through a pointer with no
single allocation id nor an access through a freed block: every `RunHypF3.Bad` clause reads the address through
`ptrOf`, which is `none` at the constant `null` (`F6CoverageCex.nullLoadP`, `load i32, ptr null`, in
F4, F5 and F6), and F4's log keeps freed blocks (`logAfterLib`; `F6CoverageCex.uafAlignedP`,
`malloc`; `store`; `free`; `load`). Both sides are UB on those runs, so `equiv_F4` covers them. -/
def runHypF6_of_F4_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module), Equiv.Fragment.InF4 p → CorrP p m →
    GlueF4.RunHypF4 p → AddrAdmissible p → NoWildAccess p → NoDanglingObs p → RunHypF6 p

/-- **F5's programs**: the same from `InF5`, with the same premises. -/
def runHypF6_of_F5_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module), Equiv.Fragment.InF5 p → CorrP p m →
    GlueF4.RunHypF4 p → AddrAdmissible p → NoWildAccess p → NoDanglingObs p → RunHypF6 p

end Equiv.Whole.F6
