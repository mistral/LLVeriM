import Equiv.Whole.UBFreeF4AllocEndVecElem
import Equiv.Whole.UBFreePrefixLockProofF4

/-!
# The E-statements (statements only)

This file adds the following and changes nothing
upstream (`Kept`, `LogExact`, `Exact3`, `prefixLock_stmt` and the `*_of_ubfree_stmt` keep their
text):

* `vecPadD`: `vecPad` on `dtyp`.
* `LogExactE V`: `LogExact` with `≤` in place of `=` for the size, allowed only for the ghost set `V`
  of vecPad `alloca`s.
* `VecPadOnly`: every pointer into a `V` block is its `alloca`'s own local, at offset 0.
* `Exact3E`, `exact3E_of_exact3` (`V = ∅`), `AllocSzOkE`, `allocSzOkE_of_allocSzOk`.
* `InvXE`, `converse4E_stmt`. (The walk step at `InvXE` is stated at a context position:
  `UBFreeF4ConverseWalkXE.walkStep4XE_ctx_stmt`.)
* `prefixLockE_stmt` and the `*E_of_ubfree_stmt`, each with its reduction to the original through
  `keptE_of_kept`.

**The padding is not observable**. A `V` block is larger in
LLVM2Lean (`Ty.allocSize`, a power of two) than in Vellvm (`Store_size`), but F4 cannot observe
the difference:
* Addresses are related only through `μ` (`PtrRel`). F4 has no `ptrtoint`, `inttoptr` or pointer
  `icmp` (`FragmentX.opF6`, F6 only), and stores no pointers in memory.
* The padding bytes `[S, allocSize)` are never accessed (`VecPadOnly` with `allocEndVecElem`'s use
  rule).
* The only other reader of the size is LLVM2Lean's allocator: a larger block can make LLVM2Lean
  run out of memory earlier. That is `oom`, not UB, so it lies outside the converse, whose
  conclusions are all LLVM2Lean UB. On the forward side (`RelF4Walk`), `alloca_ne_oom_of_V` already
  bounds the LLVM2Lean block by twice the store size (`allocSize_le_two_mul_storeSize`), so the
  `≤` changes nothing there.

**Rule 6.** The positive witness uses the fixture `elem_ok.ll`. The
mutation is `allocend_v3i8.ll` (`UBFreeF4Examples.not_allocEndVecElem_v3`).
-/

namespace Equiv.Whole.UBFreeF4AllocEndVecE

open Equiv.Bridge (MemMap PtrMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos SegAt ptrOf)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable logG withLogG Reach4 Bad4 VSteps4)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 InvF4)
open Equiv.Whole.UBFreeF4 (Kept KeptE keptE_of_kept Setting UBFreeL AlignLCand BadIntrRange)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreeF4Converse4 (LogExact ConstExact HeapAlivePos IntrUnbound)
open Equiv.Whole.UBFreeF4Converse4 (Exact3)
open Equiv.Whole.UBFreePrefixLockProofF4 (LUb)
open LLVM2Lean.IR (Module Mem St)
open FVM (Orc)

set_option autoImplicit false

/-! ## The ghost set and the relaxed invariant -/

/-- `UBFreeF4.vecPad` read on the lowered type: an integer vector (`typ_to_dtyp`'s
`DTYPE_Array true`) whose byte size is not a power of two. -/
def vecPadD : dtyp → Bool
  | DTYPE_Array true n (DTYPE_Base (DTYPE_I sz)) =>
      let b := n.toNat * (sz.toNat / 8)
      !(b > 0 && b &&& (b - 1) == 0)
  | _ => false

/-- **`LogExact` relaxed on `V`**: the size clause is `=` as in `LogExact`, or, for an aid of the
ghost set `V` (vecPad `alloca`s, `exact_allocaE`), Vellvm's logged size is at most LLVM2Lean's
block size. Globals, `malloc` blocks and other `alloca`s never enter `V` and keep `=`. The
alignment clause is `LogExact`'s, unchanged. -/
def LogExactE (V : N → Prop) (q : mcfg dtyp) (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  ∀ aid le, logG q x aid = some le →
    ∃ b k, μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      (k.size = le.size.toNat ∨ (V aid ∧ le.size.toNat ≤ k.size)) ∧
      ((∀ al ∈ [1, 2, 4, 8], al ∣ k.align → al ∣ le.align.toNat) ∨ AlignLCand q x aid le k.align)

/-- `y` is the result of a `vecPadD` `alloca` of store size `S` in **the frame's own function**: a
definition of `q` whose block map is the frame's `bmap`. The frame pin is needed because
`allocEndVecElem` restricts `%y`'s uses only inside the definition that allocates it. A same-named
`%y` of another function is unconstrained. -/
def VecPadDef (q : mcfg dtyp) (bmap : rmap (block dtyp)) (y : raw_id) (S : N) : Prop :=
  ∃ d ∈ q.m_definitions, bmap = ocfg_map (blks (df_instrs d)) ∧
    ∃ blk ∈ (df_instrs d).blks, ∃ (t : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)), ((IId y, INSTR_Alloca t anns), md) ∈ blk.blk_code ∧
    vecPadD t = true ∧ Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t = S

/-- **Exact provenance of `V`**: every aid of `V` is logged. A pointer
with that provenance in a local of any frame (the top one and every caller's), at any depth of an
aggregate (`dvAids`), is the local's whole value, a pointer at the logged base,
held by the result of a vecPad `alloca` of the logged size in that frame's own function
(`VecPadDef` at the frame's `bmap`). No global holds one, and F4 stores no pointers in memory.
With `allocEndVecElem`, an access through it is a `load`/`store` of at most the store size at
offset 0, so it never reaches the padding. -/
def VecPadOnly (q : mcfg dtyp) (V : N → Prop) (x : VPos) : Prop :=
  ∀ a, V a → ∃ le, x.log a = some le ∧
    (∀ fs ∈ (x.top.bmap, x.st) :: x.callers.map (fun c => (c.frm.bmap, c.st)), ∀ y v,
      Maps.lookup y (locals fs.2) = some v → a ∈ Equiv.Whole.RelF3.dvAids v →
      ptrOf v = some (le.base, a) ∧ VecPadDef q fs.1 y le.size) ∧
    (∀ g v, Maps.lookup g (globals x.st) = some v → a ∉ Equiv.Whole.RelF3.dvAids v)

/-- **`Exact3` with the ghost set**: some `V` satisfies `LogExactE V` and `VecPadOnly V`, together
with `ConstExact` and `HeapAlivePos`, which are unchanged. -/
def Exact3E (q : mcfg dtyp) (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  ∃ V : N → Prop, LogExactE V q μ x mem ∧ VecPadOnly q V x ∧ ConstExact q μ x mem ∧ HeapAlivePos mem

/-- `Exact3` is `Exact3E` at `V = ∅`. This is the entry, from `exact3_main0_entry`. -/
theorem exact3E_of_exact3 {q : mcfg dtyp} {μ : MemMap} {x : VPos} {mem : Mem}
    (h : Exact3 q μ x mem) : Exact3E q μ x mem := by
  obtain ⟨hL, hC, hH⟩ := h
  refine ⟨fun _ => False, ?_, fun _ h => h.elim, hC, hH⟩
  intro aid le hl
  obtain ⟨b, k, h1, h2, h3, h4⟩ := hL aid le hl
  exact ⟨b, k, h1, h2, .inl h3, h4⟩

/-- **`AllocSzOk` relaxed**: LLVM2Lean's `alloca` size is Vellvm's store size, or at least it for a
`vecPadD` type (`Ty.storeSize_le_allocSize`). It no longer needs `AllocEndVec`. -/
def AllocSzOkE (q : mcfg dtyp) : Prop :=
  ∀ d ∈ q.m_definitions, ∀ blk ∈ (df_instrs d).blks, ∀ (iid : instr_id) (t : dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)),
    ((iid, INSTR_Alloca t anns), md) ∈ blk.blk_code →
    ∀ T : LLVM2Lean.IR.Ty, Equiv.Bridge.TyRel t T → T.sized = true →
      T.allocSize = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∨
      (vecPadD t = true ∧
        (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ≤ T.allocSize)

theorem allocSzOkE_of_allocSzOk {q : mcfg dtyp}
    (h : Equiv.Whole.UBFreeF4Converse4.AllocSzOk q) : AllocSzOkE q :=
  fun d hd blk hb iid t anns md hi T ht hs => .inl (h d hd blk hb iid t anns md hi T ht hs)

/-- **The program premise of the E-walk** (statement; proof obligation `allocSzOkE_lower`). It is
over every F4 program, with no `AllocEndVec`. -/
def allocSzOkE_lower_stmt : Prop :=
  ∀ p : Equiv.Fragment.Prog, Equiv.FragX.f4? p = true → AllocSzOkE (Equiv.Corr.lower p)

/-! ## The E-walk and the E-converse -/

/-- `UBFreePrefixLockProofF4.InvX` with `Exact3E` in place of its three middle conjuncts. -/
def InvXE (q : mcfg dtyp) (genv : rmap dvalue) (μ : MemMap) (d : VDef) (x : VPos) (cl : SegL) :
    LLVM2Lean.IR.Env → Mem → Prop :=
  fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ Exact3E q μ x mem ∧ IntrUnbound q genv

/-- **The converse at `InvXE`** (statement): `UBFreeF4Converse4.converse4_stmt` with `Exact3E` in the
invariant. The `BadAllocEnd` case at a `V` aid uses `VecPadOnly` (offset 0, access of at most the
logged size, so `inAlloc` holds), the other aids use the `=` side. -/
def converse4E_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    CorrWith ws (Equiv.Corr.lower p) m → InF4D (Equiv.Corr.lower p) → InF4L m →
    Equiv.FragX.f4? p = true → Equiv.Whole.UBFreeF4.AllocEndVecElem p →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
    LibTable (Equiv.Corr.lower p) F genv →
    MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXE (Equiv.Corr.lower p) genv μ d x cl) (some x) →
    BadUB4 (Equiv.Corr.lower p) F x →
    ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) x) → ¬ BadIntrRange F x →
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')

/-! ## The E-statements of `UBFreeF4` and the prefix lock, with their reductions -/

open Equiv.Whole.UBFreeF4 in
/-- **The prefix lock under `KeptE`**: `UBFreePrefixLockF4.prefixLock_stmt`, `Kept` → `KeptE`. -/
def prefixLockE_stmt : Prop :=
  ∀ p m file, Setting p m file → KeptE p →
    ∃ f args, startL m file = some (f, args) ∧
      ∀ o, LibOk m file o → ∀ F x, Reach4 p F x → BadUB4 (Equiv.Corr.lower p) F x →
        ∃ evs why s, runL m f args o = .ret evs (.error (.ub why), s)

theorem prefixLock_of_E (h : prefixLockE_stmt) : Equiv.Whole.UBFreePrefixLockF4.prefixLock_stmt :=
  fun p m file hS hK => h p m file hS (keptE_of_kept hK)

open Equiv.Whole.UBFreeF4 in
def accessAllocEndE_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → KeptE p → AllocEndOk4 p
open Equiv.Whole.UBFreeF4 in
def alignedRunE_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → KeptE p → AlignedProved p
open Equiv.Whole.UBFreeF4 in
def noConstWriteE_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → KeptE p → GlueF4.NoConstWrite p
open Equiv.Whole.UBFreeF4 in
def intrAccessOkE_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → KeptE p → IntrRestOk p
open Equiv.Whole.UBFreeF4 in
def freeOkE_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → KeptE p → GlueF4.FreeOk p
open Equiv.Whole.UBFreeF4 in
def putsDefinedE_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → KeptE p → GlueF4.PutsDefined p
open Equiv.Whole.UBFreeF4 in
def runF3On4E_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → KeptE p → GlueF4.RunF3On4 p
open Equiv.Whole.UBFreeF4 in
def runHypF4E_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → KeptE p → GlueF4.RunHypF4 p
open Equiv.Whole.UBFreeF4 in
/-- **`equiv_F4_of_ubfree` under `KeptE`**: `UBFreeF4.equiv_F4_of_ubfree_stmt`, `Kept` → `KeptE`. -/
def equiv_F4E_of_ubfree_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → UBFreeL m file → KeptE p → E1ok ι p m file

open Equiv.Whole.UBFreeF4 in
theorem accessAllocEnd_of_E (h : accessAllocEndE_of_ubfree_stmt) : accessAllocEnd_of_ubfree_stmt :=
  fun p m file hS hU hK => h p m file hS hU (keptE_of_kept hK)
open Equiv.Whole.UBFreeF4 in
theorem alignedRun_of_E (h : alignedRunE_of_ubfree_stmt) : alignedRun_of_ubfree_stmt :=
  fun p m file hS hU hK => h p m file hS hU (keptE_of_kept hK)
open Equiv.Whole.UBFreeF4 in
theorem noConstWrite_of_E (h : noConstWriteE_of_ubfree_stmt) : noConstWrite_of_ubfree_stmt :=
  fun p m file hS hU hK => h p m file hS hU (keptE_of_kept hK)
open Equiv.Whole.UBFreeF4 in
theorem intrAccessOk_of_E (h : intrAccessOkE_of_ubfree_stmt) : intrAccessOk_of_ubfree_stmt :=
  fun p m file hS hU hK => h p m file hS hU (keptE_of_kept hK)
open Equiv.Whole.UBFreeF4 in
theorem freeOk_of_E (h : freeOkE_of_ubfree_stmt) : freeOk_of_ubfree_stmt :=
  fun p m file hS hU hK => h p m file hS hU (keptE_of_kept hK)
open Equiv.Whole.UBFreeF4 in
theorem putsDefined_of_E (h : putsDefinedE_of_ubfree_stmt) : putsDefined_of_ubfree_stmt :=
  fun p m file hS hU hK => h p m file hS hU (keptE_of_kept hK)
open Equiv.Whole.UBFreeF4 in
theorem runF3On4_of_E (h : runF3On4E_of_ubfree_stmt) : runF3On4_of_ubfree_stmt :=
  fun p m file hS hU hK => h p m file hS hU (keptE_of_kept hK)
open Equiv.Whole.UBFreeF4 in
theorem runHypF4_of_E (h : runHypF4E_of_ubfree_stmt) : runHypF4_of_ubfree_stmt :=
  fun p m file hS hU hK => h p m file hS hU (keptE_of_kept hK)
open Equiv.Whole.UBFreeF4 in
theorem equiv_F4_of_E (h : equiv_F4E_of_ubfree_stmt) : equiv_F4_of_ubfree_stmt :=
  fun ι p m file hp hi hc hf hav hu hk => h ι p m file hp hi hc hf hav hu (keptE_of_kept hk)

end Equiv.Whole.UBFreeF4AllocEndVecE
