import Equiv.Ops.Result
import Equiv.Ops.MG
import ITree.Laws
import Equiv.Bridge.Mem
import Vellvm.Semantics.Handlers.Memory
import Vellvm.Semantics.Operations.Gep
import LLVM2Lean.IR.Sem.Gep
import Equiv.Ops.Agg
import Equiv.Bridge.MemLemmas
import Equiv.Bridge.Num

/-!
# The memory operations under `MemRel μ` (statements)

One theorem per operation: `load`, `store`, `alloca`, and the address computation `getelementptr`.
Each relates Vellvm's handler of the memory event to LLVM2Lean's operation, from states related by
`MemRel μ` (`Equiv/Bridge/Mem.lean`), at related operands (`ValRel`, `PtrRel`,
`Equiv/Bridge/Val.lean`).

## The two sides

* **Vellvm.** `handle_memoryM` (`Implementations/Memory.lean:200`) turns a `MemoryE` event into a
  `memM` computation, which `memM_interp` (`Handlers/Memory.lean:78`) runs on the memory state
  inside the interaction tree. `runMemE` below is `memM_interp` with `EOU` in place of the tree: the
  same answers to the choices (the address `next_key_with_alignment`, the provenance
  `next_provenance`, no exposed provenance), and `raise_oom`/`raise_ub`/`raise_error` for
  `Moom`/`Mub`/`Merr`. `memM_interp_eq_runMemE` states that it is `memM_interp` (through
  `EOU_to_itree`), so the theorems are about the handler the interpreter runs.
* **LLVM2Lean.** `Mem.loadU` (the load the semantics runs, `Mem.lean:1063`), `Mem.store`
  (`:1073`), `Mem.alloca` (`:1153`, at `allocaStep`'s size `n × allocSize`, `Step.lean:898`) on the
  memory, and `gep` (`Sem/Gep.lean:140`) in `MG Mem`, run at an oracle by `runMG`
  (`Equiv/Ops/MG.lean`).

## The result relation

`MemResultRel R r x` is `ResultRel` (`Equiv/Ops/Result.lean`) for operations that also return a
state: UB to UB, out of memory to out of memory, `R` between the final states and results, and the
same no-claim cases (Vellvm's `raise_error`, LLVM2Lean's `unsupported`/`illFormed`).
`MemResultRel.Strict` has no no-claim case; the theorems prove `Strict` wherever both sides are in
scope, and name the hypothesis that excludes each known difference.

## Hypotheses, each a recorded difference or scope restriction

* the accessed block is not dead: a load from a dead block is poison in LLVM2Lean, UB in Vellvm
  (**D-0001**), and `llvm.lifetime.*` is out of Vellvm's scope (**D-0028**);
* not hidden by a `tail` call (**D-0021**);
* aligned for LLVM2Lean: Vellvm's handler checks no alignment (**D-0002**, **D-0003**, **D-0009**; a
  `malloc` block, 16-aligned in LLVM2Lean and 8 in Vellvm, is **D-0039**);
* not read-only for a store: a store to a `constant` global is defined in Vellvm (**D-0008**); a
  function's slot is 8 writable bytes in Vellvm against a zero-size `.func` block;
* not a function's block at all: a load of a function's slot is defined in Vellvm, an
  out-of-bounds UB in LLVM2Lean (**D-0041**);
* the access ends within Vellvm's allocation whenever it ends within LLVM2Lean's block: LLVM2Lean's
  block is `allocSize`, Vellvm's allocation `store_size` (**D-0026**);
* a load does not read initialiser padding (`μ.pad`, **D-0027**);
* a load's leaves are whole bytes (**D-0012**, **D-0016**);
* the offset into the block is below `2^64` (addresses are `Z` in Vellvm);
* the pointer has the provenance of its allocation (`PtrRel.alloc`). `PtrRel` alone decides nothing
  about an access through a `noprov` or null-block pointer: those
  accesses are LLVM2Lean's `noprovAccess` (UB or `unsupported`) or a null dereference, against
  Vellvm's wildcard access, and are not stated here (an `inttoptr` access spanning two objects
  is **D-0038**).
* `alloca`: an out-of-memory LLVM2Lean result is a no-claim (Vellvm's infinite memory never runs
  out); a count whose size reaches `2^63` is UB in LLVM2Lean only (**D-0036**). The
  statement is on `Mem.alloca` with `startsDead = false` (`llvm.lifetime.*` is **D-0028**).

The statements carry `μ.PadOf gs` and change `μ` only by `MemMap.Le`.
`AddrAgree` (addresses) is not needed: `MemRel` holds whatever addresses the oracle gives LLVM2Lean.

## `getelementptr`

`gep_agree` (no flags, `ResultRel`) covers every related input; `gep_agree_strict` makes both sides
claim on a well-formed path (`GepPathOk`) through a type whose layout is the same on both sides
(`LayoutAgree`; a struct field offset may differ, **D-0006**). The pointer cases are all of
`PtrRel`'s, `nullBlockWild` included. With flags: the poison cases that
both sides decide from the indices alone (`gep_nuw_neg_poison`), an `inbounds` step off the null
pointer (`gep_inbounds_null_poison`), and a flagged computation that stays inside an allocation's
block (`gep_flags_in_object`; `gep_flags_in_object_fit` drops its `nuw` index condition for
`hfit`, that LLVM2Lean's block does not wrap the address space, which `Mem.Wf.fits` gives). An
`inbounds` step out of its object is poison in LLVM2Lean only
(**D-0007**); a `nusw`/`nuw` wrap test reads the block's address, which differs (**D-0020**).

No proof in this file uses `sorry`. `LoadAgree`, `LoadAgreeStrict` and `StoreAgree` are
statement-only Props.
-/

namespace Equiv.Ops

open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (memM Mret Moom Mub Merr Mget Mput Mchoose Cnext_key
  Cfresh_prov Cexposed_prov)
open Vellvm.Semantics.LLVMEvents (Alloca Load Store)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## Running Vellvm's memory monad -/

/-- **Vellvm's memory computation run from a state**, as `memM_interp` runs it
(`Handlers/Memory.lean:78`), with `EOU` for the interaction tree's failure events. -/
def runMemE {X : Type} : memM X → VState → EOU (VState × X)
  | Mret x, s => .raise_ret (s, x)
  | Moom e, _ => .raise_oom e
  | Mub e, _ => .raise_ub e
  | Merr e, _ => .raise_error e
  | Mget k, s => runMemE (k s) s
  | Mput s' k, _ => runMemE (k ()) s'
  | Mchoose (Cnext_key _ align) k, s =>
      runMemE (k (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        s.state_memory_stack.Memory_stack_memory align)) s
  | Mchoose Cfresh_prov k, s =>
      let p' := Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance
      runMemE (k p') { state_memory_stack := s.state_memory_stack, state_provenance := p' }
  | Mchoose Cexposed_prov k, s => runMemE (k none) s

/-- `runMemE` of a bind: run the first computation, then the continuation from its final state. -/
theorem runMemE_bind {X Y : Type} (c : memM X) (k : X → memM Y) (s : VState) :
    runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind c k) s =
      (runMemE c s >>= fun (s', x) => runMemE (k x) s') := by
  induction c generalizing s with
  | Mret x => rfl
  | Moom e => rfl
  | Mub e => rfl
  | Merr e => rfl
  | Mget g ih => exact ih s s
  | Mput s' g ih => exact ih () s'
  | Mchoose c g ih =>
    cases c with
    | Cnext_key _ _ => exact ih _ s
    | Cexposed_prov => exact ih _ s
    | Cfresh_prov => exact ih _ _

/-- `runMemE` of `lift`: the `EOU` computation, the state unchanged. -/
theorem runMemE_lift {X : Type} (c : EOU X) (s : VState) :
    runMemE (Vellvm.Semantics.Interfaces.Memory.lift c) s = (fun x => (s, x)) <$> c := by
  cases c <;> rfl

/-- `runMemE` is the interpreter's `memM_interp`: the tree it builds is `runMemE`'s result as a
tree. -/
theorem memM_interp_eq_runMemE {E : Type → Type} [Vellvm.Semantics.LLVMEvents.FailureE -< E]
    [Vellvm.Semantics.LLVMEvents.UBE -< E] [Vellvm.Semantics.LLVMEvents.OOME -< E] {X : Type}
    (m : memM X) (s : VState) :
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := E) m s =
      Vellvm.Semantics.LLVMEvents.EOU_to_itree (runMemE m s) := by
  induction m generalizing s with
  | Mret x => rfl
  | Moom e => rfl
  | Mub e => rfl
  | Merr e => rfl
  | Mget k ih => simp only [Vellvm.Semantics.Handlers.Memory.memM_interp, runMemE, ih]
  | Mput s' k ih => simp only [Vellvm.Semantics.Handlers.Memory.memM_interp, runMemE, ih]
  | Mchoose c k ih =>
    cases c with
    | Cnext_key _ _ => simp only [Vellvm.Semantics.Handlers.Memory.memM_interp, runMemE]; exact ih _ _
    | Cexposed_prov => simp only [Vellvm.Semantics.Handlers.Memory.memM_interp, runMemE]; exact ih _ _
    | Cfresh_prov =>
      simp only [Vellvm.Semantics.Handlers.Memory.memM_interp, runMemE,
        Vellvm.Semantics.Handlers.Memory.fresh_provenance]
      exact (ITree.bind_ret_l _ _).trans (ih _ _)

/-! ## The result relation of a memory operation -/

/-- **The result of an operation on memory** (module docstring): `ResultRel` with the states.
`R` relates Vellvm's final state and result to LLVM2Lean's result and final memory. -/
inductive MemResultRel {X Y : Type} (R : VState × X → Y × Mem → Prop) :
    EOU (VState × X) → Except Outcome (Y × Mem) → Prop where
  | ub (s : _root_.string) (why : String) : MemResultRel R (.raise_ub s) (.error (.ub why))
  | oom (s : _root_.string) : MemResultRel R (.raise_oom s) (.error .oom)
  | val (a : VState × X) (b : Y × Mem) : R a b → MemResultRel R (.raise_ret a) (.ok b)
  /-- No claim: Vellvm fails. -/
  | noClaimV (s : _root_.string) (x : Except Outcome (Y × Mem)) : MemResultRel R (.raise_error s) x
  /-- No claim: LLVM2Lean does not support the operation, or finds it ill-formed. -/
  | noClaimL (r : EOU (VState × X)) (e : Outcome) : Outcome.NoClaim e → MemResultRel R r (.error e)

/-- **`MemResultRel` with both sides in scope**: no no-claim case. -/
inductive MemResultRel.Strict {X Y : Type} (R : VState × X → Y × Mem → Prop) :
    EOU (VState × X) → Except Outcome (Y × Mem) → Prop where
  | ub (s : _root_.string) (why : String) : MemResultRel.Strict R (.raise_ub s) (.error (.ub why))
  | oom (s : _root_.string) : MemResultRel.Strict R (.raise_oom s) (.error .oom)
  | val (a : VState × X) (b : Y × Mem) : R a b → MemResultRel.Strict R (.raise_ret a) (.ok b)

theorem MemResultRel.Strict.toMemResultRel {X Y : Type} {R : VState × X → Y × Mem → Prop}
    {r : EOU (VState × X)} {x : Except Outcome (Y × Mem)} :
    MemResultRel.Strict R r x → MemResultRel R r x
  | .ub s why => .ub s why
  | .oom s => .oom s
  | .val a b h => .val a b h

/-! ## Common hypotheses -/

/-- Vellvm's pointer value. -/
abbrev vptr (a : VPtr) : dvalue := .DVALUE_Base (.DVALUE_Pointer a)

/-- Vellvm's pointer type. -/
abbrev ptrT : dtyp := .DTYPE_Base .DTYPE_Pointer

/-- LLVM2Lean's pointer into block `b` for Vellvm's address `addr` in the allocation at `base`
(`PtrRel.alloc`). -/
abbrev blockPtr (b : LLVM2Lean.IR.BlockId) (addr base : Z) : Ptr :=
  ⟨b, BitVec.ofInt 64 (addr.toInt - base.toInt), []⟩

/-- **An access of `n` bytes at alignment `al` through `q` that no recorded difference touches**
for the block's metadata `k`, if it exists:
* not dead (D-0001, D-0028);
* alive: not hidden by a `tail` call (D-0021), aligned for LLVM2Lean (D-0002, D-0003, D-0009, D-0039), and
  for a write, not read-only (D-0008);
* the access ends within Vellvm's allocation (`vsize` bytes) when it ends within LLVM2Lean's block
  (D-0026);
* not in a function's block: Vellvm's function slot holds 8 bytes, LLVM2Lean's `.func` block none
  (**D-0041**). -/
structure AccessOk (m : Mem) (q : Ptr) (n al vsize : Nat) (write : Bool) : Prop where
  notDead : ∀ k, m.meta? q.blk = some k → k.live ≠ .dead
  notHidden : ∀ k, m.meta? q.blk = some k → k.live = .alive → k.hidden = false
  aligned : ∀ k, m.meta? q.blk = some k → k.live = .alive → k.alignsAt q.off al
  writable : ∀ k, m.meta? q.blk = some k → k.live = .alive → write = true → k.readOnly = false
  size : ∀ k, m.meta? q.blk = some k → q.off.toNat + n ≤ k.size → q.off.toNat + n ≤ vsize
  notFunc : ∀ k, m.meta? q.blk = some k → k.kind ≠ .func

/-- The leaves of `t` are whole bytes (D-0012, D-0016). -/
def WholeLeaves (t : Ty) : Prop := ∀ o u, (o, u) ∈ t.leaves 0 → u.bits % 8 = 0

/-- Vellvm's store size of `dt` is LLVM2Lean's of `t` (at related types this is a lemma to prove
alongside; stated as a hypothesis while the size bridge is open). -/
def StoreSizeAgree (dt : dtyp) (t : Ty) : Prop :=
  (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = t.storeSize

/-! ## `load` -/

/-- **`load`** through an allocation's pointer (`PtrRel.alloc`), from related memories: the same
UB, or related values and unchanged states; LLVM2Lean's refusals (`Fixed.loadRefusal`: an
unspecified byte, address bits read as data) and Vellvm's errors are no-claims. **Statement
only**, a `Prop` with no claim. The proved forms
(`Equiv/Ops/MemLoad.lean`, `Equiv/Ops/MemAgg.lean`) add scope hypotheses this
statement lacks: the offset bound on both sides, a non-zero store size, `LayoutAgree` (a
struct field offset may differ, D-0006) and byte-sized vector elements; without them this
`Prop` is not claimed to hold. -/
def LoadAgree : Prop :=
  ∀ (μ : MemMap) (gs) (s : VState) (m : Mem) (_hmem : MemRel μ s m)
    (_hpad : μ.PadOf gs) (dt : dtyp) (t : Ty) (_hty : TyRel dt t) (_hst : t.storable = true)
    (_hss : StoreSizeAgree dt t) (_hwl : WholeLeaves t)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (_hι : μ.ι.blockOf aid = some (b, base)) (_hoff : addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (_hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
    (_hnopad : ∀ i < t.storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false),
    MemResultRel (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι dt v w)
      (runMemE (handle_memoryM (Load dt (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m))

/-- **`load`, both sides in scope**: when LLVM2Lean does not refuse the bytes it reads
(`Fixed.loadRefusal`), `LoadAgree` holds without no-claims. Statement only, as `LoadAgree`. -/
def LoadAgreeStrict : Prop :=
  ∀ (μ : MemMap) (gs) (s : VState) (m : Mem) (_hmem : MemRel μ s m)
    (_hpad : μ.PadOf gs) (dt : dtyp) (t : Ty) (_hty : TyRel dt t) (_hst : t.storable = true)
    (_hss : StoreSizeAgree dt t) (_hwl : WholeLeaves t)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (_hι : μ.ι.blockOf aid = some (b, base)) (_hoff : addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (_hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
    (_hnopad : ∀ i < t.storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (_href : LLVM2Lean.IR.Fixed.loadRefusal m.fixedOf t
      (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) = none),
    MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι dt v w)
      (runMemE (handle_memoryM (Load dt (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m))

/-! ## `store` -/

/-! `store_agree` is proved in `Equiv/Ops/MemAgg.lean`, after the serialiser (`ser_ok`), which needs
this file's `LayoutAgree`. Its hypotheses are `LayoutAgree` rather than `TyRel` (a struct field
offset may differ, D-0006), `ByteVecs` (G1), a two-sided offset bound (F7) and a non-zero store size. -/

/-! ## `alloca` -/

/-- **Vellvm's allocation ids in `μ` are already issued**: every id `μ` maps is at most Vellvm's
provenance counter. `fresh_provenance` returns the counter's successor, so the id of a new
allocation is not yet in `μ` (`MemRel` alone does not bound `μ`'s domain). `alloca_agree` takes it
and gives it back for the extended map, so it is an invariant alongside `MemRel`. The second
conjunct bounds the Vellvm-only ids (`μ.vo`) the same way, so that the next id
is neither mapped nor Vellvm-only (`fresh`, `fresh_vo`). -/
def ProvBound (μ : MemMap) (s : VState) : Prop :=
  (∀ aid e, μ.ι.blockOf aid = some e → aid.toNat ≤ s.state_provenance.toNat) ∧
  (∀ aid, μ.vo aid = true → aid.toNat ≤ s.state_provenance.toNat)

theorem next_provenance_toNat_gt (p : N) :
    p.toNat < (Vellvm.Semantics.Interfaces.Provenance.next_provenance p).toNat := by
  change p.toNat < (N.succ p).toNat
  rcases p with _ | p <;> simp [N.succ, N.toNat, Pos.toNat_succ]

/-- The next allocation id is not in `μ`. -/
theorem ProvBound.fresh {μ : MemMap} {s : VState} (h : ProvBound μ s) :
    μ.ι.blockOf (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance) = none := by
  cases hb : μ.ι.blockOf _ with
  | none => rfl
  | some e =>
    have := h.1 _ e hb
    have := next_provenance_toNat_gt s.state_provenance
    omega

/-- The next allocation id is not Vellvm-only. -/
theorem ProvBound.fresh_vo {μ : MemMap} {s : VState} (h : ProvBound μ s) :
    μ.vo (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance) = false := by
  cases hb : μ.vo _ with
  | false => rfl
  | true =>
    have := h.2 _ hb
    have := next_provenance_toNat_gt s.state_provenance
    omega

/-- The next allocation id is not `VOnly`. -/
theorem ProvBound.fresh_not_vonly {μ : MemMap} {s : VState} (h : ProvBound μ s) :
    ¬ VOnly μ.ι μ.vo (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance) :=
  fun hv => by
    have h1 : μ.vo _ = true := hv.1
    rw [h.fresh_vo] at h1; cases h1

/-- `ProvBound` reads only `μ` and Vellvm's provenance counter. `load`, `store` and `gep` change
neither (`load` leaves the state unchanged, `store` writes only the memory stack, `gep` touches no
state), so they preserve it by this lemma. The initial `ProvBound` is
established at program entry with `MemRel` and `VFrameBytes`. -/
theorem ProvBound.of_counter {μ : MemMap} {s s' : VState} (h : ProvBound μ s)
    (hc : s.state_provenance.toNat ≤ s'.state_provenance.toNat) : ProvBound μ s' :=
  ⟨fun aid e he => Nat.le_trans (h.1 aid e he) hc, fun aid he => Nat.le_trans (h.2 aid he) hc⟩

/-- A shrinking map (e.g. `μ` itself after an op that adds no allocation) keeps `ProvBound`. -/
theorem ProvBound.of_sub {μ μ' : MemMap} {s : VState} (h : ProvBound μ s)
    (hsub : ∀ aid e, μ'.ι.blockOf aid = some e → μ.ι.blockOf aid = some e)
    (hvo : ∀ aid, μ'.vo aid = true → μ.vo aid = true) : ProvBound μ' s :=
  ⟨fun aid e he => h.1 aid e (hsub aid e he), fun aid he => h.2 aid (hvo aid he)⟩

/-! ### Vellvm's `alloca`, run (helpers) -/

namespace AllocaAux
open Vellvm.Utils.ListUtil

theorem nat_double_acc_eq (n acc : Nat) : nat_double_acc n acc = acc + 2 * n := by
  induction n generalizing acc with
  | zero => simp [nat_double_acc]
  | succ k ih => simp only [nat_double_acc, ih]; omega

theorem pos_to_nat_safe_eq (p : positive) : pos_to_nat_safe p = p.toNat := by
  induction p with
  | xH => rfl
  | xO p ih => simp [pos_to_nat_safe, nat_double, nat_double_acc_eq, ih]
  | xI p ih => simp [pos_to_nat_safe, nat_double, nat_double_acc_eq, ih]

theorem N_to_nat_safe_eq (n : N) : N_to_nat_safe n = n.toNat := by
  cases n with
  | N0 => rfl
  | Npos p => exact pos_to_nat_safe_eq p

theorem seq_map_acc_go_const {A} (x : A) (acc : List A) (cur : N) (k : Nat) :
    seq_map_acc_go (fun _ => x) acc cur k = acc.reverse ++ List.replicate k x := by
  induction k generalizing acc cur with
  | zero => simp [seq_map_acc_go, List.reverseAux_eq]
  | succ k ih =>
    simp only [seq_map_acc_go, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [← List.replicate_succ, List.replicate_succ']

theorem concat_acc_go_eq {A} (ls : List (List A)) (acc : List A) :
    concat_acc_go ls acc = (ls.flatten.reverse ++ acc) := by
  induction ls generalizing acc with
  | nil => simp [concat_acc_go]
  | cons l ls ih => simp [concat_acc_go, ih, List.reverseAux_eq]

theorem concat_acc_eq' {A} (ls : List (List A)) : concat_acc ls = ls.flatten := by
  simp [concat_acc, concat_acc_go_eq, List.reverseAux_eq]

theorem length_h_eq {A} (l : List A) (acc : N) : (N.length_h l acc).toNat = l.length + acc.toNat := by
  induction l generalizing acc with
  | nil => simp [N.length_h]
  | cons a l ih =>
    simp only [N.length_h, List.length_cons]
    rw [ih, Equiv.Bridge.Num.N_add_toNat]; simp [N.toNat]; omega

theorem N_length_toNat {A} (l : List A) : (N.length l).toNat = l.length := by
  have := length_h_eq l N0; simpa [N.length] using this

end AllocaAux

namespace AllocaAux
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.LLVMEvents (Alloca)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

open Vellvm.Semantics.EOU (EOU raise_ret)
open Vellvm.Utils.ListUtil

theorem runMemE_bind' {X Y : Type} (c : memM X) (k : X → memM Y) (s : VState) :
    runMemE (c >>= k) s = (runMemE c s >>= fun (s', x) => runMemE (k x) s') := runMemE_bind c k s
theorem runMemE_pure {X : Type} (x : X) (s : VState) : runMemE (pure x : memM X) s = .raise_ret (s, x) := rfl
theorem EOU_bind_ret {X Y : Type} (x : X) (k : X → EOU Y) : (raise_ret x >>= k) = k x := rfl
theorem EOU_pure_eq' {X : Type} (x : X) : (pure x : EOU X) = raise_ret x := rfl
theorem EOU_map_ret {X Y : Type} (x : X) (k : X → Y) : (k <$> raise_ret x : EOU Y) = raise_ret (k x) := rfl

theorem seq_map_monad_acc_go_ret {A : Type} (f : N → EOU A) (g : Nat → A)
    (hf : ∀ i, f i = raise_ret (g i.toNat)) (acc : List A) (cur : N) (k : Nat) :
    seq_map_monad_acc_go f acc cur k =
      raise_ret (acc.reverse ++ (List.range k).map fun j => g (cur.toNat + j)) := by
  induction k generalizing acc cur with
  | zero => simp [seq_map_monad_acc_go, List.reverseAux_eq]; rfl
  | succ k ih =>
    simp only [seq_map_monad_acc_go, hf]
    show seq_map_monad_acc_go f _ _ k = _
    rw [ih, List.range_succ_eq_map, Equiv.Bridge.Num.N_succ_toNat]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem map_monad_acc_loop_ret {A B : Type} (f : A → EOU B) (h : A → B)
    (hf : ∀ a, f a = raise_ret (h a)) (acc : List B) (l : List A) :
    map_monad_acc.loop f acc l = raise_ret (acc.reverse ++ l.map h) := by
  induction l generalizing acc with
  | nil => simp [map_monad_acc.loop, List.reverseAux_eq]; rfl
  | cons a l ih =>
    simp only [map_monad_acc.loop, hf]
    show map_monad_acc.loop f _ l = _
    rw [ih]; simp

theorem byte_size_one :
    Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp
      (Vellvm.Syntax.DynamicTypes.DTYPE_Base (Vellvm.Syntax.DynamicTypes.DTYPE_B 8)) = Npos xH := by
  decide +kernel

theorem get_consecutive_ptrs_eq (addr : Z) (pr) (n : N) :
    get_consecutive_ptrs (addr, pr) n =
      raise_ret ((List.range n.toNat).map fun j : Nat => (Z.ofInt (addr.toInt + j), pr)) := by
  unfold get_consecutive_ptrs Vellvm.Semantics.Interfaces.IPtr.intptr_seq seq_map_monad_acc
  rw [seq_map_monad_acc_go_ret _ (fun j => Z.of_N (N.ofNat j)) (fun i => by
    show raise_ret _ = _; rw [Equiv.Bridge.Num.N_ofNat_toNat]), N_to_nat_safe_eq]
  simp only [List.reverse_nil, List.nil_append, EOU_bind_ret]
  unfold map_monad_acc
  rw [map_monad_acc_loop_ret _ (fun ix => (Z.add addr (Z.mul (Z.of_N (Npos xH)) ix), pr)) (fun ix => by
    unfold ptr_byte_offset; rw [byte_size_one]; rfl)]
  simp only [List.reverse_nil, List.nil_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Prod.mk.injEq, and_true]
  apply Z.toInt_inj
  simp [Equiv.Bridge.Num.Z_add_toInt, Equiv.Bridge.Num.Z_mul_toInt, Equiv.Bridge.Num.Z_of_N_toInt,
    Equiv.Bridge.Num.N_toNat_ofNat, Z.toInt_ofInt]

theorem int_to_ptr_eq (a : Z) (pr) :
    (Vellvm.Semantics.Interfaces.Pointer.int_to_ptr a pr : EOU VPtr) = raise_ret (a, pr) := rfl
theorem prov_aid (p : N) :
    Vellvm.Semantics.Interfaces.Provenance.allocation_id_to_prov
      (Vellvm.Semantics.Interfaces.Provenance.provenance_to_allocation_id p) = some [p] := rfl
theorem EOU_bind_assoc {X Y W : Type} (c : EOU X) (k : X → EOU Y) (k' : Y → EOU W) :
    (c >>= k >>= k') = (c >>= fun x => k x >>= k') := by cases c <;> rfl

theorem add_block_to_stack_run (s : VState) (aid : N) (addr : Z) (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte) :
    runMemE (add_block_to_stack (some aid) (addr, some [aid]) (allocPtrs aid addr bytes.length) bytes) s =
      raise_ret (s.allocStack aid addr bytes, ()) := by
  rfl

theorem alloca_run (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N) (s : VState)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false) :
    let aid := Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance
    let al := match align with
      | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment
      | some a => a
    let addr := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      s.state_memory_stack.Memory_stack_memory al
    let bytes := concat_acc (repeatN n (generate_poison_bytes dt))
    runMemE (handle_memoryM (Alloca dt n align)) s =
      raise_ret (VState.allocStack { state_memory_stack := s.state_memory_stack, state_provenance := aid }
          aid addr bytes,
        .DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) := by
  intro aid al addr bytes
  simp only [handle_memoryM, allocate_dtyp, hv, Bool.false_eq_true, ite_false, allocate_bytes,
      fresh_prov, runMemE_bind', runMemE_pure, EOU_bind_ret, allocate_bytes_with_pr,
      Allocate_bytes_with_pr, get_free_block, next_key, Mnext_key, Mfresh_prov, runMemE, runMemE_lift]
  dsimp only [Vellvm.Semantics.Interfaces.Pointer.int_to_ptr, Vellvm.Semantics.Implementations.Pointer.PIV,
    Vellvm.Semantics.Interfaces.Provenance.allocation_id_to_prov, Vellvm.Semantics.Interfaces.Provenance.provenance_to_allocation_id,
    Vellvm.Semantics.Implementations.Provenance.ProvenanceV, Vellvm.Semantics.Interfaces.IPtr.from_Z, IPZ]
  simp only [EOU_pure_eq', EOU_bind_ret, EOU_map_ret, EOU_bind_assoc, Option.map_eq_map, Option.map_some,
    get_consecutive_ptrs_eq]
  have hl : (List.range (N.length bytes).toNat).map (fun j : Nat => (Z.ofInt (addr.toInt + j), some [aid])) =
      allocPtrs aid addr bytes.length := by rw [N_length_toNat]; rfl
  change (runMemE (add_block_to_stack (some aid) (addr, some [aid])
      ((List.range (N.length bytes).toNat).map (fun j : Nat => (Z.ofInt (addr.toInt + j), some [aid]))) bytes) _ >>= _) = _
  rw [hl, add_block_to_stack_run]
  rfl

end AllocaAux
namespace AllocaAux

theorem pad_to_ge (al sz : N) : sz.toNat ≤ (Vellvm.Semantics.Handlers.Memory.pad_to al sz).toNat := by
  unfold Vellvm.Semantics.Handlers.Memory.pad_to
  show sz.toNat ≤ (N.add _ _).toNat
  rw [Equiv.Bridge.Num.N_add_toNat]; omega

theorem find_none_of_gt {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A) (a : Z)
    (h : ∀ k, Vellvm.Utils.IntMaps.IM_greatest_key mem = some k → k.toInt < a.toInt) :
    Vellvm.Utils.IntMaps.IM.find a mem = none := by
  let T : Std.TreeMap Z A Vellvm.Utils.IntMaps.IM.cmp := mem
  show T.get? a = none
  cases hg : T.get? a with
  | none => rfl
  | some v =>
    exfalso
    have hm : a ∈ T := by
      rw [Std.TreeMap.mem_iff_isSome_getElem?]; rw [← Std.TreeMap.get?_eq_getElem?, hg]; rfl
    have hs := Std.TreeMap.isSome_maxKey?_of_mem hm
    have hle := Std.TreeMap.le_maxKey?_of_mem hm rfl
    have hk := h _ (Option.some_get hs).symm
    generalize T.maxKey?.get hs = km at hle hk
    have e : Vellvm.Utils.IntMaps.IM.cmp a km = compareOn Z.toInt a km := by
      rw [Vellvm.Utils.IntMaps.IM.cmp_eq_compareOn]
    rw [e] at hle
    simp only [compareOn] at hle
    rw [Int.isLE_compare] at hle
    omega

theorem next_key_fresh {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A) (al : N) (i : Nat) :
    Vellvm.Utils.IntMaps.IM.find
      (Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment mem al).toInt + i)) mem = none := by
  apply find_none_of_gt
  intro k hk
  unfold Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  rw [hk]
  simp only [Z.toInt_ofInt, Equiv.Bridge.Num.Z_of_N_toInt]
  have h1 := pad_to_ge al (1 + Z.to_N k)
  have h2 : (1 + Z.to_N k : N).toNat = 1 + k.toInt.toNat := by
    show (N.add _ _).toNat = _
    rw [Equiv.Bridge.Num.N_add_toNat, Equiv.Bridge.Num.Z_to_N_toNat]; rfl
  omega

end AllocaAux

namespace AllocaAux
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.LLVMEvents (Alloca)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open LLVM2Lean.IR (Mem Ty Ptr Outcome)

theorem bytes_eq (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) :
    Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN n (generate_poison_bytes dt)) =
      List.replicate (n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat)
        Vellvm.Semantics.MemoryBytes.poison_memory_byte := by
  rw [concat_acc_eq', Equiv.Ops.repeatN_eq]
  unfold generate_poison_bytes generate_num_poison_bytes generate_num_poison_bytes_h
    Vellvm.Utils.ListUtil.seq_map_acc
  rw [seq_map_acc_go_const, N_to_nat_safe_eq]
  simp only [List.reverse_nil, List.nil_append, List.flatten_replicate_replicate]
  rfl

theorem dtyp_eqb_void {dt : Vellvm.Syntax.DynamicTypes.dtyp} {t : Ty} (hty : TyRel dt t)
    (hvoid : t ≠ .void) :
    Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false := by
  unfold Vellvm.Syntax.DynamicTypes.dtyp_eqb
  split
  next _ hdt _ => subst hdt; cases hty; exact absurd rfl hvoid
  · rfl

theorem allocSize_pos {t : Ty} (h : 0 < t.allocSize) : 0 < t.storeSize := by
  unfold Ty.allocSize LLVM2Lean.IR.Layout.allocSize LLVM2Lean.IR.alignTo at h
  unfold Ty.storeSize
  split at h
  · exact h
  · rename_i ha
    rcases Nat.eq_zero_or_pos t.layout.storeSize with h0 | h0
    · rw [h0] at h
      have : (0 + t.layout.align - 1) / t.layout.align = 0 :=
        Nat.div_eq_of_lt (by omega)
      rw [this] at h; simp at h
    · exact h0

theorem alloca_cases {m : Mem} {size al c : Nat} (hfr : m.frames ≠ [])
    (hmax : size < Mem.maxAlloc) :
    (∃ q m', m.alloca size al false c = .ok (q, m')) ∨ m.alloca size al false c = .error .oom := by
  unfold Mem.alloca
  cases hf : m.frames with
  | nil => exact absurd hf hfr
  | cons fr frs =>
    simp only [show ¬ Mem.maxAlloc ≤ size by omega, ite_false]
    cases ha : m.alloc size al .stack (if false then .dead else .alive) c with
    | ok r => left; exact ⟨_, _, rfl⟩
    | error e =>
      right
      unfold Mem.alloc at ha
      split at ha
      · cases ha
      · cases ha; rfl

end AllocaAux

open AllocaAux in
/-- **`alloca`** of `n` elements of a non-void type, in a function frame, below LLVM2Lean's
`2^63` bytes: unless LLVM2Lean runs out of memory, both allocate, and an extension `μ'` of
`μ` relates the memories and the two new pointers. LLVM2Lean's block is `n × allocSize`, Vellvm's
allocation `n × store_size` (D-0026, `μ'.size`); the alignment and the oracle's answer `c` change
only addresses, which `MemRel` does not relate. `alloca_agree_ext` also names `μ'`: `μ` extended by
the new allocation, mapped to LLVM2Lean's new block with Vellvm size `n × storeSize`. -/
theorem alloca_agree_ext' (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hw : m.Wf) (hprov : ProvBound μ s)
    (dt : dtyp) (t : Ty) (hty : TyRel dt t) (hvoid : t ≠ .void)
    (hss : StoreSizeAgree dt t)
    (n : N) (align : Option N) (al c : Nat) (hfr : m.frames ≠ [])
    (hmax : n.toNat * t.allocSize < Mem.maxAlloc)
    (hoom : (Mem.alloca m (n.toNat * t.allocSize) al false c).map Prod.fst ≠ .error .oom) :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemRel μ' s' m' ∧ ProvBound μ' s' ∧
        ValRel μ'.ι ptrT v (.ptr (.val q)) ∧
        ∃ aid addr, μ.ι.blockOf aid = none ∧ μ' = μ.extend aid q.blk addr (n.toNat * t.storeSize) ∧
          v = .DVALUE_Base (.DVALUE_Pointer (addr, some [aid])))
      (runMemE (handle_memoryM (Alloca dt n align)) s)
      (Mem.alloca m (n.toNat * t.allocSize) al false c) := by
  rcases alloca_cases (al := al) (c := c) hfr hmax with ⟨q, m', hL⟩ | hL
  rotate_left
  · rw [hL] at hoom; exact absurd rfl hoom
  rw [hL, alloca_run dt n align s (dtyp_eqb_void hty hvoid), bytes_eq]
  refine .val _ _ ?_
  generalize hsz : n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = k
  have hk : k = n.toNat * t.storeSize := by rw [← hsz, hss]
  have haid := hprov.fresh
  have hvo := hprov.fresh_vo
  have hnx : (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance).toNat =
      s.state_provenance.toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance = aid at haid hvo hnx ⊢
  generalize hal : (match align with
      | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment
      | some a => a) = va
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      s.state_memory_stack.Memory_stack_memory va = addr
  have hq : q = ⟨q.blk, 0, []⟩ := by
    obtain ⟨hq, -⟩ := LLVMKit.MemOps.alloca_new hL; rw [hq]
  have hm0 : MemRel μ { state_memory_stack := s.state_memory_stack, state_provenance := aid } m :=
    MemRel.of_memory_stack (s := s) (s' := { state_memory_stack := s.state_memory_stack, state_provenance := aid }) rfl hmem
  have hfree : ∀ i < (List.replicate k Vellvm.Semantics.MemoryBytes.poison_memory_byte).length,
      Vellvm.Semantics.Implementations.Memory.read_byte_raw_mem
        (Vellvm.Semantics.Implementations.Memory.Memory_stack_memory
          (Vellvm.Semantics.Implementations.Memory.state_memory_stack
            { state_memory_stack := s.state_memory_stack, state_provenance := aid }))
        (Z.ofInt (addr.toInt + i)) = none := fun i _ => by
    rw [← haddr]; exact next_key_fresh _ _ i
  have hsize : (List.replicate k Vellvm.Semantics.MemoryBytes.poison_memory_byte).length ≤
      n.toNat * t.allocSize := by
    rw [List.length_replicate, hk]; exact Nat.mul_le_mul_left _ (Ty.storeSize_le_allocSize t)
  have hpos : 0 < n.toNat * t.allocSize →
      0 < (List.replicate k Vellvm.Semantics.MemoryBytes.poison_memory_byte).length := fun h => by
    rw [List.length_replicate, hk]
    exact Nat.mul_pos (Nat.pos_of_mul_pos_right h) (allocSize_pos (Nat.pos_of_mul_pos_left h))
  have hR := MemRel.alloc_fresh hm0 hw aid haid hvo addr _
    (fun mb hmb => (List.mem_replicate.mp hmb).2) hfree hL hsize hpos
  refine ⟨_, MemMap.le_extend haid hvo q.blk addr _, hR, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x e hx
    show x.toNat ≤ aid.toNat
    by_cases hxa : x = aid
    · subst hxa; exact Nat.le_refl _
    · have : μ.ι.blockOf x = some e := by simpa [MemMap.extend, hxa] using hx
      have := hprov.1 x e this; omega
  · intro x hx
    show x.toNat ≤ aid.toNat
    have := hprov.2 x hx; omega
  · refine .ptr _ _ ?_
    rw [hq]; exact MemRel.alloc_fresh_ptr μ aid q.blk addr _
  · exact ⟨aid, addr, haid, by rw [List.length_replicate, hk], rfl⟩

/-- `alloca_agree_ext'` with the `PadOf` premise of the original statement, which it does not use
(InstrF3 delta G1 drops it). -/
theorem alloca_agree_ext (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hw : m.Wf) (hprov : ProvBound μ s)
    (_hpad : μ.PadOf gs) (dt : dtyp) (t : Ty) (hty : TyRel dt t) (hvoid : t ≠ .void)
    (hss : StoreSizeAgree dt t)
    (n : N) (align : Option N) (al c : Nat) (hfr : m.frames ≠ [])
    (hmax : n.toNat * t.allocSize < Mem.maxAlloc)
    (hoom : (Mem.alloca m (n.toNat * t.allocSize) al false c).map Prod.fst ≠ .error .oom) :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemRel μ' s' m' ∧ ProvBound μ' s' ∧
        ValRel μ'.ι ptrT v (.ptr (.val q)) ∧
        ∃ aid addr, μ.ι.blockOf aid = none ∧ μ' = μ.extend aid q.blk addr (n.toNat * t.storeSize) ∧
          v = .DVALUE_Base (.DVALUE_Pointer (addr, some [aid])))
      (runMemE (handle_memoryM (Alloca dt n align)) s)
      (Mem.alloca m (n.toNat * t.allocSize) al false c) :=
  alloca_agree_ext' μ s m hmem hw hprov dt t hty hvoid hss n align al c hfr hmax hoom

open AllocaAux in
/-- **`alloca`** (`alloca_agree_ext` without the shape of `μ'`). -/
theorem alloca_agree (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hw : m.Wf) (hprov : ProvBound μ s)
    (hpad : μ.PadOf gs) (dt : dtyp) (t : Ty) (hty : TyRel dt t) (hvoid : t ≠ .void)
    (hss : StoreSizeAgree dt t)
    (n : N) (align : Option N) (al c : Nat) (hfr : m.frames ≠ [])
    (hmax : n.toNat * t.allocSize < Mem.maxAlloc)
    (hoom : (Mem.alloca m (n.toNat * t.allocSize) al false c).map Prod.fst ≠ .error .oom) :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemRel μ' s' m' ∧ ProvBound μ' s' ∧
        ValRel μ'.ι ptrT v (.ptr (.val q)))
      (runMemE (handle_memoryM (Alloca dt n align)) s)
      (Mem.alloca m (n.toNat * t.allocSize) al false c) := by
  have h := alloca_agree_ext μ gs s m hmem hw hprov hpad dt t hty hvoid hss n align al c hfr hmax hoom
  generalize runMemE (handle_memoryM (Alloca dt n align)) s = r at h ⊢
  generalize Mem.alloca m (n.toNat * t.allocSize) al false c = x at h ⊢
  cases h with
  | ub s why => exact .ub s why
  | oom s => exact .oom s
  | val a b h =>
    obtain ⟨μ', h1, h2, h3, h4, -⟩ := h
    exact .val a b ⟨μ', h1, h2, h3, h4⟩


/-! ## `getelementptr` -/

section Gep

open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_indexable gep_struct_field)
open Vellvm.Syntax.LLVMAst (gep_no_flags mk_gep_flags)

/-- An index: Vellvm's integer against LLVM2Lean's of the same width, by the integer bridge;
poison against poison. -/
inductive GepIdxRel : dvalue → ((w : Nat) × PVal w) → Prop where
  | int (sz : positive) (i : Vellvm.Numeric.Integers.bit_int sz) :
      GepIdxRel (.DVALUE_Base (.DVALUE_I sz i)) ⟨sz.toNat, .val (Equiv.Bridge.Int.toBV sz i)⟩
  | poison (sz : positive) : GepIdxRel (.DVALUE_Base .DVALUE_Poison) ⟨sz.toNat, .poison⟩

/-- Vellvm's and LLVM2Lean's sizes of `dt` and `t := toTy? dt` agree at every node, and so do
the field offsets of every struct (D-0006): the layout `gep` walks is the same. -/
def nodeOk (dt : dtyp) : Bool :=
  match toTy? dt with
  | some t =>
      (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt).toNat == t.allocSize &&
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat == t.storeSize
  | none => false

/-- The field offsets of a struct agree. -/
def fieldsOk (p : Bool) (dts : List dtyp) : Bool :=
  match toTyList? dts with
  | some ts => (List.range dts.length).all fun n =>
      match gep_struct_field p dts n with
      | some (off, _) => (Ty.fieldOffsets p ts)[n]? == some off.toNat
      | none => false
  | none => false

mutual
/-- The layout check of `LayoutAgree`, structural on the type. -/
def layoutOk? : dtyp → Bool
  | .DTYPE_Base b => nodeOk (.DTYPE_Base b)
  | .DTYPE_Struct p dts => nodeOk (.DTYPE_Struct p dts) && fieldsOk p dts && layoutOkList? dts
  | .DTYPE_Array v n e =>
      nodeOk (.DTYPE_Array v n e) && gep_indexable (.DTYPE_Array v n e) && layoutOk? e
/-- `layoutOk?` on every field. -/
def layoutOkList? : List dtyp → Bool
  | [] => true
  | d :: ds => layoutOk? d && layoutOkList? ds
end

/-- **The two layouts of `dt` and `t` agree** (sizes and struct field offsets, at every node), and
every vector node is byte-addressable (`gep_indexable`): Vellvm's `gep` into a vector of, say,
`i1` is UB, LLVM2Lean's steps by the store size; LLVM's verifier rejects such a `getelementptr`,
so this is a scope hypothesis. -/
def LayoutAgree (dt : dtyp) (t : Ty) : Prop := toTy? dt = some t ∧ layoutOk? dt = true

/-- `layoutOk?` checks `nodeOk` at the root. -/
theorem layoutOk?_nodeOk {dt : dtyp} (h : layoutOk? dt = true) : nodeOk dt = true := by
  cases dt with
  | DTYPE_Base b => simpa [layoutOk?] using h
  | DTYPE_Struct p dts => simp only [layoutOk?, Bool.and_eq_true] at h; exact h.1.1
  | DTYPE_Array v n e => simp only [layoutOk?, Bool.and_eq_true] at h; exact h.1.1

/-- **`StoreSizeAgree` follows from `LayoutAgree`**: the store sizes
agree at the root. This discharges `alloca_agree`'s `hss` at every type in `LayoutAgree`. -/
theorem LayoutAgree.storeSize {dt : dtyp} {t : Ty} (h : LayoutAgree dt t) : StoreSizeAgree dt t := by
  have hn := layoutOk?_nodeOk h.2
  unfold nodeOk at hn
  rw [h.1] at hn
  simp only [Bool.and_eq_true, beq_iff_eq] at hn
  exact hn.2

/-- **A path of indices after the first through `dt` that both sides walk** (`gep_steps_h`,
`gepWalk`): an integer index into an array or a byte-addressable vector, an `i32` index naming a
field of a struct, or a poison index where Vellvm would step (it stops there, as LLVM2Lean). -/
inductive GepPathOk : dtyp → List dvalue → Prop where
  | nil (dt : dtyp) : GepPathOk dt []
  | poison (dt : dtyp) (vs : List dvalue) : gep_indexable dt = true →
      ((∃ vec n e, dt = .DTYPE_Array vec n e) ∨ (∃ p dts, dt = .DTYPE_Struct p dts)) →
      GepPathOk dt (.DVALUE_Base .DVALUE_Poison :: vs)
  | arr (vec : Bool) (n : N) (e : dtyp) (sz : positive) (i : Vellvm.Numeric.Integers.bit_int sz)
      (vs : List dvalue) : gep_indexable (.DTYPE_Array vec n e) = true → GepPathOk e vs →
      GepPathOk (.DTYPE_Array vec n e) (.DVALUE_Base (.DVALUE_I sz i) :: vs)
  | struct (p : Bool) (dts : List dtyp) (i : Vellvm.Numeric.Integers.bit_int 32) (e : dtyp)
      (vs : List dvalue) : dts[Z.to_nat (Vellvm.Numeric.Integers.unsigned 32 i)]? = some e →
      Z.to_nat (Vellvm.Numeric.Integers.unsigned 32 i) < 2 ^ 31 → GepPathOk e vs →
      GepPathOk (.DTYPE_Struct p dts) (.DVALUE_Base (.DVALUE_I 32 i) :: vs)

/-- **A `getelementptr` both sides compute**: a first index, an integer or poison, then a path. -/
def GepOk (dt : dtyp) (vs : List dvalue) : Prop :=
  ∃ v vs', vs = v :: vs' ∧
    ((∃ sz i, v = .DVALUE_Base (.DVALUE_I sz i)) ∨ v = .DVALUE_Base .DVALUE_Poison) ∧
    GepPathOk dt vs'

/-! ### Proof of the flagless `getelementptr` (both sides walked step by step) -/

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)

/-- `gepWalk` as an `Except`. -/
def walkE : Ty → List Int → Except Outcome (List Int)
  | _, [] => pure []
  | .arr _ e, i :: is => do return (i * e.allocSize) :: (← walkE e is)
  | .vec _ e, i :: is => do return (i * e.storeSize) :: (← walkE e is)
  | .struct p fs, i :: is =>
    match fs[i.toNat]?, (Ty.fieldOffsets p fs)[i.toNat]? with
    | some e, some o =>
      if 0 ≤ i then do return (o : Int) :: (← walkE e is)
      else .error (.illFormed "gep: negative structure field index")
    | _, _ => .error (.illFormed "gep: structure field index out of range")
  | _, _ :: _ => .error (.illFormed "gep: indexing into a non-aggregate type")

variable {H : Type} [LLVM2Lean.IR.LHeap H] [LLVM2Lean.IR.Who]

theorem gepWalk_eq (t : Ty) (is : List Int) :
    (LLVM2Lean.IR.gepWalk t is : MG H (List Int)) = LLVM2Lean.IR.liftExcept (walkE t is) := by
  induction is generalizing t with
  | nil => cases t <;> rfl
  | cons i is ih =>
    cases t with
    | arr n e => simp only [LLVM2Lean.IR.gepWalk, walkE, ih]; cases walkE e is <;> rfl
    | vec n e => simp only [LLVM2Lean.IR.gepWalk, walkE, ih]; cases walkE e is <;> rfl
    | struct p fs =>
      simp only [LLVM2Lean.IR.gepWalk, walkE]
      rcases h1 : fs[i.toNat]? with _ | e <;> rcases h2 : (Ty.fieldOffsets p fs)[i.toNat]? with _ | o
      · rfl
      · rfl
      · rfl
      · simp only
        by_cases hi : 0 ≤ i
        · simp only [hi, if_true, ih]; cases walkE e is <;> rfl
        · simp only [hi, if_false]; rfl
    | _ => rfl

end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
variable {H : Type} [LLVM2Lean.IR.LHeap H] [LLVM2Lean.IR.Who]

def termsE (t : Ty) : List Int → Except Outcome (List Int)
  | [] => pure []
  | i :: is => do return (i * t.allocSize) :: (← walkE t is)

theorem gepTerms_eq (t : Ty) (is : List Int) :
    (LLVM2Lean.IR.gepTerms t is : MG H (List Int)) = LLVM2Lean.IR.liftExcept (termsE t is) := by
  cases is with
  | nil => rfl
  | cons i is => simp only [LLVM2Lean.IR.gepTerms, termsE, gepWalk_eq]; cases walkE t is <;> rfl

/-- The pointer moved by `total` bytes, without flags. -/
def shiftP (base : PPtr) (total : Int) : PPtr :=
  match base with
  | .poison => .poison
  | .noprov a r sole st => .noprov (BitVec.ofInt 64 (a.toNat + total)) r sole st
  | .val p => .val { p with off := BitVec.ofInt 64 ((p.off.toNat : Int) + total) }

def idxBits (idxs : List ((w : Nat) × PVal w)) : Option (List (Int × Bool × Bool)) :=
  idxs.mapM (fun x => match x.snd with | .val b => some (LLVM2Lean.IR.idx64 b) | .poison => none)

theorem gep_noflags (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w)) (o : FVM.Orc) (st : StG H) :
    runMG o (LLVM2Lean.IR.gep {} t base idxs) st =
      match idxBits idxs with
      | none => .ok .poison
      | some bits => do
        let ts ← termsE t (bits.map (·.1))
        let _ ← termsE t ((bits.map (·.1)).map (· % 2 ^ 64))
        return shiftP base (ts.foldl (· + ·) 0) := by
  unfold LLVM2Lean.IR.gep
  simp only [gepTerms_eq]
  split
  next bits h =>
    have e : idxBits idxs = some bits := by
      rw [← h]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    rw [e]
    simp only [Bool.or_false, Bool.false_and, Bool.false_or, Bool.not_false, Bool.and_false,
      Bool.false_eq_true, ite_false, Bool.true_or, Bool.and_self, Bool.not_true]
    generalize termsE t (bits.map (·.1)) = r1
    generalize termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = r2
    rcases r1 with e | ts
    · rfl
    rcases r2 with e | us
    · rfl
    cases base <;> rfl
  next h =>
    have e : idxBits idxs = none := by
      cases hh : idxBits idxs with
      | none => rfl
      | some b =>
        exact (h b (by rw [← hh]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl)).elim
    rw [e]; rfl
end

section
open Vellvm.Semantics.Operations.Gep (gep_index gep_index_bits trunc_to_index)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.DynamicValues (dvalue)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem gep_index_bits_eq : (gep_index_bits : Z) = 64 := by decide +kernel

theorem bmod_eq (k : Int) : ((k + 2^63) % 2^64 - 2^63 : Int) = k.bmod (2^64) := by
  rw [Int.bmod_def]
  split <;> omega

theorem gep_index_int (sz : positive) (i : Vellvm.Numeric.Integers.bit_int sz) :
    ∃ k, gep_index (dvalue.DVALUE_Base (.DVALUE_I sz i)) = some k ∧
      k.toInt = (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).1 := by
  refine ⟨_, rfl, ?_⟩
  simp only [LLVM2Lean.IR.idx64, gep_index_bits_eq]
  have hs := Equiv.Bridge.Int.signed_toInt sz i
  have hv : Vellvm.Semantics.VellvmIntegers.signed i = Vellvm.Numeric.Integers.signed sz i := rfl
  have hz : (Zpos sz).toInt = sz.toNat := rfl
  rw [hv]
  split
  · rename_i h
    rw [Z.leb_iff_toInt] at h
    rw [hs, BitVec.toInt_signExtend_of_le]
    rw [hz] at h; have : Z.toInt 64 = 64 := rfl; omega
  · rename_i h
    rw [Z.leb_iff_toInt] at h
    rw [BitVec.toInt_signExtend]
    have : Z.toInt 64 = 64 := rfl
    rw [hz] at h
    rw [Nat.min_eq_left (by omega), ← hs, ← bmod_eq]
    unfold trunc_to_index
    simp only [gep_index_bits_eq]
    have hm : ∀ a b : Z, a % b = Z.modulo a b := fun _ _ => rfl
    have hp : (Z.pow 2 (64 - 1)).toInt = (2 ^ 63 : Int) := by decide +kernel
    have h2 : Z.toInt 2 = 2 := rfl
    rw [hm, Z.toInt_sub', Equiv.Bridge.Num.Z_modulo_toInt, Z.toInt_add', Z.toInt_mul', hp, h2,
      Int.fmod_eq_emod_of_nonneg _ (by decide)]
    rfl

open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_indexable gep_struct_field)
open Vellvm.Semantics.EOU (EOU EOUP)

theorem eoup_map {A B : Type} (f : A → B) (r : EOUP A) :
    (f <$> r : EOUP B) = (match r with
      | .raise_ret none => .raise_ret none
      | .raise_ret (some a) => .raise_ret (some (f a))
      | .raise_error s => .raise_error s
      | .raise_ub s => .raise_ub s
      | .raise_oom s => .raise_oom s : EOU (Option B)) := by
  rcases r with s | s | s | _ | a <;> rfl


open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Operations.Gep (gep_index sequential_stride)

theorem steps_h_nil (dt : dtyp) : gep_steps_h dt [] = .raise_ret (some []) := by
  unfold gep_steps_h; rfl

theorem steps_h_unidx (dt : dtyp) (v vs) (h : gep_indexable dt = false) :
    ∃ s, gep_steps_h dt (v :: vs) = .raise_ub s := by
  unfold gep_steps_h; simp only [h]; exact ⟨_, rfl⟩

theorem steps_h_poison (dt : dtyp) (vs) (h : gep_indexable dt = true) :
    gep_steps_h dt (.DVALUE_Base .DVALUE_Poison :: vs) = .raise_ret none := by
  unfold gep_steps_h; simp only [h]; rfl

theorem steps_h_arr (vec n e) (sz : positive) (i : Vellvm.Numeric.Integers.bit_int sz) (vs)
    (h : gep_indexable (.DTYPE_Array vec n e) = true) (k : Z)
    (hk : gep_index (.DVALUE_Base (.DVALUE_I sz i)) = some k) :
    gep_steps_h (.DTYPE_Array vec n e) (.DVALUE_Base (.DVALUE_I sz i) :: vs) =
      List.cons (k, Z.of_N (sequential_stride vec e)) <$> gep_steps_h e vs := by
  conv => lhs; unfold gep_steps_h
  simp only [h, Bool.not_true, Bool.false_eq_true, if_neg not_false, ite_false, ↓reduceIte]
  revert i
  rcases sz with s|s|_
  all_goals intro i hk
  all_goals split
  all_goals first
    | (rename_i heq; cases heq; done)
    | (rename_i heq; cases heq; exact congrArg (fun k => List.cons (k, _) <$> gep_steps_h e vs) (Option.some.inj hk))

theorem steps_h_struct32 (p ts) (i : Vellvm.Numeric.Integers.bit_int 32) (vs) (off : N) (t' : dtyp)
    (hf : gep_struct_field p ts (Z.to_nat (Vellvm.Numeric.Integers.unsigned 32 i)) = some (off, t')) :
    gep_steps_h (.DTYPE_Struct p ts) (.DVALUE_Base (.DVALUE_I 32 i) :: vs) =
      List.cons (Z.of_N off, 1) <$> gep_steps_h t' vs := by
  conv => lhs; unfold gep_steps_h
  have : gep_indexable (.DTYPE_Struct p ts) = true := rfl
  simp only [this]
  show (match gep_struct_field p ts (Z.to_nat (Vellvm.Semantics.VellvmIntegers.unsigned i)) with
      | some (offset, t') => _ | none => _) = _
  rw [show Vellvm.Semantics.VellvmIntegers.unsigned i = Vellvm.Numeric.Integers.unsigned 32 i from rfl, hf]

theorem steps_h_struct_ne (p ts) (sz : positive) (i : Vellvm.Numeric.Integers.bit_int sz) (vs)
    (h : sz ≠ 32) : ∃ s, gep_steps_h (.DTYPE_Struct p ts) (.DVALUE_Base (.DVALUE_I sz i) :: vs) = .raise_error s := by
  unfold gep_steps_h
  revert i h
  rcases sz with s|s|_ <;> try (intro i h; exact ⟨_, rfl⟩)
  all_goals rcases s with s|s|_ <;> try (intro i h; exact ⟨_, rfl⟩)
  all_goals rcases s with s|s|_ <;> try (intro i h; exact ⟨_, rfl⟩)
  all_goals rcases s with s|s|_ <;> try (intro i h; exact ⟨_, rfl⟩)
  all_goals rcases s with s|s|_ <;> try (intro i h; exact ⟨_, rfl⟩)
  all_goals rcases s with s|s|_ <;> try (intro i h; exact ⟨_, rfl⟩)
  all_goals intro i h; exact absurd rfl h

end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge

theorem layoutOk_node (dt : dtyp) (h : layoutOk? dt = true) : nodeOk dt = true := by
  cases dt with
  | DTYPE_Base b => simpa only [layoutOk?] using h
  | DTYPE_Struct p dts => simp only [layoutOk?, Bool.and_eq_true] at h; exact h.1.1
  | DTYPE_Array v n e => simp only [layoutOk?, Bool.and_eq_true] at h; exact h.1.1

theorem toTyList_get : ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts →
    ∀ (n : Nat) e, dts[n]? = some e → ∃ e', ts[n]? = some e' ∧ toTy? e = some e'
  | [], _, _, n, e, he => by simp at he
  | d :: ds, ts, h, n, e, he => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, ts', hts, rfl⟩ := h
    cases n with
    | zero => simp at he; subst he; exact ⟨t, rfl, ht⟩
    | succ n => simpa using toTyList_get ds ts' hts n e (by simpa using he)

theorem layoutOkList_get : ∀ (dts : List dtyp), layoutOkList? dts = true →
    ∀ (n : Nat) e, dts[n]? = some e → layoutOk? e = true
  | [], _, n, e, he => by simp at he
  | d :: ds, h, n, e, he => by
    simp only [layoutOkList?, Bool.and_eq_true] at h
    cases n with
    | zero => simp at he; subst he; exact h.1
    | succ n => exact layoutOkList_get ds h.2 n e (by simpa using he)

def vsum (steps : List (Z × Z)) : Int := (steps.map fun s => s.1.toInt * s.2.toInt).sum

theorem gep_offset_foldl (steps : List (Z × Z)) (z : Z) :
    (List.foldl (fun off (s : Z × Z) => off + s.1 * s.2) z steps).toInt = z.toInt + vsum steps := by
  induction steps generalizing z with
  | nil => simp [vsum]
  | cons s ss ih => rw [List.foldl_cons, ih]; simp [vsum]; omega

theorem gep_offset_toInt (steps : List (Z × Z)) :
    (Vellvm.Semantics.Operations.Gep.gep_offset steps).toInt = vsum steps := by
  have := gep_offset_foldl steps 0
  simpa [Vellvm.Semantics.Operations.Gep.gep_offset] using this

theorem foldl_add_sum (ts : List Int) (z : Int) : ts.foldl (· + ·) z = z + ts.sum := by
  induction ts generalizing z with
  | nil => simp
  | cons t ts ih => rw [List.foldl_cons, ih]; simp; omega

end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_indexable gep_struct_field gep_index sequential_stride)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge

theorem idxBits_val {w : Nat} (b : BitVec w) (is : List ((w : Nat) × PVal w)) :
    idxBits (⟨w, .val b⟩ :: is) = (idxBits is).map (LLVM2Lean.IR.idx64 b :: ·) := by
  unfold idxBits; simp only [List.mapM_cons]
  generalize (List.mapM (m := Option) _ is : Option (List (Int × Bool × Bool))) = r; cases r <;> rfl

theorem idxBits_poison (w : Nat) (is : List ((w : Nat) × PVal w)) :
    idxBits (⟨w, .poison⟩ :: is) = none := by
  unfold idxBits; simp only [List.mapM_cons]; rfl

theorem stride_eq (vec : Bool) (e : dtyp) (te : Ty) (hte : toTy? e = some te)
    (hn : nodeOk e = true) :
    (Z.of_N (sequential_stride vec e)).toInt =
      (if vec then te.storeSize else te.allocSize : Nat) := by
  unfold nodeOk at hn; rw [hte] at hn
  simp only [Bool.and_eq_true, beq_iff_eq] at hn
  rw [Z.toInt_of_N]
  cases vec
  · simp only [sequential_stride, Bool.false_eq_true, ite_false]; exact_mod_cast hn.1
  · simp only [sequential_stride, ite_true]; exact_mod_cast hn.2

end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_indexable gep_struct_field gep_index sequential_stride)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge

theorem walkE_nil (t : Ty) : walkE t [] = .ok [] := by cases t <;> rfl

theorem gep_struct_field_some (p : Bool) (dts : List dtyp) (n : Nat) (e : dtyp)
    (h : dts[n]? = some e) : ∃ off, gep_struct_field p dts n = some (off, e) := by
  unfold gep_struct_field; rw [h]; exact ⟨_, rfl⟩

theorem fieldsOk_get (p : Bool) (dts : List dtyp) (ts : List Ty) (hts : toTyList? dts = some ts)
    (hf : fieldsOk p dts = true) (n : Nat) (off : N) (e : dtyp)
    (h : gep_struct_field p dts n = some (off, e)) (hn : n < dts.length) :
    (Ty.fieldOffsets p ts)[n]? = some off.toNat := by
  unfold fieldsOk at hf; rw [hts] at hf
  have := List.all_eq_true.mp hf n (List.mem_range.mpr hn)
  rw [h] at this; simpa using this

theorem walk_agree : ∀ (dt : dtyp) (vs : List dvalue), GepPathOk dt vs →
    ∀ (t : Ty) (is : List ((w : Nat) × PVal w)) (bits : List (Int × Bool × Bool)),
    toTy? dt = some t → layoutOk? dt = true → LLVM2Lean.IR.ListRel GepIdxRel vs is →
    idxBits is = some bits →
    ∃ steps ts, gep_steps_h dt vs = .raise_ret (some steps) ∧
      walkE t (bits.map (·.1)) = .ok ts ∧ ts.sum = vsum steps := by
  intro dt vs hp
  induction hp with
  | nil dt =>
    intro t is bits _ _ hr hb
    cases hr; simp [idxBits] at hb; subst hb
    exact ⟨[], [], steps_h_nil dt, walkE_nil t, by simp [vsum]⟩
  | poison dt vs _ _ =>
    intro t is bits _ _ hr hb
    cases hr with
    | cons hx _ => cases hx; rw [idxBits_poison] at hb; cases hb
  | arr vec n e sz i vs hix _ ih =>
    intro t is bits ht hl hr hb
    cases hr with
    | cons hx hrs =>
    cases hx
    rename_i rest
    rw [idxBits_val] at hb
    rcases hbr : idxBits rest with _ | bits' <;> rw [hbr] at hb <;> cases hb
    have hl' := hl
    simp only [layoutOk?, Bool.and_eq_true] at hl'
    obtain ⟨⟨hnode, _⟩, hle⟩ := hl'
    have hne : nodeOk e = true := layoutOk_node e hle
    obtain ⟨te, hte, hteq⟩ : ∃ te, toTy? e = some te ∧
        t = (if vec then Ty.vec n.toNat te else Ty.arr n.toNat te) := by
      cases vec <;> simp only [toTy?, Option.map_eq_some_iff] at ht <;> obtain ⟨te, h1, h2⟩ := ht <;>
        exact ⟨te, h1, by simp [h2]⟩
    obtain ⟨steps', ts', h1, h2, h3⟩ := ih te rest bits' hte hle hrs hbr
    obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
    refine ⟨_, ((LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).1 * (if vec then te.storeSize else te.allocSize : Nat)) :: ts', by rw [steps_h_arr vec n e sz i vs hix k hk, h1]; rfl, ?_, ?_⟩
    · subst hteq; cases vec <;> simp [walkE, h2] <;> rfl
    · have hs := stride_eq vec e te hte hne
      simp only [List.sum_cons, vsum, List.map_cons] at h3 ⊢
      rw [h3, hs, hkv]
  | struct p dts i e vs hdt hlt _ ih =>
    intro t is bits ht hl hr hb
    cases hr with
    | cons hx hrs =>
    cases hx
    rename_i rest
    rw [idxBits_val] at hb
    rcases hbr : idxBits rest with _ | bits' <;> rw [hbr] at hb <;> cases hb
    simp only [layoutOk?, Bool.and_eq_true] at hl
    obtain ⟨⟨_, hfo⟩, hll⟩ := hl
    simp only [toTy?, Option.map_eq_some_iff] at ht
    obtain ⟨ts, hts, rfl⟩ := ht
    have hle := layoutOkList_get dts hll _ e hdt
    obtain ⟨te, hte1, hte⟩ := toTyList_get dts ts hts _ e hdt
    obtain ⟨steps', ts', h1, h2, h3⟩ := ih te rest bits' hte hle hrs hbr
    obtain ⟨off, hoff⟩ := gep_struct_field_some p dts _ e hdt
    have hlen : Z.to_nat (Vellvm.Numeric.Integers.unsigned 32 i) < dts.length :=
      (List.getElem?_eq_some_iff.mp hdt).1
    have hfo' := fieldsOk_get p dts ts hts hfo _ off e hoff hlen
    -- the index as LLVM2Lean reads it
    have hu := Equiv.Bridge.Int.unsigned_toInt 32 i
    rw [Equiv.Bridge.Num.Z_to_nat_toNat, hu] at hlt hdt hoff hfo' hte1
    simp only [Int.toNat_natCast] at hlt hfo' hte1
    have hval : (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV 32 i)).1 =
        ((Equiv.Bridge.Int.toBV 32 i).toNat : Int) := by
      simp only [LLVM2Lean.IR.idx64]
      rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_of_msb]
      rw [BitVec.msb_eq_decide]; simp; omega
    refine ⟨_, ((off.toNat : Nat) : Int) :: ts', by rw [steps_h_struct32 p dts i vs off e (by rw [Equiv.Bridge.Num.Z_to_nat_toNat, hu]; simpa using hoff), h1]; rfl, ?_, ?_⟩
    · simp only [List.map_cons, walkE, hval, Int.toNat_natCast, hte1, hfo', h2]
      simp
      rfl
    · simp only [List.sum_cons, vsum, List.map_cons] at h3 ⊢
      rw [h3, Z.toInt_of_N]; simp

end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_indexable gep_struct_field gep_index sequential_stride)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge

theorem steps_h_base_int (b) (sz : positive) (i : Vellvm.Numeric.Integers.bit_int sz) (vs) :
    ∃ s, gep_steps_h (.DTYPE_Base b) (.DVALUE_Base (.DVALUE_I sz i) :: vs) = .raise_error s := by
  unfold gep_steps_h
  revert i
  rcases sz with s|s|_ <;> try (intro i; exact ⟨_, rfl⟩)
  all_goals rcases s with s|s|_ <;> try (intro i; exact ⟨_, rfl⟩)
  all_goals rcases s with s|s|_ <;> try (intro i; exact ⟨_, rfl⟩)
  all_goals rcases s with s|s|_ <;> try (intro i; exact ⟨_, rfl⟩)
  all_goals rcases s with s|s|_ <;> try (intro i; exact ⟨_, rfl⟩)
  all_goals rcases s with s|s|_ <;> try (intro i; exact ⟨_, rfl⟩)

theorem steps_h_struct_none (p ts) (i : Vellvm.Numeric.Integers.bit_int 32) (vs)
    (hf : gep_struct_field p ts (Z.to_nat (Vellvm.Numeric.Integers.unsigned 32 i)) = none) :
    ∃ s, gep_steps_h (.DTYPE_Struct p ts) (.DVALUE_Base (.DVALUE_I 32 i) :: vs) = .raise_error s := by
  unfold gep_steps_h
  have : gep_indexable (.DTYPE_Struct p ts) = true := rfl
  simp only [this, Bool.not_true, Bool.false_eq_true, ite_false, ↓reduceIte]
  split
  · rename_i heq; cases heq
  · rename_i heq _; cases heq
  · rename_i heq1 heq2; cases heq2; cases heq1
    split
    · rename_i heq; exact absurd (hf.symm.trans heq) (by simp)
    · exact ⟨_, rfl⟩
  · rename_i _ h; exact absurd rfl (h i)
  · rename_i h; exact absurd rfl (h i p ts rfl)

theorem steps_int (dt : dtyp) (sz : positive) (i : Vellvm.Numeric.Integers.bit_int sz) (vs) (k : Z)
    (hk : gep_index (.DVALUE_Base (.DVALUE_I sz i)) = some k) :
    gep_steps dt (.DVALUE_Base (.DVALUE_I sz i) :: vs) =
      List.cons (k, Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)) <$> gep_steps_h dt vs := by
  unfold gep_steps; dsimp only; rw [hk]

theorem steps_poison (dt : dtyp) (vs) :
    gep_steps dt (.DVALUE_Base .DVALUE_Poison :: vs) = .raise_ret none := by
  unfold gep_steps; rfl

end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_indexable gep_struct_field gep_index sequential_stride)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge

theorem layoutOk_indexable (dt : dtyp) (h : layoutOk? dt = true) : gep_indexable dt = true := by
  cases dt with
  | DTYPE_Array v n e => simp only [layoutOk?, Bool.and_eq_true] at h; exact h.1.2
  | _ => rfl

theorem gep_struct_field_get (p : Bool) (dts : List dtyp) (n : Nat) (off : N) (e : dtyp)
    (h : gep_struct_field p dts n = some (off, e)) : dts[n]? = some e := by
  unfold gep_struct_field at h
  cases hn : dts[n]? with
  | none => rw [hn] at h; cases h
  | some e' => rw [hn] at h; simp at h; rw [h.2]

theorem walkE_err : ∀ (t : Ty) (l : List Int) (e : Outcome), walkE t l = .error e → Outcome.NoClaim e
  | _, [], e, h => by cases h
  | .arr _ te, i :: is, e, h => by
    simp only [walkE] at h
    cases hw : walkE te is with
    | error e' => rw [hw] at h; cases h; exact walkE_err te is _ hw
    | ok _ => rw [hw] at h; cases h
  | .vec _ te, i :: is, e, h => by
    simp only [walkE] at h
    cases hw : walkE te is with
    | error e' => rw [hw] at h; cases h; exact walkE_err te is _ hw
    | ok _ => rw [hw] at h; cases h
  | .struct p fs, i :: is, e, h => by
    simp only [walkE] at h
    split at h
    · rename_i te _ _ _
      split at h
      · cases hw : walkE te is with
        | error e' => rw [hw] at h; cases h; exact walkE_err te is _ hw
        | ok _ => rw [hw] at h; cases h
      · cases h; trivial
    · cases h; trivial
  | .int _, _ :: _, e, h | .ptr _, _ :: _, e, h | .void, _ :: _, e, h | .fp _, _ :: _, e, h
  | .byte _, _ :: _, e, h => by cases h; trivial

end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
theorem walkE_arr_ok (n : Nat) (te : Ty) (x : Int) (l : List Int) (ts : List Int)
    (h : walkE (.arr n te) (x :: l) = .ok ts) :
    ∃ ts', walkE te l = .ok ts' ∧ ts = (x * te.allocSize) :: ts' := by
  simp only [walkE] at h
  cases hw : walkE te l with
  | error e => rw [hw] at h; cases h
  | ok ts' => rw [hw] at h; cases h; exact ⟨ts', rfl, rfl⟩

theorem walkE_vec_ok (n : Nat) (te : Ty) (x : Int) (l : List Int) (ts : List Int)
    (h : walkE (.vec n te) (x :: l) = .ok ts) :
    ∃ ts', walkE te l = .ok ts' ∧ ts = (x * te.storeSize) :: ts' := by
  simp only [walkE] at h
  cases hw : walkE te l with
  | error e => rw [hw] at h; cases h
  | ok ts' => rw [hw] at h; cases h; exact ⟨ts', rfl, rfl⟩

theorem walkE_struct_ok (p : Bool) (fs : List Ty) (x : Int) (l : List Int) (ts : List Int)
    (h : walkE (.struct p fs) (x :: l) = .ok ts) :
    ∃ te o ts', 0 ≤ x ∧ fs[x.toNat]? = some te ∧ (Ty.fieldOffsets p fs)[x.toNat]? = some o ∧
      walkE te l = .ok ts' ∧ ts = (o : Int) :: ts' := by
  simp only [walkE] at h
  split at h
  · rename_i te o h1 h2
    split at h
    · cases hw : walkE te l with
      | error e => rw [hw] at h; cases h
      | ok ts' => rw [hw] at h; cases h; exact ⟨te, o, ts', by assumption, h1, h2, hw, rfl⟩
    · cases h
  · cases h

theorem walkE_mod : ∀ (t : Ty) (l : List Int) (ts : List Int),
    (∀ x ∈ l, -2^63 ≤ x ∧ x < 2^63) → walkE t l = .ok ts →
    ∃ us, walkE t (l.map (· % 2 ^ 64)) = .ok us
  | t, [], _, _, _ => ⟨[], by cases t <;> rfl⟩
  | .arr n te, x :: l, ts, hb, h => by
    obtain ⟨ts', h1, _⟩ := walkE_arr_ok n te x l ts h
    obtain ⟨us, hu⟩ := walkE_mod te l ts' (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h1
    exact ⟨_, by simp only [List.map_cons, walkE, hu]; rfl⟩
  | .vec n te, x :: l, ts, hb, h => by
    obtain ⟨ts', h1, _⟩ := walkE_vec_ok n te x l ts h
    obtain ⟨us, hu⟩ := walkE_mod te l ts' (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h1
    exact ⟨_, by simp only [List.map_cons, walkE, hu]; rfl⟩
  | .struct p fs, x :: l, ts, hb, h => by
    obtain ⟨te, o, ts', hx, h1, h2, h3, _⟩ := walkE_struct_ok p fs x l ts h
    obtain ⟨us, hu⟩ := walkE_mod te l ts' (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h3
    have hxb := hb x (List.mem_cons_self ..)
    have hm : x % 2 ^ 64 = x := Int.emod_eq_of_lt hx (by omega)
    exact ⟨_, by simp only [List.map_cons, hm, walkE, h1, h2, hx, ite_true, hu]; rfl⟩
  | .int _, _ :: _, _, _, h | .ptr _, _ :: _, _, _, h | .void, _ :: _, _, _, h
  | .fp _, _ :: _, _, _, h | .byte _, _ :: _, _, _, h => by cases h

theorem ofInt_toNat_add (y t : Int) :
    BitVec.ofInt 64 (((BitVec.ofInt 64 y).toNat : Int) + t) = BitVec.ofInt 64 (y + t) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have h : (((y % (2 ^ 64 : Nat)).toNat : Nat) : Int) = y % (2 ^ 64 : Nat) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  rw [h]
  congr 1
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
end

section
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h eval_gep handle_gep_ptr gep_offset)
open Vellvm.Syntax.LLVMAst (gep_no_flags)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge

theorem eval_gep_noflags (dt : dtyp) (a : VPtr) (vs : List dvalue) :
    eval_gep gep_no_flags dt (vptr a) vs =
      match gep_steps dt vs with
      | .raise_ret none => .raise_ret (.DVALUE_Base .DVALUE_Poison)
      | .raise_ret (some steps) => .raise_ret (vptr (a.1 + gep_offset steps, a.2))
      | .raise_error s => .raise_error s
      | .raise_ub s => .raise_ub s
      | .raise_oom s => .raise_oom s := by
  simp only [eval_gep, handle_gep_ptr]
  rcases gep_steps dt vs with s | s | s | _ | steps <;> rfl
end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_indexable gep_struct_field gep_index sequential_stride)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge

theorem walk_poison : ∀ (dt : dtyp) (vs : List dvalue), GepPathOk dt vs →
    ∀ (is : List ((w : Nat) × PVal w)),
    LLVM2Lean.IR.ListRel GepIdxRel vs is → idxBits is = none →
    gep_steps_h dt vs = .raise_ret none := by
  intro dt vs hp
  induction hp with
  | nil dt => intro is hr hb; cases hr; cases hb
  | poison dt vs hix _ => intro is _ _; exact steps_h_poison dt vs hix
  | arr vec n e sz i vs hix _ ih =>
    intro is hr hb
    cases hr with
    | cons hx hrs =>
    cases hx
    rename_i rest
    rw [idxBits_val] at hb
    rcases hbr : idxBits rest with _ | bits' <;> rw [hbr] at hb <;> cases hb
    obtain ⟨k, hk, _⟩ := gep_index_int sz i
    rw [steps_h_arr vec n e sz i vs hix k hk, ih rest hrs hbr]; rfl
  | struct p dts i e vs hdt _ _ ih =>
    intro is hr hb
    cases hr with
    | cons hx hrs =>
    cases hx
    rename_i rest
    rw [idxBits_val] at hb
    rcases hbr : idxBits rest with _ | bits' <;> rw [hbr] at hb <;> cases hb
    obtain ⟨off, hoff⟩ := gep_struct_field_some p dts _ e hdt
    rw [steps_h_struct32 p dts i vs off e hoff, ih rest hrs hbr]; rfl

theorem ptrRel_shift (ι : PtrMap) (a : VPtr) (p : PPtr) (hp : PtrRel ι a p) (off : Z) (total : Int)
    (h : off.toInt = total) : PtrRel ι (a.1 + off, a.2) (shiftP p total) := by
  cases hp with
  | alloc a aid b base hb =>
    simp only [shiftP, ofInt_toNat_add]
    have e : a.toInt - base.toInt + total = (a + off).toInt - base.toInt := by
      rw [Z.toInt_add', ← h]; omega
    rw [e]; exact PtrRel.alloc _ aid b base hb
  | nullBlock a =>
    simp only [shiftP, ofInt_toNat_add]
    have e : a.toInt + total = (a + off).toInt := by rw [Z.toInt_add', ← h]
    rw [e]; exact PtrRel.nullBlock _
  | nullBlockWild a =>
    simp only [shiftP, ofInt_toNat_add]
    have e : a.toInt + total = (a + off).toInt := by rw [Z.toInt_add', ← h]
    rw [e]; exact PtrRel.nullBlockWild _
  | noprovNil a r sole st =>
    simp only [shiftP, ofInt_toNat_add]
    have e : a.toInt + total = (a + off).toInt := by rw [Z.toInt_add', ← h]
    rw [e]; exact PtrRel.noprovNil _ _ _ _
  | noprovWild a r sole st =>
    simp only [shiftP, ofInt_toNat_add]
    have e : a.toInt + total = (a + off).toInt := by rw [Z.toInt_add', ← h]
    rw [e]; exact PtrRel.noprovWild _ _ _ _

theorem idx64_range {w : Nat} (b : BitVec w) :
    -2^63 ≤ (LLVM2Lean.IR.idx64 b).1 ∧ (LLVM2Lean.IR.idx64 b).1 < 2^63 := by
  simp only [LLVM2Lean.IR.idx64]
  have h1 := BitVec.le_toInt (b.signExtend 64)
  have h2 := BitVec.toInt_lt (x := b.signExtend 64)
  simp at h1 h2
  constructor <;> omega

theorem idxBits_range : ∀ (is : List ((w : Nat) × PVal w)) bits, idxBits is = some bits →
    ∀ x ∈ bits.map (·.1), -2^63 ≤ x ∧ x < 2^63
  | [], bits, h => by simp [idxBits] at h; subst h; simp
  | ⟨w, .poison⟩ :: is, bits, h => by rw [idxBits_poison] at h; cases h
  | ⟨w, .val b⟩ :: is, bits, h => by
    rw [idxBits_val] at h
    rcases hb : idxBits is with _ | bs <;> rw [hb] at h <;> cases h
    intro x hx
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact idx64_range b
    · exact idxBits_range is bs hb x hx

end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_indexable gep_struct_field gep_index sequential_stride gep_offset eval_gep)
open Vellvm.Syntax.LLVMAst (gep_no_flags)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge


end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_indexable gep_struct_field gep_index sequential_stride gep_offset eval_gep)
open Vellvm.Syntax.LLVMAst (gep_no_flags)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge

/-- What `gep_steps_h` and `gepWalk` do on any related path through a layout-agreeing type. -/
theorem walk_gen : ∀ (vs : List dvalue) (dt : dtyp) (t : Ty) (is : List ((w : Nat) × PVal w)),
    toTy? dt = some t → layoutOk? dt = true → LLVM2Lean.IR.ListRel GepIdxRel vs is →
    (∃ s, gep_steps_h dt vs = .raise_error s) ∨
    (gep_steps_h dt vs = .raise_ret none ∧ idxBits is = none) ∨
    (∃ steps bits, gep_steps_h dt vs = .raise_ret (some steps) ∧ idxBits is = some bits ∧
      ∀ ts, walkE t (bits.map (·.1)) = .ok ts → ts.sum = vsum steps)
  | [], dt, t, is, _, _, hr => by
    cases hr
    refine .inr (.inr ⟨[], [], steps_h_nil dt, rfl, ?_⟩)
    intro ts h; rw [List.map_nil, walkE_nil] at h; cases h; rfl
  | v :: vs', dt, t, is, ht, hl, hr => by
    cases hr with
    | cons hx hrs =>
    rename_i x is'
    have hix := layoutOk_indexable dt hl
    cases hx with
    | poison sz =>
      exact .inr (.inl ⟨steps_h_poison dt vs' hix, idxBits_poison _ _⟩)
    | int sz i =>
      rw [idxBits_val]
      cases dt with
      | DTYPE_Base b => exact .inl (steps_h_base_int b sz i vs')
      | DTYPE_Array vec n e =>
        have hl' := hl
        simp only [layoutOk?, Bool.and_eq_true] at hl'
        obtain ⟨⟨hnode, _⟩, hle⟩ := hl'
        have hne : nodeOk e = true := layoutOk_node e hle
        obtain ⟨te, hte, hteq⟩ : ∃ te, toTy? e = some te ∧
            t = (if vec then Ty.vec n.toNat te else Ty.arr n.toNat te) := by
          cases vec <;> simp only [toTy?, Option.map_eq_some_iff] at ht <;> obtain ⟨te, h1, h2⟩ := ht <;>
            exact ⟨te, h1, by simp [h2]⟩
        obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
        rw [steps_h_arr vec n e sz i vs' hix k hk]
        rcases walk_gen vs' e te is' hte hle hrs with ⟨s, hs⟩ | ⟨hs, hb⟩ | ⟨steps, bits, hs, hb, hw⟩
        · exact .inl ⟨s, by rw [hs]; rfl⟩
        · exact .inr (.inl ⟨by rw [hs]; rfl, by rw [hb]; rfl⟩)
        · refine .inr (.inr ⟨_, _, by rw [hs]; rfl, by rw [hb]; rfl, ?_⟩)
          intro ts h
          have hs' := stride_eq vec e te hte hne
          subst hteq
          cases vec
          · obtain ⟨ts', h1, rfl⟩ := walkE_arr_ok _ _ _ _ _ h
            simp only [Bool.false_eq_true, ite_false] at hs'
            simp only [List.sum_cons, vsum, List.map_cons, hw ts' h1]
            rw [hs', hkv]
          · obtain ⟨ts', h1, rfl⟩ := walkE_vec_ok _ _ _ _ _ h
            simp only [ite_true] at hs'
            simp only [List.sum_cons, vsum, List.map_cons, hw ts' h1]
            rw [hs', hkv]
      | DTYPE_Struct p dts =>
        by_cases h32 : sz = 32
        · subst h32
          rcases hf : gep_struct_field p dts (Z.to_nat (Vellvm.Numeric.Integers.unsigned 32 i)) with
            _ | ⟨off, e⟩
          · exact .inl (steps_h_struct_none p dts i vs' hf)
          rw [steps_h_struct32 p dts i vs' off e hf]
          have hdt := gep_struct_field_get p dts _ off e hf
          simp only [layoutOk?, Bool.and_eq_true] at hl
          obtain ⟨⟨_, hfo⟩, hll⟩ := hl
          simp only [toTy?, Option.map_eq_some_iff] at ht
          obtain ⟨ts, hts, rfl⟩ := ht
          have hle := layoutOkList_get dts hll _ e hdt
          obtain ⟨te, hte1, hte⟩ := toTyList_get dts ts hts _ e hdt
          have hlen : Z.to_nat (Vellvm.Numeric.Integers.unsigned 32 i) < dts.length :=
            (List.getElem?_eq_some_iff.mp hdt).1
          have hfo' := fieldsOk_get p dts ts hts hfo _ off e hf hlen
          rcases walk_gen vs' e te is' hte hle hrs with ⟨s, hs⟩ | ⟨hs, hb⟩ | ⟨steps, bits, hs, hb, hw⟩
          · exact .inl ⟨s, by rw [hs]; rfl⟩
          · exact .inr (.inl ⟨by rw [hs]; rfl, by rw [hb]; rfl⟩)
          · refine .inr (.inr ⟨_, _, by rw [hs]; rfl, by rw [hb]; rfl, ?_⟩)
            intro ws h
            obtain ⟨te', o, ws', hx0, h1, h2, h3, rfl⟩ := walkE_struct_ok _ _ _ _ _ h
            dsimp only at h1 h2 hx0
            have hu := Equiv.Bridge.Int.unsigned_toInt 32 i
            rw [Equiv.Bridge.Num.Z_to_nat_toNat, hu] at hte1 hfo'
            simp only [Int.toNat_natCast] at hte1 hfo'
            have hval : (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV 32 i)).1 =
                ((Equiv.Bridge.Int.toBV 32 i).toNat : Int) := by
              simp only [LLVM2Lean.IR.idx64] at hx0 ⊢
              rw [BitVec.toInt_signExtend_of_le (by decide)] at hx0 ⊢
              rw [BitVec.toInt_eq_toNat_cond] at hx0 ⊢
              have := (Equiv.Bridge.Int.toBV 32 i).isLt
              split <;> simp_all <;> omega
            rw [hval, Int.toNat_natCast] at h1 h2
            rw [hte1] at h1; cases h1
            rw [hfo'] at h2; cases h2
            simp only [List.sum_cons, vsum, List.map_cons, hw ws' h3]
            rw [Z.toInt_of_N]; simp
        · exact .inl (steps_h_struct_ne p dts sz i vs' h32)

theorem steps_nil (dt : dtyp) : ∃ s, gep_steps dt [] = .raise_error s := ⟨_, rfl⟩


end

/-! ### Proof of the flagged `getelementptr` poison cases -/

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_indexable gep_struct_field gep_index sequential_stride gep_offset eval_gep)
open Vellvm.Syntax.LLVMAst (gep_no_flags)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge

/-- LLVM2Lean's signed term of a Vellvm step. -/
def tterm (s : Z × Z) : Int := s.1.toInt * s.2.toInt
/-- LLVM2Lean's unsigned term of a Vellvm step (the index read modulo `2^64`). -/
def uterm (s : Z × Z) : Int := (if s.1.toInt < 0 then s.1.toInt % 2 ^ 64 else s.1.toInt) * s.2.toInt

open Vellvm.Semantics.Operations.Gep (gep_struct_field) in
theorem struct_field_zero (p : Bool) (dts : List dtyp) (off : N) (e : dtyp)
    (h : gep_struct_field p dts 0 = some (off, e)) : off = 0 := by
  unfold gep_struct_field at h
  split at h
  · cases h
  · cases h
    cases p
    · simp only [Vellvm.Semantics.Interfaces.Sizeof.pad_to_align, Vellvm.Semantics.Interfaces.Sizeof.pad_to,
        Vellvm.Semantics.Interfaces.Sizeof.pad_amount, List.take_zero, List.foldl_nil, ite_false, Bool.false_eq_true]
      apply Equiv.Bridge.Num.N_toNat_inj
      generalize (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment e).preferred_alignment = a
      show (N.add 0 (N.modulo (N.sub a (N.modulo 0 a)) a)).toNat = (0 : N).toNat
      simp only [Equiv.Bridge.Num.N_add_toNat, Equiv.Bridge.Num.N_modulo_toNat, Equiv.Bridge.Num.N_sub_toNat]
      have : (0 : N).toNat = 0 := rfl
      simp [this]
    · simp

theorem walk_terms : ∀ (dt : dtyp) (vs : List dvalue), GepPathOk dt vs →
    ∀ (t : Ty) (is : List ((w : Nat) × PVal w)) (bits : List (Int × Bool × Bool)),
    toTy? dt = some t → layoutOk? dt = true → LLVM2Lean.IR.ListRel GepIdxRel vs is →
    idxBits is = some bits →
    ∃ steps, gep_steps_h dt vs = .raise_ret (some steps) ∧
      walkE t (bits.map (·.1)) = .ok (steps.map tterm) ∧
      walkE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok (steps.map uterm) ∧
      (∀ s ∈ steps, -2^63 ≤ s.1.toInt) ∧
      ((∀ x ∈ bits.map (·.1), x = 0) → ∀ s ∈ steps, s.1.toInt * s.2.toInt = 0) ∧
      (∀ s ∈ steps, 0 ≤ s.2.toInt ∧ (s.1.toInt < 2^63 ∨ s.2.toInt = 1)) := by
  intro dt vs hp
  induction hp with
  | nil dt =>
    intro t is bits _ _ hr hb
    cases hr; simp [idxBits] at hb; subst hb
    exact ⟨[], steps_h_nil dt, walkE_nil t, walkE_nil t, by simp, by simp, by simp⟩
  | poison dt vs _ _ =>
    intro t is bits _ _ hr hb
    cases hr with
    | cons hx _ => cases hx; rw [idxBits_poison] at hb; cases hb
  | arr vec n e sz i vs hix _ ih =>
    intro t is bits ht hl hr hb
    cases hr with
    | cons hx hrs =>
    cases hx
    rename_i rest
    rw [idxBits_val] at hb
    rcases hbr : idxBits rest with _ | bits' <;> rw [hbr] at hb <;> cases hb
    have hl' := hl
    simp only [layoutOk?, Bool.and_eq_true] at hl'
    obtain ⟨⟨hnode, _⟩, hle⟩ := hl'
    have hne : nodeOk e = true := layoutOk_node e hle
    obtain ⟨te, hte, hteq⟩ : ∃ te, toTy? e = some te ∧
        t = (if vec then Ty.vec n.toNat te else Ty.arr n.toNat te) := by
      cases vec <;> simp only [toTy?, Option.map_eq_some_iff] at ht <;> obtain ⟨te, h1, h2⟩ := ht <;>
        exact ⟨te, h1, by simp [h2]⟩
    obtain ⟨steps', h1, h2, h3, h4, h5, h6⟩ := ih te rest bits' hte hle hrs hbr
    obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
    have hs := stride_eq vec e te hte hne
    have hkr := idx64_range (Equiv.Bridge.Int.toBV sz i)
    refine ⟨(k, Z.of_N (sequential_stride vec e)) :: steps',
      by rw [steps_h_arr vec n e sz i vs hix k hk, h1]; rfl, ?_, ?_, ?_, ?_, ?_⟩
    · subst hteq
      cases vec
      · simp only [Bool.false_eq_true, ite_false] at hs ⊢
        simp only [List.map_cons, walkE, h2, tterm, hs, hkv]; rfl
      · simp only [ite_true] at hs ⊢
        simp only [List.map_cons, walkE, h2, tterm, hs, hkv]; rfl
    · have hm : (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).1 % 2 ^ 64 =
          (if k.toInt < 0 then k.toInt % 2 ^ 64 else k.toInt) := by
        rw [← hkv]; split
        · rfl
        · exact Int.emod_eq_of_lt (by omega) (by omega)
      subst hteq
      cases vec
      · simp only [Bool.false_eq_true, ite_false] at hs ⊢
        simp only [List.map_cons, walkE, h3, uterm, hs, hm]; rfl
      · simp only [ite_true] at hs ⊢
        simp only [List.map_cons, walkE, h3, uterm, hs, hm]; rfl
    · intro s hs'
      simp only [List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · simp only [hkv]; exact hkr.1
      · exact h4 s hs'
    · intro hz s hs'
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hz hs'
      rcases hs' with rfl | hs'
      · simp only [hkv, hz.1, Int.zero_mul]
      · exact h5 hz.2 s hs'
    · intro s hs'
      simp only [List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · refine ⟨by rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega, .inl ?_⟩
        simp only [hkv]; exact hkr.2
      · exact h6 s hs'
  | struct p dts i e vs hdt hlt _ ih =>
    intro t is bits ht hl hr hb
    cases hr with
    | cons hx hrs =>
    cases hx
    rename_i rest
    rw [idxBits_val] at hb
    rcases hbr : idxBits rest with _ | bits' <;> rw [hbr] at hb <;> cases hb
    simp only [layoutOk?, Bool.and_eq_true] at hl
    obtain ⟨⟨_, hfo⟩, hll⟩ := hl
    simp only [toTy?, Option.map_eq_some_iff] at ht
    obtain ⟨ts, hts, rfl⟩ := ht
    have hle := layoutOkList_get dts hll _ e hdt
    obtain ⟨te, hte1, hte⟩ := toTyList_get dts ts hts _ e hdt
    obtain ⟨steps', h1, h2, h3, h4, h5, h6⟩ := ih te rest bits' hte hle hrs hbr
    obtain ⟨off, hoff⟩ := gep_struct_field_some p dts _ e hdt
    have hlen : Z.to_nat (Vellvm.Numeric.Integers.unsigned 32 i) < dts.length :=
      (List.getElem?_eq_some_iff.mp hdt).1
    have hfo' := fieldsOk_get p dts ts hts hfo _ off e hoff hlen
    have hu := Equiv.Bridge.Int.unsigned_toInt 32 i
    rw [Equiv.Bridge.Num.Z_to_nat_toNat, hu] at hlt hdt hoff hfo' hte1
    simp only [Int.toNat_natCast] at hlt hfo' hte1
    have hval : (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV 32 i)).1 =
        ((Equiv.Bridge.Int.toBV 32 i).toNat : Int) := by
      simp only [LLVM2Lean.IR.idx64]
      rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_of_msb]
      rw [BitVec.msb_eq_decide]; simp; omega
    have hmod : ((Equiv.Bridge.Int.toBV 32 i).toNat : Int) % 2 ^ 64 =
        ((Equiv.Bridge.Int.toBV 32 i).toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by have := (Equiv.Bridge.Int.toBV 32 i).isLt; omega)
    have hoffZ : (Z.of_N off).toInt = (off.toNat : Int) := Z.toInt_of_N off
    refine ⟨(Z.of_N off, 1) :: steps', by rw [steps_h_struct32 p dts i vs off e (by rw [Equiv.Bridge.Num.Z_to_nat_toNat, hu]; simpa using hoff), h1]; rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, walkE, hval, Int.toNat_natCast, hte1, hfo', h2]
      simp [tterm, hoffZ]; rfl
    · simp only [List.map_cons, walkE, hval, hmod, Int.toNat_natCast, hte1, hfo', h3]
      simp [uterm, hoffZ]; rfl
    · intro s hs'
      simp only [List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · simp only [hoffZ]; omega
      · exact h4 s hs'
    · intro hz s hs'
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hz hs'
      rcases hs' with rfl | hs'
      · have h0 : (Equiv.Bridge.Int.toBV 32 i).toNat = 0 := by rw [hval] at hz; omega
        rw [h0] at hoff
        have := struct_field_zero p dts off e hoff
        subst this; rfl
      · exact h5 hz.2 s hs'
    · intro s hs'
      simp only [List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · exact ⟨by show (0:Int) ≤ (1 : Z).toInt; decide, .inr rfl⟩
      · exact h6 s hs'


section
variable {H : Type} [LLVM2Lean.IR.LHeap H] [LLVM2Lean.IR.Who]
theorem gep_nuw_overflow (o : FVM.Orc) (st : StG H) (fl : GepFlags) (hnuw : fl.nuw = true)
    (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w)) bits ts us
    (hb : idxBits idxs = some bits) (hts : termsE t (bits.map (·.1)) = .ok ts)
    (hus : termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok us)
    (hu : us.all LLVM2Lean.IR.inU64 = false) :
    runMG o (LLVM2Lean.IR.gep fl t base idxs) st = .ok .poison := by
  unfold LLVM2Lean.IR.gep
  simp only [gepTerms_eq]
  split
  next bits' h =>
    have e' : idxBits idxs = some bits' := by
      rw [← h]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    obtain rfl : bits = bits' := Option.some.inj (hb.symm.trans e')
    have hng : LLVM2Lean.IR.gepNoOverflow fl ts us = false := by
      simp [LLVM2Lean.IR.gepNoOverflow, hnuw, hu]
    simp only [hts, hus, hnuw]
    split
    · rfl
    split
    · rfl
    simp [hng]
  next h =>
    exact (h bits (by rw [← hb]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl)).elim
end

open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h eval_gep handle_gep_ptr gep_offset gep_nuw_ok
  gep_flags_violated gep_index_bits)

theorem pow64_toInt : (Z.pow 2 gep_index_bits).toInt = 2 ^ 64 := by decide +kernel

theorem nuw_ok_false : ∀ (steps : List (Z × Z)) (addr off : Z),
    (∃ s ∈ steps, ¬ ((s.1.toInt % 2^64) * s.2.toInt < 2^64)) → gep_nuw_ok addr off steps = false
  | [], _, _, ⟨s, hs, _⟩ => by simp at hs
  | (k, sz) :: steps, addr, off, ⟨s, hs, hn⟩ => by
    simp only [List.mem_cons] at hs
    unfold gep_nuw_ok
    rcases hs with rfl | hs
    · simp only [Vellvm.Semantics.Operations.Gep.in_unsigned_index_range, Bool.and_eq_false_iff]
      left; left; left; right
      have hm : (k % Z.pow 2 gep_index_bits) = Z.modulo k (Z.pow 2 gep_index_bits) := rfl
      rw [Equiv.Bridge.Num.Z_ltb_toInt, Z.toInt_mul', hm, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [pow64_toInt]; omega), pow64_toInt]
      simpa using hn
    · simp only [Bool.and_eq_false_iff]; right
      exact nuw_ok_false steps _ _ ⟨s, hs, hn⟩

theorem eval_gep_steps (fl : Vellvm.Syntax.LLVMAst.gep_flags) (dt : dtyp) (a : VPtr) (vs : List dvalue)
    (steps : List (Z × Z)) (hsteps : gep_steps dt vs = .raise_ret (some steps)) :
    eval_gep fl dt (vptr a) vs =
      if gep_flags_violated fl a.1 steps || Vellvm.Semantics.Operations.Gep.gep_trunc_violated fl vs
      then .raise_ret (.DVALUE_Base .DVALUE_Poison)
      else .raise_ret (vptr (a.1 + gep_offset steps, a.2)) := by
  have h : eval_gep fl dt (vptr a) vs =
      match gep_steps dt vs with
      | .raise_ret (some steps) =>
        if gep_flags_violated fl a.1 steps || Vellvm.Semantics.Operations.Gep.gep_trunc_violated fl vs
        then .raise_ret (.DVALUE_Base .DVALUE_Poison)
        else .raise_ret (vptr (a.1 + gep_offset steps, a.2))
      | .raise_ret none => .raise_ret (.DVALUE_Base .DVALUE_Poison)
      | .raise_error s => .raise_error s
      | .raise_ub s => .raise_ub s
      | .raise_oom s => .raise_oom s := by
    simp only [eval_gep, handle_gep_ptr]
    rcases gep_steps dt vs with s | s | s | _ | steps
    · rfl
    · rfl
    · rfl
    · rfl
    · have hp : Vellvm.Semantics.Interfaces.Pointer.ptr_to_int a = a.1 := rfl
      simp only [hp]
      dsimp only [Bind.bind]
      cases hc : (gep_flags_violated fl a.1 steps || Vellvm.Semantics.Operations.Gep.gep_trunc_violated fl vs)
      · simp only [Bool.false_eq_true, ite_false]
        rfl
      · simp only [ite_true]; rfl
  rw [h, hsteps]

theorem eval_gep_viol (fl : Vellvm.Syntax.LLVMAst.gep_flags) (dt : dtyp) (a : VPtr) (vs : List dvalue)
    (steps : List (Z × Z)) (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hv : gep_flags_violated fl a.1 steps = true) :
    eval_gep fl dt (vptr a) vs = .raise_ret (.DVALUE_Base .DVALUE_Poison) := by
  rw [eval_gep_steps fl dt a vs steps hsteps, hv, Bool.true_or]; rfl

theorem nuw_big (k sz : Z) (hk : -2^63 ≤ k.toInt) (hneg : k.toInt < 0) (hsz : 2 ≤ sz.toInt) :
    ¬ ((k.toInt % 2^64) * sz.toInt < 2^64) := by
  have : k.toInt % 2^64 = k.toInt + 2^64 := by omega
  rw [this]
  intro h
  have h2 : (k.toInt + 2^64) * 2 ≤ (k.toInt + 2^64) * sz.toInt :=
    Int.mul_le_mul_of_nonneg_left hsz (by omega)
  omega

section
variable {H : Type} [LLVM2Lean.IR.LHeap H] [LLVM2Lean.IR.Who]
theorem gep_inbounds_nullL (o : FVM.Orc) (st : StG H) (fl : GepFlags) (hin : fl.inbounds = true)
    (t : Ty) (idxs : List ((w : Nat) × PVal w)) bits ts us
    (hb : idxBits idxs = some bits) (hts : termsE t (bits.map (·.1)) = .ok ts)
    (hus : termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok us)
    (hnz : (bits.map (·.1)).all (· == 0) = false) :
    runMG o (LLVM2Lean.IR.gep fl t (.val Ptr.null) idxs) st = .ok .poison := by
  unfold LLVM2Lean.IR.gep
  simp only [gepTerms_eq]
  split
  next bits' h =>
    have e' : idxBits idxs = some bits' := by
      rw [← h]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    obtain rfl : bits = bits' := Option.some.inj (hb.symm.trans e')
    simp only [hts, hus, hin, hnz]
    repeat' split
    all_goals first | rfl | simp_all [Ptr.null]
  next h =>
    exact (h bits (by rw [← hb]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl)).elim
end


open Vellvm.Semantics.Operations.Gep (gep_inbounds_null_ok) in
theorem null_ok_terms : ∀ (steps : List (Z × Z)) (off : Z), gep_inbounds_null_ok off steps = true →
    off.toInt = 0 → ∀ s ∈ steps, s.1.toInt * s.2.toInt = 0
  | [], _, _, _, s, hs => by simp at hs
  | (k, sz) :: steps, off, h, h0, s, hs => by
    unfold gep_inbounds_null_ok at h
    simp only [Bool.and_eq_true, Equiv.Bridge.Num.Z_eqb_toInt, beq_iff_eq] at h
    have h1 := h.1
    rw [Z.toInt_add', Z.toInt_mul'] at h1
    have hz : (0 : Z).toInt = 0 := rfl
    rw [hz] at h1
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only; omega
    · exact null_ok_terms steps _ h.2 (by rw [Z.toInt_add', Z.toInt_mul']; omega) s hs

end

variable [LLVM2Lean.IR.Who]

/-- **`getelementptr` without flags**, every related input: `ResultRel` at the pointer type, at
every oracle and state of LLVM2Lean (it reads neither without flags). Every `PtrRel` case, the
null-block pointers included (`nullBlockWild`). -/
theorem gep_agree (o : FVM.Orc) (st : StG Mem) (ι : PtrMap) (dt : dtyp) (t : Ty)
    (hlay : LayoutAgree dt t) (a : VPtr) (p : PPtr) (hp : PtrRel ι a p)
    (vs : List dvalue) (is : List ((w : Nat) × PVal w)) (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is) :
    ResultRel ι ptrT (eval_gep gep_no_flags dt (vptr a) vs)
      ((runMG o (LLVM2Lean.IR.gep {} t p is) st).map .ptr) := by
  obtain ⟨hty, hlo⟩ := hlay
  rw [eval_gep_noflags]
  cases hidx with
  | nil =>
    obtain ⟨s, hs⟩ := steps_nil dt
    rw [hs]; exact .noClaimV _ _
  | cons hx hrs =>
  rename_i v i0 vs' is'
  rw [gep_noflags]
  cases hx with
  | poison sz =>
    rw [steps_poison, idxBits_poison]
    exact .val _ _ (.poison ptrT (.ptr 0) rfl)
  | int sz i =>
    obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
    rw [steps_int dt sz i vs' k hk, idxBits_val]
    rcases walk_gen vs' dt t is' hty hlo hrs with ⟨s, hs⟩ | ⟨hs, hb⟩ | ⟨steps, bits, hs, hb, hw⟩
    · rw [hs]; exact .noClaimV _ _
    · rw [hs, hb]; exact .val _ _ (.poison ptrT (.ptr 0) rfl)
    · rw [hs, hb]
      rcases hwt : walkE t (bits.map (·.1)) with e | ts
      · simp only [Option.map_some, List.map_cons, termsE, hwt]
        exact .noClaimL _ _ (walkE_err _ _ e hwt)
      have hr := idxBits_range is' bits hb
      obtain ⟨us, hu⟩ := walkE_mod t _ ts hr hwt
      simp only [Option.map_some, List.map_cons, termsE, hwt, hu]
      refine .val _ _ (.ptr _ _ ?_)
      apply ptrRel_shift ι a p hp
      rw [foldl_add_sum, gep_offset_toInt]
      have hn := layoutOk_node dt hlo
      simp only [nodeOk, hty, Bool.and_eq_true, beq_iff_eq] at hn
      have hsum := hw ts hwt
      simp only [vsum] at hsum
      simp only [vsum, List.map_cons, List.sum_cons, hkv]
      rw [Equiv.Bridge.Num.Z_of_N_toInt, hn.1, ← hsum]; omega

/-- **`getelementptr` without flags, both sides in scope** on a path both walk (`GepOk`). -/
theorem gep_agree_strict (o : FVM.Orc) (st : StG Mem) (ι : PtrMap) (dt : dtyp) (t : Ty)
    (hlay : LayoutAgree dt t) (a : VPtr) (p : PPtr) (hp : PtrRel ι a p)
    (vs : List dvalue) (is : List ((w : Nat) × PVal w)) (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is)
    (hok : GepOk dt vs) :
    ResultRel.Strict ι ptrT (eval_gep gep_no_flags dt (vptr a) vs)
      ((runMG o (LLVM2Lean.IR.gep {} t p is) st).map .ptr) := by
  obtain ⟨hty, hlo⟩ := hlay
  obtain ⟨v, vs', rfl, hv, hpath⟩ := hok
  cases hidx with
  | cons hx hrs =>
  rename_i i0 is'
  rw [eval_gep_noflags, gep_noflags]
  rcases hv with ⟨sz, i, rfl⟩ | rfl
  · cases hx
    obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
    rw [steps_int dt sz i vs' k hk, idxBits_val]
    rcases hb : idxBits is' with _ | bits
    · rw [walk_poison dt vs' hpath is' hrs hb]
      exact .val _ _ (.poison ptrT (.ptr 0) rfl)
    · obtain ⟨steps, ts, hs, hw, hsum⟩ := walk_agree dt vs' hpath t is' bits hty hlo hrs hb
      rw [hs]
      have hr := idxBits_range is' bits hb
      obtain ⟨us, hu⟩ := walkE_mod t _ ts hr hw
      simp only [Option.map_some, List.map_cons, termsE, hw, hu]
      refine .val _ _ (.ptr _ _ ?_)
      apply ptrRel_shift ι a p hp
      rw [foldl_add_sum, gep_offset_toInt]
      have hn := layoutOk_node dt hlo
      simp only [nodeOk, hty, Bool.and_eq_true, beq_iff_eq] at hn
      simp only [vsum] at hsum
      simp only [vsum, List.map_cons, List.sum_cons, hkv]
      rw [Equiv.Bridge.Num.Z_of_N_toInt, hn.1, ← hsum]; omega
  · cases hx
    rw [steps_poison, idxBits_poison]
    exact .val _ _ (.poison ptrT (.ptr 0) rfl)

/-- Vellvm's flags of LLVM2Lean's. -/
def vflags (fl : GepFlags) : Vellvm.Syntax.LLVMAst.gep_flags :=
  mk_gep_flags fl.inbounds fl.nusw fl.nuw

open Vellvm.Semantics.Operations.Gep (gep_steps gep_flags_violated gep_inbounds_null_ok) in
/-- **`nuw` with a negative index over a stride of at least 2**: poison on both sides, whatever the
pointer (the unsigned reading of the index wraps the offset; Vellvm's `gep_nuw_ok`, LLVM2Lean's
`gepNoOverflow`, which it tests before reading the pointer). `steps` are Vellvm's index-stride
pairs. -/
theorem gep_nuw_neg_poison (o : FVM.Orc) (st : StG Mem) (ι : PtrMap) (fl : GepFlags)
    (hnuw : fl.nuw = true) (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (a : VPtr) (p : PPtr)
    (hp : PtrRel ι a p) (vs : List dvalue) (is : List ((w : Nat) × PVal w))
    (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is) (hok : GepOk dt vs) (steps : List (Z × Z))
    (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hneg : ∃ k sz, (k, sz) ∈ steps ∧ k.toInt < 0 ∧ 2 ≤ sz.toInt) :
    eval_gep (vflags fl) dt (vptr a) vs = .raise_ret (.DVALUE_Base .DVALUE_Poison) ∧
      (runMG o (LLVM2Lean.IR.gep fl t p is) st) = .ok .poison := by
  obtain ⟨hty, hlo⟩ := hlay
  obtain ⟨v, vs', rfl, hv, hpath⟩ := hok
  cases hidx with
  | cons hx hrs =>
  rename_i i0 is'
  rcases hv with ⟨sz, i, rfl⟩ | rfl
  rotate_left
  · rw [steps_poison] at hsteps; cases hsteps
  cases hx
  obtain ⟨k0, hk0, hkv⟩ := gep_index_int sz i
  have hsteps0 := hsteps
  rw [steps_int dt sz i vs' k0 hk0] at hsteps
  rcases hbr : idxBits is' with _ | bits'
  · rw [walk_poison dt vs' hpath is' hrs hbr] at hsteps; cases hsteps
  obtain ⟨steps', h1, h2, h3, h4, -, -⟩ := walk_terms dt vs' hpath t is' bits' hty hlo hrs hbr
  rw [h1] at hsteps
  have hst : steps = (k0, Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)) :: steps' := by
    cases hsteps; rfl
  subst hst
  have hn := layoutOk_node dt hlo
  simp only [nodeOk, hty, Bool.and_eq_true, beq_iff_eq] at hn
  have hal : (Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)).toInt = t.allocSize := by
    rw [Equiv.Bridge.Num.Z_of_N_toInt, hn.1]
  have hkr := idx64_range (Equiv.Bridge.Int.toBV sz i)
  obtain ⟨k, sz', hmem, hk, hsz⟩ := hneg
  -- the offending step, with its index in range
  have hkge : -2^63 ≤ k.toInt := by
    simp only [List.mem_cons] at hmem
    rcases hmem with he | hm
    · cases he; rw [hkv]; exact hkr.1
    · exact h4 _ hm
  have hbig := nuw_big k sz' hkge hk hsz
  constructor
  · apply eval_gep_viol _ _ _ _ _ hsteps0
    · simp only [gep_flags_violated, vflags, hnuw, Bool.true_and]
      rw [nuw_ok_false _ _ _ ⟨_, hmem, hbig⟩]; simp
  · have hb : idxBits (⟨sz.toNat, .val (Equiv.Bridge.Int.toBV sz i)⟩ :: is') =
        some (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i) :: bits') := by
      rw [idxBits_val, hbr]; rfl
    refine gep_nuw_overflow o st fl hnuw t p _ _
      ((LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).1 * t.allocSize :: steps'.map tterm)
      ((LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).1 % 2 ^ 64 * t.allocSize :: steps'.map uterm)
      hb ?_ ?_ ?_
    · simp only [List.map_cons, termsE, h2]; rfl
    · simp only [List.map_cons, termsE, h3]; rfl
    · rw [List.all_eq_false]
      simp only [List.mem_cons] at hmem
      rcases hmem with he | hm
      · cases he
        refine ⟨_, List.mem_cons_self .., ?_⟩
        simp only [LLVM2Lean.IR.inU64]; rw [← hkv, ← hal]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_and]
        intro _; exact hbig
      · refine ⟨uterm (k, sz'), List.mem_cons_of_mem _ (List.mem_map_of_mem hm), ?_⟩
        simp only [LLVM2Lean.IR.inU64, uterm, hk, ite_true]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_and]
        intro _; exact hbig

open Vellvm.Semantics.Operations.Gep (gep_steps gep_flags_violated gep_inbounds_null_ok) in
/-- **`inbounds` off the null pointer with a nonzero step**: poison on both sides (Vellvm's
`gep_inbounds_null_ok`; LLVM2Lean's null block has size 0). Vellvm's address 0 with any
provenance; `PtrRel` relates it to `Ptr.null` when the provenance is `some []` or `none`
(`nullBlock 0`, `nullBlockWild 0`), and the two conjuncts hold separately in any case. -/
theorem gep_inbounds_null_poison (o : FVM.Orc) (st : StG Mem) (ι : PtrMap) (fl : GepFlags)
    (hin : fl.inbounds = true) (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t)
    (pr : Option (List N)) (vs : List dvalue) (is : List ((w : Nat) × PVal w))
    (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is) (hok : GepOk dt vs) (steps : List (Z × Z))
    (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hnz : ∃ k sz, (k, sz) ∈ steps ∧ k.toInt * sz.toInt ≠ 0) :
    eval_gep (vflags fl) dt (vptr ((0 : Z), pr)) vs = .raise_ret (.DVALUE_Base .DVALUE_Poison) ∧
      (runMG o (LLVM2Lean.IR.gep fl t (.val Ptr.null) is) st) = .ok .poison := by
  obtain ⟨k, sz', hmem, hne⟩ := hnz
  constructor
  · apply eval_gep_viol _ _ _ _ _ hsteps
    have hnull : gep_inbounds_null_ok 0 steps = false := by
      cases hc : gep_inbounds_null_ok 0 steps
      · rfl
      · exact (hne (null_ok_terms steps 0 hc rfl _ hmem)).elim
    have h00 : Z.eqb (0 : Z) 0 = true := rfl
    simp only [gep_flags_violated, vflags, hin, hnull, h00, Bool.true_and, Bool.not_false, Bool.or_true]
  obtain ⟨hty, hlo⟩ := hlay
  obtain ⟨v, vs', rfl, hv, hpath⟩ := hok
  cases hidx with
  | cons hx hrs =>
  rename_i i0 is'
  rcases hv with ⟨sz, i, rfl⟩ | rfl
  rotate_left
  · rw [steps_poison] at hsteps; cases hsteps
  cases hx
  obtain ⟨k0, hk0, hkv⟩ := gep_index_int sz i
  rw [steps_int dt sz i vs' k0 hk0] at hsteps
  rcases hbr : idxBits is' with _ | bits'
  · rw [walk_poison dt vs' hpath is' hrs hbr] at hsteps; cases hsteps
  obtain ⟨steps', h1, h2, h3, -, h5, -⟩ := walk_terms dt vs' hpath t is' bits' hty hlo hrs hbr
  rw [h1] at hsteps
  have hst : steps = (k0, Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)) :: steps' := by
    cases hsteps; rfl
  subst hst
  have hb : idxBits (⟨sz.toNat, .val (Equiv.Bridge.Int.toBV sz i)⟩ :: is') =
      some (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i) :: bits') := by
    rw [idxBits_val, hbr]; rfl
  refine gep_inbounds_nullL o st fl hin t _ _
    ((LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).1 * t.allocSize :: steps'.map tterm)
    ((LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).1 % 2 ^ 64 * t.allocSize :: steps'.map uterm)
    hb ?_ ?_ ?_
  · simp only [List.map_cons, termsE, h2]; rfl
  · simp only [List.map_cons, termsE, h3]; rfl
  · cases hall : (List.map (fun x => x.1)
        (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i) :: bits')).all (· == 0)
    · rfl
    · exfalso
      simp only [List.all_eq_true, beq_iff_eq, List.map_cons, List.mem_cons, forall_eq_or_imp] at hall
      simp only [List.mem_cons] at hmem
      rcases hmem with he | hm
      · cases he; apply hne; rw [hkv, hall.1, Int.zero_mul]
      · exact hne (h5 hall.2 _ hm)

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
omit [LLVM2Lean.IR.Who] in
theorem runMG_getMem_bind {α} (o : FVM.Orc) (st : StG Mem) (f : Mem → MG Mem α) :
    runMG o (LLVM2Lean.IR.getMem >>= f) st = runMG o (f st.mem) st := by
  unfold runMG
  rw [FVM.SemM.run_bind]
  have : FVM.SemM.run (LLVM2Lean.IR.getMem (H := Mem)) o st = .ret [] (.ok st.mem, st) := rfl
  rw [this]
  simp only [FVM.T.ret_bind, FVM.T.prepend_nil]
omit [LLVM2Lean.IR.Who] in
theorem runMG_liftExcept_bind {α β} (o : FVM.Orc) (st : StG Mem) (x : α) (f : α → MG Mem β) :
    runMG o (LLVM2Lean.IR.liftExcept (.ok x) >>= f) st = runMG o (f x) st := by
  unfold runMG
  rw [FVM.SemM.run_bind]
  have : FVM.SemM.run (LLVM2Lean.IR.liftExcept (.ok x) : MG Mem α) o st = .ret [] (.ok x, st) := rfl
  rw [this]
  simp only [FVM.T.ret_bind, FVM.T.prepend_nil]

theorem gep_inobjL (o : FVM.Orc) (st : StG Mem) (fl : GepFlags)
    (t : Ty) (b : LLVM2Lean.IR.BlockId) (off : BitVec 64) (hb0 : b ≠ 0) (k : LLVM2Lean.IR.BlockMeta)
    (hk : st.mem.meta? b = some k)
    (idxs : List ((w : Nat) × PVal w)) bits ts us
    (hb : idxBits idxs = some bits)
    (htr1 : (fl.inbounds || fl.nusw) = true → bits.all (·.2.1) = true)
    (htr2 : fl.nuw = true → bits.all (·.2.2) = true)
    (hts : termsE t (bits.map (·.1)) = .ok ts)
    (hus : termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok us)
    (hno : LLVM2Lean.IR.gepNoOverflow fl ts us = true)
    (hin : (0 ≤ (off.toNat : Int) && (off.toNat : Int) ≤ k.size) = true)
    (hpt : (LLVM2Lean.IR.partialSums ts).all (fun s => 0 ≤ (off.toNat : Int) + s && (off.toNat : Int) + s ≤ k.size) = true)
    (hpu : fl.nuw = true → (LLVM2Lean.IR.partialSums us).all (fun s => 0 ≤ (off.toNat : Int) + s && (off.toNat : Int) + s ≤ k.size) = true) :
    runMG o (LLVM2Lean.IR.gep fl t (.val ⟨b, off, []⟩) idxs) st =
      .ok (.val ⟨b, BitVec.ofInt 64 ((off.toNat : Int) + ts.foldl (· + ·) 0), []⟩) := by
  unfold LLVM2Lean.IR.gep
  simp only [gepTerms_eq]
  split
  next bits' h =>
    have e' : idxBits idxs = some bits' := by
      rw [← h]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    obtain rfl : bits = bits' := Option.some.inj (hb.symm.trans e')
    have h1 : ((fl.inbounds || fl.nusw) && !(bits.all (·.2.1))) = false := by
      cases h : (fl.inbounds || fl.nusw)
      · rfl
      · simp [htr1 h]
    have h2 : (fl.nuw && !(bits.all (·.2.2))) = false := by
      cases h : fl.nuw
      · rfl
      · simp [htr2 h]
    simp only [hts, hus, h1, h2, hno, Bool.false_eq_true, ite_false, runMG_liftExcept_bind]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, hb0]
    split
    · rfl
    rw [LLVM2Lean.IR.blockSize?_mem]
    simp only [bind_assoc, pure_bind]
    rw [runMG_getMem_bind]
    simp only [hk, Option.map_some, hin, hpt, Bool.true_and]
    have hu' : (!fl.nuw || (LLVM2Lean.IR.partialSums us).all
        (fun s => 0 ≤ (off.toNat : Int) + s && (off.toNat : Int) + s ≤ k.size)) = true := by
      cases h : fl.nuw
      · rfl
      · simp only [Bool.not_true, Bool.false_or]; exact hpu h
    simp only [hu', Bool.or_true, Bool.and_self, ite_true]
    rfl
  next h =>
    exact (h bits (by rw [← hb]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl)).elim
end
section
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Semantics.Operations.Gep (gep_nusw_ok gep_nuw_ok in_signed_index_range in_unsigned_index_range gep_index_bits)

omit [LLVM2Lean.IR.Who] in
theorem pow63_toInt : (Z.pow 2 (gep_index_bits - 1)).toInt = 2 ^ 63 := by decide +kernel
omit [LLVM2Lean.IR.Who] in
theorem pow64_toInt' : (Z.pow 2 gep_index_bits).toInt = 2 ^ 64 := by decide +kernel

omit [LLVM2Lean.IR.Who] in
theorem in_signed_iff (x : Z) :
    in_signed_index_range x = decide (-2^63 ≤ x.toInt ∧ x.toInt < 2^63) := by
  unfold in_signed_index_range
  rw [Equiv.Bridge.Num.Z_leb_toInt, Equiv.Bridge.Num.Z_ltb_toInt, Z.toInt_neg, pow63_toInt]
  simp only [Bool.decide_and]

omit [LLVM2Lean.IR.Who] in
theorem in_unsigned_iff (x : Z) :
    in_unsigned_index_range x = decide (0 ≤ x.toInt ∧ x.toInt < 2^64) := by
  unfold in_unsigned_index_range
  rw [Equiv.Bridge.Num.Z_leb_toInt, Equiv.Bridge.Num.Z_ltb_toInt, pow64_toInt']
  simp only [Bool.decide_and]; rfl

omit [LLVM2Lean.IR.Who] in
theorem vsum_take_succ (s : Z × Z) (ss : List (Z × Z)) (j : Nat) :
    vsum ((s :: ss).take (j+1)) = s.1.toInt * s.2.toInt + vsum (ss.take j) := by
  simp [vsum]

omit [LLVM2Lean.IR.Who] in
theorem nusw_ok_true : ∀ (steps : List (Z × Z)) (a off : Z) (lo hi : Int),
    (∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ (s.1.toInt < 2^63 ∨ s.2.toInt = 1)) →
    (∀ j ≤ steps.length, lo ≤ off.toInt + vsum (steps.take j) ∧ off.toInt + vsum (steps.take j) ≤ hi) →
    hi - lo < 2^63 → -2^63 ≤ lo → hi < 2^63 → 0 ≤ a.toInt + lo → a.toInt + hi < 2^64 →
    gep_nusw_ok a off steps = true
  | [], _, _, _, _, _, _, _, _, _, _, _ => by unfold gep_nusw_ok; rfl
  | (k, sz) :: ss, a, off, lo, hi, hk, hp, h1, h2, h3, h4, h5 => by
    unfold gep_nusw_ok
    have p0 := hp 0 (by simp)
    have p1 := hp 1 (by simp)
    simp only [vsum, List.take_zero, List.map_nil, List.sum_nil, Int.add_zero] at p0
    simp only [vsum, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.add_zero] at p1
    have hk0 := hk (k, sz) (by simp)
    simp only at hk0
    have ih := nusw_ok_true ss a (off + k * sz) lo hi (fun s hs => hk s (by simp [hs]))
      (fun j hj => by
        have := hp (j+1) (by simp; omega)
        rw [vsum_take_succ] at this
        simp only [Z.toInt_add', Z.toInt_mul'] at this ⊢; constructor <;> omega) h1 h2 h3 h4 h5
    simp only [in_signed_iff, in_unsigned_iff, Z.toInt_add', Z.toInt_mul', ih, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]
    have hk1 : k.toInt < 2^63 := by
      rcases hk0.2 with h | h
      · exact h
      · rw [h, Int.mul_one] at p1; omega
    omega

omit [LLVM2Lean.IR.Who] in
theorem nuw_ok_true : ∀ (steps : List (Z × Z)) (a off : Z) (lo hi : Int),
    (∀ s ∈ steps, (s.1.toInt < 2^63 ∨ s.2.toInt = 1) ∧ 0 ≤ s.2.toInt ∧ (0 ≤ s.1.toInt ∨ s.2.toInt = 0)) →
    (∀ j ≤ steps.length, lo ≤ off.toInt + vsum (steps.take j) ∧ off.toInt + vsum (steps.take j) ≤ hi) →
    0 ≤ off.toInt → hi < 2^63 → 0 ≤ a.toInt + lo → a.toInt + hi < 2^64 →
    gep_nuw_ok a off steps = true
  | [], _, _, _, _, _, _, _, _, _, _ => by unfold gep_nuw_ok; rfl
  | (k, sz) :: ss, a, off, lo, hi, hk, hp, h0, h3, h4, h5 => by
    unfold gep_nuw_ok
    have p1 := hp 1 (by simp)
    simp only [vsum, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.add_zero] at p1
    have hk0 := hk (k, sz) (by simp)
    simp only at hk0
    have hm : (Z.modulo k (Z.pow 2 gep_index_bits)).toInt * sz.toInt = k.toInt * sz.toInt := by
      rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [pow64_toInt']; omega), pow64_toInt']
      rcases hk0.2.2 with h | h
      · rcases hk0.1 with h' | h'
        · rw [Int.emod_eq_of_lt h (by omega)]
        · rw [h', Int.mul_one] at p1 ⊢; rw [Int.emod_eq_of_lt h (by omega)]; simp
      · rw [h]; simp
    have hnn : 0 ≤ k.toInt * sz.toInt := by
      rcases hk0.2.2 with h | h
      · exact Int.mul_nonneg h hk0.2.1
      · rw [h]; simp
    have ih := nuw_ok_true ss a (off + (k % Z.pow 2 gep_index_bits) * sz) lo hi (fun s hs => hk s (by simp [hs]))
      (fun j hj => by
        have := hp (j+1) (by simp; omega)
        rw [vsum_take_succ] at this
        have e : (k % Z.pow 2 gep_index_bits) = Z.modulo k (Z.pow 2 gep_index_bits) := rfl
        simp only [Z.toInt_add', Z.toInt_mul', e, hm] at this ⊢; constructor <;> omega)
      (by
        have e : (k % Z.pow 2 gep_index_bits) = Z.modulo k (Z.pow 2 gep_index_bits) := rfl
        simp only [Z.toInt_add', Z.toInt_mul', e, hm]; omega) h3 h4 h5
    have e : (k % Z.pow 2 gep_index_bits) = Z.modulo k (Z.pow 2 gep_index_bits) := rfl
    simp only [in_unsigned_iff, Z.toInt_add', Z.toInt_mul', e, hm, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ih⟩
    omega
end
section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Semantics.Operations.Gep (gep_index_trunc_ok gep_trunc_violated in_signed_index_range in_unsigned_index_range gep_index_bits)

omit [LLVM2Lean.IR.Who] in
theorem scanl_mem : ∀ (l : List Int) (acc s : Int), s ∈ l.scanl (· + ·) acc →
    ∃ j ≤ l.length, s = acc + (l.take j).sum
  | [], acc, s, h => by simp at h; exact ⟨0, by simp, by simp [h]⟩
  | x :: l, acc, s, h => by
    rw [List.scanl_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := scanl_mem l (acc + x) s h
      exact ⟨j+1, by simp; omega, by simp; omega⟩

omit [LLVM2Lean.IR.Who] in
theorem partialSums_mem (l : List Int) (s : Int) (h : s ∈ LLVM2Lean.IR.partialSums l) :
    ∃ j ≤ l.length, s = (l.take j).sum := by
  unfold LLVM2Lean.IR.partialSums at h
  obtain ⟨j, hj, e⟩ := scanl_mem l 0 s (List.mem_of_mem_drop h)
  exact ⟨j, hj, by omega⟩
end
section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Semantics.Operations.Gep (gep_index_trunc_ok gep_trunc_violated in_signed_index_range in_unsigned_index_range gep_index_bits)


omit [LLVM2Lean.IR.Who] in
theorem trunc_ok_signed (sz : positive) (i : Vellvm.Numeric.Integers.bit_int sz) :
    gep_index_trunc_ok false (.DVALUE_Base (.DVALUE_I sz i)) =
      (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).2.1 := by
  simp only [gep_index_trunc_ok, LLVM2Lean.IR.idx64, LLVM2Lean.IR.inI64, Bool.false_eq_true, ite_false,
    in_signed_index_range]
  rw [show Vellvm.Semantics.VellvmIntegers.signed i = Vellvm.Numeric.Integers.signed sz i from rfl]
  rw [Equiv.Bridge.Num.Z_leb_toInt, Equiv.Bridge.Num.Z_leb_toInt, Equiv.Bridge.Num.Z_ltb_toInt,
    Z.toInt_neg, pow63_toInt, Equiv.Bridge.Int.signed_toInt, gep_index_bits_eq]
  have h1 := BitVec.le_toInt (Equiv.Bridge.Int.toBV sz i)
  have h2 := BitVec.toInt_lt (x := Equiv.Bridge.Int.toBV sz i)
  have hz : (Zpos sz).toInt = sz.toNat := rfl
  have h64 : (64 : Z).toInt = 64 := rfl
  rw [hz, h64]
  by_cases h : sz.toNat ≤ 64
  · have : (2:Int) ^ (sz.toNat - 1) ≤ 2 ^ 63 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show sz.toNat - 1 ≤ 63 by omega)
      exact_mod_cast this
    simp only [show ((sz.toNat : Int) ≤ 64) from by omega, decide_true, Bool.true_or]
    symm; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · simp only [show ¬ ((sz.toNat : Int) ≤ 64) from by omega, decide_false, Bool.false_or]

omit [LLVM2Lean.IR.Who] in
theorem trunc_ok_unsigned (sz : positive) (i : Vellvm.Numeric.Integers.bit_int sz) :
    gep_index_trunc_ok true (.DVALUE_Base (.DVALUE_I sz i)) =
      (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).2.2 := by
  simp only [gep_index_trunc_ok, LLVM2Lean.IR.idx64, ite_true, in_unsigned_index_range]
  rw [show Vellvm.Semantics.VellvmIntegers.unsigned i = Vellvm.Numeric.Integers.unsigned sz i from rfl]
  rw [Equiv.Bridge.Num.Z_leb_toInt, Equiv.Bridge.Num.Z_leb_toInt, Equiv.Bridge.Num.Z_ltb_toInt,
    pow64_toInt', Equiv.Bridge.Int.unsigned_toInt, gep_index_bits_eq]
  have h2 := (Equiv.Bridge.Int.toBV sz i).isLt
  have hz : (Zpos sz).toInt = sz.toNat := rfl
  have h64 : (64 : Z).toInt = 64 := rfl
  have h0 : (0 : Z).toInt = 0 := rfl
  rw [hz, h64, h0]
  by_cases h : sz.toNat ≤ 64
  · have : 2 ^ sz.toNat ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h
    simp only [show ((sz.toNat : Int) ≤ 64) from by omega, decide_true, Bool.true_or]
    symm; simp only [decide_eq_true_eq]; omega
  · simp only [show ¬ ((sz.toNat : Int) ≤ 64) from by omega, decide_false, Bool.false_or]
    simp only [Int.natCast_nonneg, decide_true, Bool.true_and]
    simp only [decide_eq_decide]; push_cast; omega

omit [LLVM2Lean.IR.Who] in
theorem trunc_all (u : Bool) : ∀ (vs : List dvalue) (is : List ((w : Nat) × PVal w)) bits,
    LLVM2Lean.IR.ListRel GepIdxRel vs is → idxBits is = some bits →
    vs.all (gep_index_trunc_ok u) = bits.all (fun x => if u then x.2.2 else x.2.1)
  | [], [], bits, _, hb => by simp [idxBits] at hb; subst hb; rfl
  | _ :: _, _ :: _, bits, .cons hx hr, hb => by
    cases hx with
    | poison sz => rw [idxBits_poison] at hb; cases hb
    | int sz i =>
      rename_i vs is
      rw [idxBits_val] at hb
      rcases hbr : idxBits is with _ | bits' <;> rw [hbr] at hb <;> cases hb
      simp only [List.all_cons, trunc_all u vs is bits' hr hbr]
      cases u
      · rw [trunc_ok_signed]; rfl
      · rw [trunc_ok_unsigned]; rfl
end

section
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty MG StG PVal GepFlags)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Bridge

omit [LLVM2Lean.IR.Who] in
theorem take_sum_bound : ∀ (l : List Int) (lo hi : Int),
    (∀ j ≤ l.length, lo ≤ (l.take j).sum ∧ (l.take j).sum ≤ hi) → ∀ x ∈ l, lo - hi ≤ x ∧ x ≤ hi - lo
  | [], _, _, _, x, hx => by simp at hx
  | y :: l, lo, hi, h, x, hx => by
    have h0 := h 0 (by simp)
    have h1 := h 1 (by simp)
    simp at h0 h1
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have := take_sum_bound l (lo - y) (hi - y) (fun j hj => by
        have := h (j+1) (by simp; omega); simp at this; omega) x hx
      omega

omit [LLVM2Lean.IR.Who] in
theorem take_sum_nonneg : ∀ (l : List Int), (∀ x ∈ l, 0 ≤ x) → ∀ j, 0 ≤ (l.take j).sum
  | [], _, j => by simp
  | y :: l, h, 0 => by simp
  | y :: l, h, j+1 => by
    simp only [List.take_succ_cons, List.sum_cons]
    have := take_sum_nonneg l (fun x hx => h x (by simp [hx])) j
    have := h y (by simp); omega

omit [LLVM2Lean.IR.Who] in
theorem tterm_take_sum (steps : List (Z × Z)) (j : Nat) :
    ((steps.map tterm).take j).sum = vsum (steps.take j) := by
  rw [← List.map_take]; rfl

section
variable {H : Type} [LLVM2Lean.IR.LHeap H]
theorem gep_trunc_poisonL (o : FVM.Orc) (st : StG H) (fl : GepFlags)
    (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w)) bits
    (hb : idxBits idxs = some bits)
    (hv : (((fl.inbounds || fl.nusw) && !(bits.all (·.2.1))) || (fl.nuw && !(bits.all (·.2.2)))) = true) :
    runMG o (LLVM2Lean.IR.gep fl t base idxs) st = .ok .poison := by
  unfold LLVM2Lean.IR.gep
  split
  next bits' h =>
    have e' : idxBits idxs = some bits' := by
      rw [← h]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    obtain rfl : bits = bits' := Option.some.inj (hb.symm.trans e')
    cases h1 : ((fl.inbounds || fl.nusw) && !(bits.all (·.2.1)))
    · rw [h1, Bool.false_or] at hv
      simp only [h1, hv, Bool.false_eq_true, ite_false, ite_true]
      rfl
    · simp only [h1, ite_true]; rfl
  next h =>
    exact (h bits (by rw [← hb]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl)).elim
end

end

open Vellvm.Semantics.Operations.Gep (gep_steps gep_flags_violated gep_inbounds_null_ok gep_trunc_violated eval_gep gep_offset) in
/-- The core of `gep_flags_in_object`: under `nuw`, every step has a non-negative index or a zero
stride. -/
theorem gep_flags_in_object_core (o : FVM.Orc) (st : StG Mem) (ι : PtrMap) (fl : GepFlags)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (addr : Z) (aid : N)
    (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : ι.blockOf aid = some (b, base)) (hb0 : b ≠ 0)
    (k : LLVM2Lean.IR.BlockMeta) (hk : st.mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt ≤ k.size)
    (vs : List dvalue) (is : List ((w : Nat) × PVal w)) (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is)
    (hok : GepOk dt vs) (steps : List (Z × Z)) (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hpart : ∀ j ≤ steps.length,
      0 ≤ addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ∧
      addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ≤ k.size)
    (hnuwIdx : fl.nuw = true → ∀ s ∈ steps, 0 ≤ s.1.toInt ∨ s.2.toInt ≤ 0) :
    ResultRel.Strict ι ptrT (eval_gep (vflags fl) dt (vptr (addr, some [aid])) vs)
      ((runMG o (LLVM2Lean.IR.gep fl t (.val (blockPtr b addr base)) is) st).map .ptr) := by
  obtain ⟨hty, hlo⟩ := hlay
  have hsteps0 := hsteps
  obtain ⟨v, vs', rfl, hv, hpath⟩ := hok
  cases hidx with
  | cons hx hrs =>
  rename_i i0 is'
  rcases hv with ⟨sz, i, rfl⟩ | rfl
  rotate_left
  · rw [steps_poison] at hsteps; cases hsteps
  cases hx
  obtain ⟨k0, hk0, hkv⟩ := gep_index_int sz i
  rw [steps_int dt sz i vs' k0 hk0] at hsteps
  rcases hbr : idxBits is' with _ | bits'
  · rw [walk_poison dt vs' hpath is' hrs hbr] at hsteps; cases hsteps
  obtain ⟨steps', h1, h2, h3, h4, -, h6⟩ := walk_terms dt vs' hpath t is' bits' hty hlo hrs hbr
  rw [h1] at hsteps
  have hst : steps = (k0, Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)) :: steps' := by
    cases hsteps; rfl
  subst hst
  have hn := layoutOk_node dt hlo
  simp only [nodeOk, hty, Bool.and_eq_true, beq_iff_eq] at hn
  have hal : (Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)).toInt = t.allocSize := by
    rw [Equiv.Bridge.Num.Z_of_N_toInt, hn.1]
  have hkr := idx64_range (Equiv.Bridge.Int.toBV sz i)
  generalize hsdef : (k0, Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)) :: steps' = steps at hpart hnuwIdx hsteps0
  generalize hbdef : LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i) :: bits' = bits
  have hb : idxBits (⟨sz.toNat, .val (Equiv.Bridge.Int.toBV sz i)⟩ :: is') = some bits := by
    rw [idxBits_val, hbr, ← hbdef]; rfl
  have hidx' : LLVM2Lean.IR.ListRel GepIdxRel (.DVALUE_Base (.DVALUE_I sz i) :: vs')
      (⟨sz.toNat, .val (Equiv.Bridge.Int.toBV sz i)⟩ :: is') := .cons (.int sz i) hrs
  have htf := trunc_all false _ _ bits hidx' hb
  have htt := trunc_all true _ _ bits hidx' hb
  simp only [Bool.false_eq_true, ite_false, ite_true] at htf htt
  -- the step facts
  have hS4 : ∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ (s.1.toInt < 2^63 ∨ s.2.toInt = 1) := by
    intro s hs
    rw [← hsdef, List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [hkv]; exact ⟨hkr.1, .inl hkr.2⟩
    · exact ⟨h4 s hs, (h6 s hs).2⟩
  have hS6 : ∀ s ∈ steps, 0 ≤ s.2.toInt := by
    intro s hs
    rw [← hsdef, List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [hal]; omega
    · exact (h6 s hs).1
  have hts : termsE t (bits.map (·.1)) = .ok (steps.map tterm) := by
    subst hbdef hsdef; simp only [List.map_cons, termsE, h2, tterm, hkv, hal]; rfl
  have hus : termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok (steps.map uterm) := by
    have hm : (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).1 % 2 ^ 64 =
        (if k0.toInt < 0 then k0.toInt % 2 ^ 64 else k0.toInt) := by
      rw [← hkv]; split
      · rfl
      · exact Int.emod_eq_of_lt (by omega) (by omega)
    subst hbdef hsdef; simp only [List.map_cons, termsE, h3, uterm, hm, hal]; rfl
  rw [eval_gep_steps _ dt _ _ steps hsteps0]
  cases htv : gep_trunc_violated (vflags fl) (.DVALUE_Base (.DVALUE_I sz i) :: vs')
  rotate_left
  · simp only [Bool.or_true, ite_true]
    rw [gep_trunc_poisonL o st fl t _ _ bits hb (by
      simp only [gep_trunc_violated, vflags, htf, htt] at htv; exact htv)]
    exact .val _ _ (.poison ptrT (.ptr 0) rfl)
  -- in range: both sides move the pointer
  have hp' : ∀ j ≤ steps.length, 0 ≤ addr.toInt - base.toInt + vsum (steps.take j) ∧
      addr.toInt - base.toInt + vsum (steps.take j) ≤ k.size := by
    intro j hj; have := hpart j hj; rw [gep_offset_toInt] at this; exact this
  have hz0 : (0 : Z).toInt = 0 := rfl
  have hp0 : ∀ j ≤ steps.length, base.toInt - addr.toInt ≤ (0 : Z).toInt + vsum (steps.take j) ∧
      (0 : Z).toInt + vsum (steps.take j) ≤ k.size - (addr.toInt - base.toInt) := by
    intro j hj; have := hp' j hj; rw [hz0]; constructor <;> omega
  have ham : addr % Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits = addr := by
    apply Equiv.Bridge.Num.Z_toInt_inj
    have e : addr % Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits =
        Z.modulo addr (Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits) := rfl
    rw [e, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [pow64_toInt']; omega), pow64_toInt']
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hnusw := nusw_ok_true steps addr 0 (base.toInt - addr.toInt) (k.size - (addr.toInt - base.toInt))
    hS4 hp0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnuwE : fl.nuw = true → ∀ s ∈ steps, uterm s = tterm s := by
    intro hn s hs
    rcases hnuwIdx hn s hs with h | h
    · simp only [uterm, tterm, show ¬ s.1.toInt < 0 from by omega, ite_false]
    · have h0 : s.2.toInt = 0 := by have := hS6 s hs; omega
      simp only [uterm, tterm, h0, Int.mul_zero]
  have hviol : gep_flags_violated (vflags fl) addr steps = false := by
    have hne : Z.eqb addr 0 = false := by
      rw [Equiv.Bridge.Num.Z_eqb_toInt, hz0]; simp only [beq_eq_false_iff_ne]; omega
    simp only [gep_flags_violated, vflags, ham, hnusw, hne, Bool.not_true, Bool.and_false,
      Bool.false_or]
    cases hn : fl.nuw
    · rfl
    · have := nuw_ok_true steps addr 0 (base.toInt - addr.toInt) (k.size - (addr.toInt - base.toInt))
        (fun s hs => ⟨(hS4 s hs).2, hS6 s hs, by have := hS6 s hs; rcases hnuwIdx hn s hs with h | h; exact .inl h; exact .inr (by omega)⟩) hp0 (by rw [hz0]; omega) (by omega)
        (by omega) (by omega)
      simp [this]
  rw [hviol]
  simp only
  -- LLVM2Lean
  have hoffN : ((BitVec.ofInt 64 (addr.toInt - base.toInt)).toNat : Int) = addr.toInt - base.toInt := by
    rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    have h64 : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := rfl
    rw [h64]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hpsT : ∀ x ∈ LLVM2Lean.IR.partialSums (steps.map tterm),
      0 ≤ addr.toInt - base.toInt + x ∧ addr.toInt - base.toInt + x ≤ k.size := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := partialSums_mem _ x hx
    rw [tterm_take_sum]; exact hp' j (by simpa using hj)
  have htermB : ∀ x ∈ steps.map tterm, -(k.size : Int) ≤ x ∧ x ≤ k.size := by
    have := take_sum_bound (steps.map tterm) (base.toInt - addr.toInt) (k.size - (addr.toInt - base.toInt))
      (fun j hj => by rw [tterm_take_sum]; have := hp' j (by simpa using hj); constructor <;> omega)
    intro x hx; have := this x hx; constructor <;> omega
  have hus' : fl.nuw = true → steps.map uterm = steps.map tterm := fun hn =>
    List.map_congr_left (hnuwE hn)
  have htermN : fl.nuw = true → ∀ x ∈ steps.map tterm, 0 ≤ x := by
    intro hn x hx
    simp only [List.mem_map] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rcases hnuwIdx hn s hs with h | h
    · exact Int.mul_nonneg h (hS6 s hs)
    · have h0 : s.2.toInt = 0 := by have := hS6 s hs; omega
      simp [tterm, h0]
  have hno : LLVM2Lean.IR.gepNoOverflow fl (steps.map tterm) (steps.map uterm) = true := by
    simp only [LLVM2Lean.IR.gepNoOverflow, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · right
      simp only [List.all_eq_true, LLVM2Lean.IR.inI64, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have := htermB x hx; constructor <;> omega
      · have := hpsT x hx; constructor <;> omega
    · cases hn : fl.nuw
      · left; rfl
      · right
        rw [hus' hn]
        simp only [List.all_eq_true, LLVM2Lean.IR.inU64, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have := htermB x hx; have := htermN hn x hx; constructor <;> omega
        · have := hpsT x hx
          obtain ⟨j, hj, rfl⟩ := partialSums_mem _ x hx
          have := take_sum_nonneg _ (htermN hn) j
          constructor <;> omega
  have hrun := gep_inobjL o st fl t b (BitVec.ofInt 64 (addr.toInt - base.toInt)) hb0 k hk _ bits
    (steps.map tterm) (steps.map uterm) hb
    (fun h => by
      have h' := htv
      simp only [gep_trunc_violated, vflags, htf, htt] at h'
      rw [h] at h'
      cases hall : bits.all (·.2.1)
      · rw [hall] at h'; cases h'
      · rfl)
    (fun h => by
      have h' := htv
      simp only [gep_trunc_violated, vflags, htf, htt] at h'
      rw [h] at h'
      cases hall : bits.all (·.2.2)
      · rw [hall] at h'; simp at h'
      · rfl)
    hts hus hno
    (by rw [hoffN]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
    (by
      rw [hoffN]; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact hpsT)
    (fun hn => by
      rw [hoffN, hus' hn]; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact hpsT)
  rw [hrun]
  refine .val _ _ (.ptr _ _ ?_)
  have := ptrRel_shift ι (addr, some [aid]) (.val (blockPtr b addr base)) (PtrRel.alloc addr aid b base hι)
    (gep_offset steps) ((steps.map tterm).foldl (· + ·) 0)
    (by rw [foldl_add_sum, gep_offset_toInt]; simp only [vsum, Int.zero_add]; rfl)
  exact this

open Vellvm.Semantics.Operations.Gep (gep_steps gep_offset) in
/-- **A flagged `getelementptr` that stays inside its allocation**: through an allocation's
pointer (`PtrRel.alloc`), when every partial offset stays within LLVM2Lean's block `[0, size]`
and the allocation's Vellvm addresses are in `(0, 2^63)` (Vellvm's `inbounds` is poison at address
0, and never allocates there), the results are related, as without flags.

The two side conditions:
* `hb0 : b ≠ 0`: the block is not the null block. It is free under `MemRel`: `MemRel.inj` makes
  `μ.ι` avoid block 0 (`PtrMap.Injective`, Bridge/Mem.lean), see `gep_flags_in_object_memRel`.
* `hnuwIdx`: under `nuw`, no step has a negative index at stride 1. A negative index at a stride
  of at least 2 is covered here (poison on both sides, `gep_nuw_neg_poison`); a negative index at
  stride 1 is left out here, and covered by `gep_flags_in_object_fit`, which takes `hfit` (the
  block does not wrap the address space) in place of `hnuwIdx`.

Out of the object, `inbounds` is poison in LLVM2Lean only (D-0007); `nusw`/`nuw` wraps read the
block's address (D-0020). -/
theorem gep_flags_in_object (o : FVM.Orc) (st : StG Mem) (ι : PtrMap) (fl : GepFlags)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (addr : Z) (aid : N)
    (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : ι.blockOf aid = some (b, base)) (hb0 : b ≠ 0)
    (k : LLVM2Lean.IR.BlockMeta) (hk : st.mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt ≤ k.size)
    (vs : List dvalue) (is : List ((w : Nat) × PVal w)) (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is)
    (hok : GepOk dt vs) (steps : List (Z × Z)) (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hpart : ∀ j ≤ steps.length,
      0 ≤ addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ∧
      addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ≤ k.size)
    (hnuwIdx : fl.nuw = true → ∀ s ∈ steps, 0 ≤ s.1.toInt ∨ s.2.toInt ≠ 1) :
    ResultRel.Strict ι ptrT (eval_gep (vflags fl) dt (vptr (addr, some [aid])) vs)
      ((runMG o (LLVM2Lean.IR.gep fl t (.val (blockPtr b addr base)) is) st).map .ptr) := by
  by_cases hneg : fl.nuw = true ∧ ∃ s ∈ steps, s.1.toInt < 0 ∧ 2 ≤ s.2.toInt
  · obtain ⟨hn, s, hs, h1, h2⟩ := hneg
    obtain ⟨hV, hL⟩ := gep_nuw_neg_poison o st ι fl hn dt t hlay (addr, some [aid])
      (.val (blockPtr b addr base)) (PtrRel.alloc addr aid b base hι) vs is hidx hok steps hsteps
      ⟨s.1, s.2, hs, h1, h2⟩
    rw [hV, hL]
    exact .val _ _ (.poison ptrT (.ptr 0) rfl)
  · refine gep_flags_in_object_core o st ι fl dt t hlay addr aid b base hι hb0 k hk hbase hoff vs is
      hidx hok steps hsteps hpart (fun hn s hs => ?_)
    rcases hnuwIdx hn s hs with h | h
    · exact .inl h
    · by_cases h1 : 0 ≤ s.1.toInt
      · exact .inl h1
      · have : ¬ 2 ≤ s.2.toInt := fun h2 => hneg ⟨hn, s, hs, by omega, h2⟩
        exact .inr (by omega)

open Vellvm.Semantics.Operations.Gep (gep_steps gep_offset) in
/-- `gep_flags_in_object` under `MemRel`: the side condition `b ≠ 0` is discharged by
`MemRel.inj` (an injective `ι` avoids the null block). -/
theorem gep_flags_in_object_memRel (o : FVM.Orc) (st : StG Mem) (μ : MemMap) (s : VState)
    (hm : MemRel μ s st.mem) (fl : GepFlags)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (addr : Z) (aid : N)
    (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (k : LLVM2Lean.IR.BlockMeta) (hk : st.mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt ≤ k.size)
    (vs : List dvalue) (is : List ((w : Nat) × PVal w)) (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is)
    (hok : GepOk dt vs) (steps : List (Z × Z)) (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hpart : ∀ j ≤ steps.length,
      0 ≤ addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ∧
      addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ≤ k.size)
    (hnuwIdx : fl.nuw = true → ∀ s ∈ steps, 0 ≤ s.1.toInt ∨ s.2.toInt ≠ 1) :
    ResultRel.Strict μ.ι ptrT (eval_gep (vflags fl) dt (vptr (addr, some [aid])) vs)
      ((runMG o (LLVM2Lean.IR.gep fl t (.val (blockPtr b addr base)) is) st).map .ptr) :=
  gep_flags_in_object o st μ.ι fl dt t hlay addr aid b base hι (hm.inj.1 aid b base hι) k hk hbase
    hoff vs is hidx hok steps hsteps hpart hnuwIdx

omit [LLVM2Lean.IR.Who] in
/-- The unsigned reading of a step's index (modulo `2^64`) never lowers its term, and raises it by
at least `2^64` when the index is negative and the stride positive. -/
theorem uterm_ge (k sz : Int) (hk : -2^63 ≤ k) (hsz : 0 ≤ sz) (hb : k * sz < 2^63) :
    k * sz ≤ (k % 2^64) * sz ∧ (k < 0 → 1 ≤ sz → k * sz + 2^64 ≤ (k % 2^64) * sz) := by
  by_cases hn : k < 0
  · have e : k % 2^64 = k + 2^64 := by omega
    rw [e, Int.add_mul]
    have : (0 : Int) ≤ 2^64 * sz := Int.mul_nonneg (by decide) hsz
    refine ⟨by omega, fun _ h1 => ?_⟩
    have : (2^64 : Int) * 1 ≤ 2^64 * sz := Int.mul_le_mul_of_nonneg_left h1 (by decide)
    omega
  · refine ⟨?_, fun h => absurd h hn⟩
    by_cases h0 : sz = 0
    · subst h0; simp
    · have h1 : k * 1 ≤ k * sz := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.le_refl _

open Vellvm.Semantics.Operations.Gep (gep_nuw_ok gep_index_bits) in
omit [LLVM2Lean.IR.Who] in
/-- **Vellvm's `nuw` wrap test fails** when some step's unsigned term exceeds its signed term by
`2^64` and every signed partial sum keeps the address non-negative: at that step, the address plus
the unsigned offset reaches `2^64`. -/
theorem nuw_ok_wrap : ∀ (steps : List (Z × Z)) (a off : Z),
    (∀ s ∈ steps, s.1.toInt * s.2.toInt ≤ (s.1.toInt % 2^64) * s.2.toInt) →
    (∃ s ∈ steps, s.1.toInt * s.2.toInt + 2^64 ≤ (s.1.toInt % 2^64) * s.2.toInt) →
    (∀ j ≤ steps.length, 0 ≤ a.toInt + off.toInt + vsum (steps.take j)) →
    gep_nuw_ok a off steps = false
  | [], _, _, _, ⟨s, hs, _⟩, _ => by simp at hs
  | (k, sz) :: ss, a, off, hge, ⟨s, hs, hw⟩, hp => by
    unfold gep_nuw_ok
    have e : (k % Z.pow 2 gep_index_bits) = Z.modulo k (Z.pow 2 gep_index_bits) := rfl
    have hm : (Z.modulo k (Z.pow 2 gep_index_bits)).toInt = k.toInt % 2^64 := by
      rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [pow64_toInt']; omega), pow64_toInt']
    have p1 := hp 1 (by simp)
    simp only [vsum, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.add_zero] at p1
    have hk := hge (k, sz) (by simp)
    simp only at hk
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only at hw
      simp only [in_unsigned_iff, Z.toInt_add', Z.toInt_mul', e, hm, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      left; right; omega
    · simp only [Bool.and_eq_false_iff]; right
      refine nuw_ok_wrap ss a _ (fun s hs => hge s (by simp [hs])) ⟨s, hs, hw⟩ (fun j hj => ?_)
      have := hp (j+1) (by simp; omega)
      rw [vsum_take_succ] at this
      simp only at this
      simp only [Z.toInt_add', Z.toInt_mul', e, hm]
      omega

omit [LLVM2Lean.IR.Who] in
theorem scanl_take_mem : ∀ (l : List Int) (acc : Int) (j : Nat), j ≤ l.length →
    acc + (l.take j).sum ∈ l.scanl (· + ·) acc
  | [], acc, j, _ => by simp
  | _ :: _, acc, 0, _ => by simp
  | y :: l, acc, j+1, hj => by
    rw [List.scanl_cons, List.mem_cons]; right
    have := scanl_take_mem l (acc + y) j (by simp at hj; omega)
    simpa [Int.add_assoc] using this

omit [LLVM2Lean.IR.Who] in
/-- A non-empty prefix sum is a partial sum (`partialSums`). -/
theorem take_sum_mem_partialSums (l : List Int) (j : Nat) (h1 : 1 ≤ j) (hj : j ≤ l.length) :
    (l.take j).sum ∈ LLVM2Lean.IR.partialSums l := by
  cases l with
  | nil => simp at hj; omega
  | cons y l =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    unfold LLVM2Lean.IR.partialSums
    rw [List.scanl_cons, List.drop_one, List.tail_cons]
    have := scanl_take_mem l (0 + y) j (by simp at hj; omega)
    simpa using this

omit [LLVM2Lean.IR.Who] in
/-- Some prefix of the unsigned terms exceeds the same prefix of the signed terms by `2^64`, when
no unsigned term is below its signed term and one is `2^64` above it. -/
theorem wrap_prefix : ∀ (l : List (Z × Z)), (∀ s ∈ l, tterm s ≤ uterm s) →
    (∃ s ∈ l, tterm s + 2^64 ≤ uterm s) →
    ∃ j, 1 ≤ j ∧ j ≤ l.length ∧ ((l.map tterm).take j).sum + 2^64 ≤ ((l.map uterm).take j).sum
  | [], _, ⟨s, hs, _⟩ => by simp at hs
  | y :: l, hge, ⟨s, hs, hw⟩ => by
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨1, Nat.le_refl _, by simp, by simpa using hw⟩
    · obtain ⟨j, h1, hj, hsum⟩ := wrap_prefix l (fun s hs => hge s (by simp [hs])) ⟨s, hs, hw⟩
      have := hge y (by simp)
      exact ⟨j+1, by omega, by simp; omega, by simp only [List.map_cons, List.take_succ_cons, List.sum_cons]; omega⟩

/-- **LLVM2Lean's `nuw` wrap off a block that does not wrap**: from offset `off` of block `b` (whose
addresses `[k.addr, k.addr + size]` stay below `2^64`), when some partial sum of the unsigned terms
takes `off` to `2^64` or beyond, `gep nuw` is poison. The in-object test fails (past the block),
then `inbounds` is poison, and otherwise the wrap test on the block's address fails, whatever that
address is. Poison decided earlier (an index truncation, `gepNoOverflow`) is poison too. -/
theorem gep_nuw_wrapL (o : FVM.Orc) (st : StG Mem) (fl : GepFlags) (hnuw : fl.nuw = true)
    (t : Ty) (b : LLVM2Lean.IR.BlockId) (off : BitVec 64) (hb0 : b ≠ 0) (k : LLVM2Lean.IR.BlockMeta)
    (hk : st.mem.meta? b = some k) (hfit : k.addr.toNat + k.size < 2 ^ 64) (hin : off.toNat ≤ k.size)
    (idxs : List ((w : Nat) × PVal w)) bits ts us
    (hb : idxBits idxs = some bits) (hts : termsE t (bits.map (·.1)) = .ok ts)
    (hus : termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok us)
    (hnz : (bits.map (·.1)).all (· == 0) = false)
    (hwrap : ∃ x ∈ LLVM2Lean.IR.partialSums us, 2 ^ 64 ≤ (off.toNat : Int) + x) :
    runMG o (LLVM2Lean.IR.gep fl t (.val ⟨b, off, []⟩) idxs) st = .ok .poison := by
  obtain ⟨x, hx, hxw⟩ := hwrap
  have hA : (k.addr + off).toNat = k.addr.toNat + off.toNat := BitVec.toNat_add_of_lt (by omega)
  have hinb : (LLVM2Lean.IR.partialSums us).all
      (fun s => 0 ≤ (off.toNat : Int) + s && (off.toNat : Int) + s ≤ k.size) = false := by
    rw [List.all_eq_false]; exact ⟨x, hx, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  have hok : (LLVM2Lean.IR.partialSums us).all
      (fun s => LLVM2Lean.IR.inU64 (((k.addr + off).toNat : Nat) + s)) = false := by
    rw [List.all_eq_false]
    exact ⟨x, hx, by simp only [LLVM2Lean.IR.inU64, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  unfold LLVM2Lean.IR.gep
  simp only [gepTerms_eq]
  split
  next bits' h =>
    have e' : idxBits idxs = some bits' := by
      rw [← h]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    obtain rfl : bits = bits' := Option.some.inj (hb.symm.trans e')
    simp only [hts, hus, hnuw, hnz, hb0, Bool.true_and, Bool.or_true, Bool.not_true, Bool.false_or,
      Bool.or_false, ite_false, Bool.false_eq_true, Bool.true_and]
    split
    · rfl
    split
    · rfl
    rw [runMG_liftExcept_bind, runMG_liftExcept_bind]
    split
    · rfl
    rw [LLVM2Lean.IR.blockSize?_mem]
    simp only [bind_assoc, pure_bind]
    rw [runMG_getMem_bind]
    simp only [hk, Option.map_some, hinb, Bool.and_false, Bool.false_eq_true, ite_false]
    split
    · rfl
    have h00 : (0 != 0) = false := rfl
    simp only [h00, Bool.false_eq_true, ite_false]
    unfold LLVM2Lean.IR.blockAddr?
    rw [LLVM2Lean.IR.access_fixedOf_mem]
    simp only [bind_assoc, pure_bind]
    rw [runMG_getMem_bind]
    simp only [LLVM2Lean.IR.Mem.fixedOf, hk, Option.map_some, hok, Bool.and_false,
      Bool.false_eq_true, ite_false]
    rfl
  next h =>
    exact (h bits (by rw [← hb]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl)).elim

omit [LLVM2Lean.IR.Who] in
/-- A step's unsigned term (`uterm`) against its signed one (`tterm`), for an index of at least
`-2^63`, a non-negative stride and a signed term below `2^63`: it is Vellvm's unsigned term
(index modulo `2^64`), never below the signed one, and `2^64` above it at a negative index and a
positive stride. -/
theorem uterm_cmp (s : Z × Z) (hk : -2^63 ≤ s.1.toInt) (hsz : 0 ≤ s.2.toInt) (hb : tterm s < 2^63) :
    uterm s = (s.1.toInt % 2^64) * s.2.toInt ∧ tterm s ≤ uterm s ∧
      (s.1.toInt < 0 → 1 ≤ s.2.toInt → tterm s + 2^64 ≤ uterm s) := by
  simp only [tterm] at hb
  have := uterm_ge s.1.toInt s.2.toInt hk hsz hb
  by_cases hn : s.1.toInt < 0
  · have hu : uterm s = (s.1.toInt % 2^64) * s.2.toInt := by simp only [uterm, hn, ite_true]
    refine ⟨hu, ?_, fun _ h1 => ?_⟩
    · rw [hu]; exact this.1
    · rw [hu]; exact this.2 hn h1
  · have hu : uterm s = s.1.toInt * s.2.toInt := by simp only [uterm, hn, ite_false]
    have he : (s.1.toInt % 2^64) * s.2.toInt = s.1.toInt * s.2.toInt := by
      by_cases h0 : s.2.toInt = 0
      · rw [h0]; simp
      · have h1 : s.1.toInt * 1 ≤ s.1.toInt * s.2.toInt :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
    refine ⟨by rw [hu, he], by rw [hu]; exact Int.le_refl _, fun h => absurd h hn⟩

open Vellvm.Semantics.Operations.Gep (gep_steps gep_flags_violated gep_offset eval_gep gep_index_bits) in
/-- **`nuw` with a negative index over a positive stride, from inside an allocation**: poison on
both sides, when the signed partial offsets stay within the block (`hpart`) and LLVM2Lean's block
does not wrap the address space (`hfit`, which `Mem.Wf.fits` gives). The unsigned reading of the
negative index adds `2^64` to the offset: Vellvm's `gep_nuw_ok` and LLVM2Lean's `addrOk` both see
the address wrap, whatever LLVM2Lean's block address is. -/
theorem gep_nuw_neg_in_object_poison (o : FVM.Orc) (st : StG Mem) (fl : GepFlags)
    (hnuw : fl.nuw = true) (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (addr : Z) (pr : Option (List N))
    (b : LLVM2Lean.IR.BlockId) (base : Z) (hb0 : b ≠ 0)
    (k : LLVM2Lean.IR.BlockMeta) (hk : st.mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hfit : k.addr.toNat + k.size < 2 ^ 64)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt ≤ k.size)
    (vs : List dvalue) (is : List ((w : Nat) × PVal w)) (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is)
    (hok : GepOk dt vs) (steps : List (Z × Z)) (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hpart : ∀ j ≤ steps.length,
      0 ≤ addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ∧
      addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ≤ k.size)
    (hneg : ∃ s ∈ steps, s.1.toInt < 0 ∧ 1 ≤ s.2.toInt) :
    eval_gep (vflags fl) dt (vptr (addr, pr)) vs = .raise_ret (.DVALUE_Base .DVALUE_Poison) ∧
      runMG o (LLVM2Lean.IR.gep fl t (.val (blockPtr b addr base)) is) st = .ok .poison := by
  obtain ⟨hty, hlo⟩ := hlay
  have hsteps0 := hsteps
  obtain ⟨v, vs', rfl, hv, hpath⟩ := hok
  cases hidx with
  | cons hx hrs =>
  rename_i i0 is'
  rcases hv with ⟨sz, i, rfl⟩ | rfl
  rotate_left
  · rw [steps_poison] at hsteps; cases hsteps
  cases hx
  obtain ⟨k0, hk0, hkv⟩ := gep_index_int sz i
  rw [steps_int dt sz i vs' k0 hk0] at hsteps
  rcases hbr : idxBits is' with _ | bits'
  · rw [walk_poison dt vs' hpath is' hrs hbr] at hsteps; cases hsteps
  obtain ⟨steps', h1, h2, h3, h4, h5, h6⟩ := walk_terms dt vs' hpath t is' bits' hty hlo hrs hbr
  rw [h1] at hsteps
  have hst : steps = (k0, Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)) :: steps' := by
    cases hsteps; rfl
  subst hst
  have hn := layoutOk_node dt hlo
  simp only [nodeOk, hty, Bool.and_eq_true, beq_iff_eq] at hn
  have hal : (Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)).toInt = t.allocSize := by
    rw [Equiv.Bridge.Num.Z_of_N_toInt, hn.1]
  have hkr := idx64_range (Equiv.Bridge.Int.toBV sz i)
  generalize hsdef : (k0, Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)) :: steps' = steps at hpart hneg hsteps0
  generalize hbdef : LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i) :: bits' = bits
  have hb : idxBits (⟨sz.toNat, .val (Equiv.Bridge.Int.toBV sz i)⟩ :: is') = some bits := by
    rw [idxBits_val, hbr, ← hbdef]; rfl
  have hS4 : ∀ s ∈ steps, -2^63 ≤ s.1.toInt := by
    intro s hs
    rw [← hsdef, List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [hkv]; exact hkr.1
    · exact h4 s hs
  have hS6 : ∀ s ∈ steps, 0 ≤ s.2.toInt := by
    intro s hs
    rw [← hsdef, List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [hal]; omega
    · exact (h6 s hs).1
  have hts : termsE t (bits.map (·.1)) = .ok (steps.map tterm) := by
    subst hbdef hsdef; simp only [List.map_cons, termsE, h2, tterm, hkv, hal]; rfl
  have hus : termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok (steps.map uterm) := by
    have hm : (LLVM2Lean.IR.idx64 (Equiv.Bridge.Int.toBV sz i)).1 % 2 ^ 64 =
        (if k0.toInt < 0 then k0.toInt % 2 ^ 64 else k0.toInt) := by
      rw [← hkv]; split
      · rfl
      · exact Int.emod_eq_of_lt (by omega) (by omega)
    subst hbdef hsdef; simp only [List.map_cons, termsE, h3, uterm, hm, hal]; rfl
  -- each signed term is within `[-size, size]`
  have hp' : ∀ j ≤ steps.length, 0 ≤ addr.toInt - base.toInt + vsum (steps.take j) ∧
      addr.toInt - base.toInt + vsum (steps.take j) ≤ k.size := by
    intro j hj; have := hpart j hj; rw [gep_offset_toInt] at this; exact this
  have htermB : ∀ s ∈ steps, -(k.size : Int) ≤ tterm s ∧ tterm s ≤ k.size := by
    have := take_sum_bound (steps.map tterm) (base.toInt - addr.toInt) (k.size - (addr.toInt - base.toInt))
      (fun j hj => by rw [tterm_take_sum]; have := hp' j (by simpa using hj); constructor <;> omega)
    intro s hs; have := this (tterm s) (List.mem_map_of_mem hs); constructor <;> omega
  have hcmp : ∀ s ∈ steps, uterm s = (s.1.toInt % 2^64) * s.2.toInt ∧ tterm s ≤ uterm s ∧
      (s.1.toInt < 0 → 1 ≤ s.2.toInt → tterm s + 2^64 ≤ uterm s) := fun s hs =>
    uterm_cmp s (hS4 s hs) (hS6 s hs) (by have := htermB s hs; omega)
  obtain ⟨s, hs, hs1, hs2⟩ := hneg
  constructor
  · -- Vellvm
    apply eval_gep_viol _ _ _ _ _ hsteps0
    have ham : addr % Z.pow 2 gep_index_bits = addr := by
      apply Equiv.Bridge.Num.Z_toInt_inj
      have e : addr % Z.pow 2 gep_index_bits = Z.modulo addr (Z.pow 2 gep_index_bits) := rfl
      rw [e, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [pow64_toInt']; omega), pow64_toInt']
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hw := nuw_ok_wrap steps addr 0
      (fun s hs => by have := hcmp s hs; simp only [tterm] at this; omega)
      ⟨s, hs, by have := hcmp s hs; simp only [tterm] at this; have := this.2.2 hs1 hs2; omega⟩
      (fun j hj => by have := hp' j hj; have hz : (0 : Z).toInt = 0 := rfl; rw [hz]; omega)
    simp only [gep_flags_violated, vflags, ham, hnuw, hw, Bool.not_false,
      Bool.and_true, Bool.true_or, Bool.or_true]
  · -- LLVM2Lean
    have hoffN : ((BitVec.ofInt 64 (addr.toInt - base.toInt)).toNat : Int) = addr.toInt - base.toInt := by
      rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
      have h64 : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := rfl
      rw [h64]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have hnz : (bits.map (·.1)).all (· == 0) = false := by
      cases hall : (bits.map (·.1)).all (· == 0)
      · rfl
      · exfalso
        rw [← hbdef] at hall
        simp only [List.all_eq_true, beq_iff_eq, List.map_cons, List.mem_cons, forall_eq_or_imp] at hall
        rw [← hsdef, List.mem_cons] at hs
        have hpos : s.1.toInt * s.2.toInt ≠ 0 := by
          have : s.1.toInt * s.2.toInt ≤ s.1.toInt * 1 :=
            Int.mul_le_mul_of_nonpos_left (by omega) hs2
          omega
        rcases hs with rfl | hs
        · apply hpos; simp only; rw [hkv, hall.1, Int.zero_mul]
        · exact hpos (h5 hall.2 _ hs)
    obtain ⟨j, hj1, hj, hsum⟩ := wrap_prefix steps (fun s hs => (hcmp s hs).2.1)
      ⟨s, hs, (hcmp s hs).2.2 hs1 hs2⟩
    refine gep_nuw_wrapL o st fl hnuw t b _ hb0 k hk hfit (by omega) _ bits _ _ hb hts hus hnz
      ⟨_, take_sum_mem_partialSums _ j hj1 (by simpa using hj), ?_⟩
    rw [hoffN]
    have := hp' j hj
    rw [← tterm_take_sum] at this
    omega

open Vellvm.Semantics.Operations.Gep (gep_steps gep_offset eval_gep) in
/-- **A flagged `getelementptr` that stays inside its allocation, with no index condition**:
`gep_flags_in_object` with its `nuw` index condition `hnuwIdx` replaced by `hfit`, that
LLVM2Lean's block does not wrap the address space (`Mem.Wf.fits` gives it for a well-formed
memory). Under `nuw`, a negative index at a positive stride is poison on both sides
(`gep_nuw_neg_in_object_poison`); every other case is `gep_flags_in_object_core`. -/
theorem gep_flags_in_object_fit (o : FVM.Orc) (st : StG Mem) (ι : PtrMap) (fl : GepFlags)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (addr : Z) (aid : N)
    (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : ι.blockOf aid = some (b, base)) (hb0 : b ≠ 0)
    (k : LLVM2Lean.IR.BlockMeta) (hk : st.mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hfit : k.addr.toNat + k.size < 2 ^ 64)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt ≤ k.size)
    (vs : List dvalue) (is : List ((w : Nat) × PVal w)) (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is)
    (hok : GepOk dt vs) (steps : List (Z × Z)) (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hpart : ∀ j ≤ steps.length,
      0 ≤ addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ∧
      addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ≤ k.size) :
    ResultRel.Strict ι ptrT (eval_gep (vflags fl) dt (vptr (addr, some [aid])) vs)
      ((runMG o (LLVM2Lean.IR.gep fl t (.val (blockPtr b addr base)) is) st).map .ptr) := by
  by_cases hneg : fl.nuw = true ∧ ∃ s ∈ steps, s.1.toInt < 0 ∧ 1 ≤ s.2.toInt
  · obtain ⟨hn, hex⟩ := hneg
    obtain ⟨hV, hL⟩ := gep_nuw_neg_in_object_poison o st fl hn dt t hlay addr (some [aid]) b base hb0
      k hk hbase hfit hoff vs is hidx hok steps hsteps hpart hex
    rw [hV, hL]
    exact .val _ _ (.poison ptrT (.ptr 0) rfl)
  · refine gep_flags_in_object_core o st ι fl dt t hlay addr aid b base hι hb0 k hk hbase hoff vs is
      hidx hok steps hsteps hpart (fun hn s hs => ?_)
    by_cases h1 : 0 ≤ s.1.toInt
    · exact .inl h1
    · refine .inr (Int.not_lt.mp fun h2 => hneg ⟨hn, s, hs, by omega, by omega⟩)

open Vellvm.Semantics.Operations.Gep (gep_steps gep_offset eval_gep) in
/-- `gep_flags_in_object_fit` on a well-formed LLVM2Lean memory: `hfit` is `Mem.Wf.fits`. -/
theorem gep_flags_in_object_wf (o : FVM.Orc) (st : StG Mem) (ι : PtrMap) (hw : st.mem.Wf)
    (fl : GepFlags) (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (addr : Z) (aid : N)
    (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : ι.blockOf aid = some (b, base)) (hb0 : b ≠ 0)
    (k : LLVM2Lean.IR.BlockMeta) (hk : st.mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt ≤ k.size)
    (vs : List dvalue) (is : List ((w : Nat) × PVal w)) (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is)
    (hok : GepOk dt vs) (steps : List (Z × Z)) (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hpart : ∀ j ≤ steps.length,
      0 ≤ addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ∧
      addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ≤ k.size) :
    ResultRel.Strict ι ptrT (eval_gep (vflags fl) dt (vptr (addr, some [aid])) vs)
      ((runMG o (LLVM2Lean.IR.gep fl t (.val (blockPtr b addr base)) is) st).map .ptr) :=
  gep_flags_in_object_fit o st ι fl dt t hlay addr aid b base hι hb0 k hk hbase
    (LLVM2Lean.IR.Mem.Wf.fits hw hk) hoff vs is hidx hok steps hsteps hpart

open Vellvm.Semantics.Operations.Gep (gep_steps gep_offset eval_gep) in
/-- `gep_flags_in_object_wf` under `MemRel`: `b ≠ 0` is `MemRel.inj`'s (`MemRel` does not give
`Mem.Wf`, which stays a premise). -/
theorem gep_flags_in_object_wf_memRel (o : FVM.Orc) (st : StG Mem) (μ : MemMap) (s : VState)
    (hm : MemRel μ s st.mem) (hw : st.mem.Wf) (fl : GepFlags)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (addr : Z) (aid : N)
    (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (k : LLVM2Lean.IR.BlockMeta) (hk : st.mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt ≤ k.size)
    (vs : List dvalue) (is : List ((w : Nat) × PVal w)) (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is)
    (hok : GepOk dt vs) (steps : List (Z × Z)) (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hpart : ∀ j ≤ steps.length,
      0 ≤ addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ∧
      addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ≤ k.size) :
    ResultRel.Strict μ.ι ptrT (eval_gep (vflags fl) dt (vptr (addr, some [aid])) vs)
      ((runMG o (LLVM2Lean.IR.gep fl t (.val (blockPtr b addr base)) is) st).map .ptr) :=
  gep_flags_in_object_wf o st μ.ι hw fl dt t hlay addr aid b base hι (hm.inj.1 aid b base hι) k hk
    hbase hoff vs is hidx hok steps hsteps hpart

omit [LLVM2Lean.IR.Who] in
/-- `hfit` of `gep_flags_in_object_fit` from F6's address invariant (`Bridge.AddrAgree`, which
`Whole.RelF6.AddrAgree` re-exports): the block sits at Vellvm's base, which `hbase` keeps below
`2^63` with the block. -/
theorem gep_hfit_of_addrAgree (ι : PtrMap) (m : Mem) (hA : AddrAgree ι m) (aid : N)
    (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : ι.blockOf aid = some (b, base))
    (k : LLVM2Lean.IR.BlockMeta) (hk : m.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63) :
    k.addr.toNat + k.size < 2 ^ 64 := by
  rw [hA aid b base k hι hk, BitVec.toNat_ofInt]
  have h64 : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := rfl
  rw [h64, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

open Vellvm.Semantics.Operations.Gep (gep_steps gep_offset eval_gep) in
/-- `gep_flags_in_object_fit` under `MemRel` and F6's `AddrAgree` (in place of `Mem.Wf`): `hb0` is
`MemRel.inj`'s, `hfit` is `gep_hfit_of_addrAgree`'s. -/
theorem gep_flags_in_object_fit_addrAgree (o : FVM.Orc) (st : StG Mem) (μ : MemMap) (s : VState)
    (hm : MemRel μ s st.mem) (hA : AddrAgree μ.ι st.mem) (fl : GepFlags)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (addr : Z) (aid : N)
    (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (k : LLVM2Lean.IR.BlockMeta) (hk : st.mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt ≤ k.size)
    (vs : List dvalue) (is : List ((w : Nat) × PVal w)) (hidx : LLVM2Lean.IR.ListRel GepIdxRel vs is)
    (hok : GepOk dt vs) (steps : List (Z × Z)) (hsteps : gep_steps dt vs = .raise_ret (some steps))
    (hpart : ∀ j ≤ steps.length,
      0 ≤ addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ∧
      addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ≤ k.size) :
    ResultRel.Strict μ.ι ptrT (eval_gep (vflags fl) dt (vptr (addr, some [aid])) vs)
      ((runMG o (LLVM2Lean.IR.gep fl t (.val (blockPtr b addr base)) is) st).map .ptr) :=
  gep_flags_in_object_fit o st μ.ι fl dt t hlay addr aid b base hι (hm.inj.1 aid b base hι) k hk
    hbase (gep_hfit_of_addrAgree μ.ι st.mem hA aid b base hι k hk hbase) hoff vs is hidx hok steps
    hsteps hpart

/-! Each side condition of `gep_flags_in_object` is needed.
`hb0`: with `ι` sending allocation 1 at base 8 to the null block (no `MemRel` allows it), an
`inbounds` step of `[0 x i32]` (stride 0) stays at Vellvm's address 8, while LLVM2Lean's null
block makes a nonzero index poison: the results are not related. `hnuwIdx`: `nuw` with index -1
over `i8` (stride 1), from offset 4 of an 8-byte block at address 16 (Vellvm's address 20). Both
sides give poison here (the unsigned offset wraps past 2^64 at that address); the lemma does not
cover it because LLVM2Lean decides it from `blockAddr?`, which `gep_flags_in_object` does not
relate. `gep_flags_in_object_fit` covers it, with `hfit` (16 + 8 < 2^64) in place of `hnuwIdx`.

`hfit` of `gep_flags_in_object_fit` is needed too: the same
block moved to address `2^64 - 4` (`gepExMemTop`, which no well-formed memory has: `Mem.Wf.fits`)
keeps every other premise, but LLVM2Lean's `nuw` step from offset 4 lands on address `2^64 - 1`
without wrapping and gives the pointer at offset 3, while Vellvm's (at address 20, as before) is
poison. -/

private def gepEx64 (n : Int) : dvalue :=
  .DVALUE_Base (.DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt n)))
private def gepExPoisL : Except Outcome PPtr → Bool | .ok .poison => true | _ => false
private def gepExPoisV : EOU dvalue → Bool
  | .raise_ret (.DVALUE_Base .DVALUE_Poison) => true | _ => false
private def gepExPtrV (a : Int) : EOU dvalue → Bool
  | .raise_ret (.DVALUE_Base (.DVALUE_Pointer (x, some [n]))) => x.toInt == a && n == N.ofNat 1
  | _ => false
/-- An 8-byte global at address 16, block 1. -/
private def gepExMem : Mem :=
  match Mem.empty.allocGlobal 8 8 false 0 with | .ok (_, m) => m | .error _ => Mem.empty

/-- `hb0`: Vellvm moves (stride 0) to a pointer, ... -/
example : gepExPtrV 8 (eval_gep (vflags {inbounds := true})
    (.DTYPE_Array false (N.ofNat 0) (.DTYPE_Base (.DTYPE_I 32))) (vptr (Z.ofInt 8, some [N.ofNat 1]))
    [gepEx64 1]) = true := by decide +kernel
/-- ... LLVM2Lean, from block 0, gives poison. -/
example : gepExPoisL (haveI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    runMG FVM.Orc.zero (LLVM2Lean.IR.gep {inbounds := true} (.arr 0 (.int 32)) (.val ⟨0, 0, []⟩)
      [⟨64, .val 1⟩]) ({mem := Mem.empty} : StG Mem)) = true := by decide +kernel
/-- `hnuwIdx`: Vellvm's `nuw` step by -1 over `i8` at address 20 is poison, ... -/
example : gepExPoisV (eval_gep (vflags {nuw := true}) (.DTYPE_Base (.DTYPE_I 8))
    (vptr (Z.ofInt 20, some [N.ofNat 1])) [gepEx64 (-1)]) = true := by decide +kernel
/-- ... and so is LLVM2Lean's from offset 4 of the block at address 16. -/
example : gepExPoisL (haveI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    runMG FVM.Orc.zero (LLVM2Lean.IR.gep {nuw := true} (.int 8) (.val ⟨1, 4, []⟩)
      [⟨64, .val (-1)⟩]) ({mem := gepExMem} : StG Mem)) = true := by decide +kernel
example : ((gepExMem.meta? 1).map fun k => (k.size, k.addr.toNat)) = some (8, 16) := by
  decide +kernel
/-- `hfit` holds for `gepExMem`'s block: `gep_flags_in_object_fit` covers the instance above. -/
example : ((gepExMem.meta? 1).map fun k => decide (k.addr.toNat + k.size < 2 ^ 64)) = some true := by
  decide +kernel

/-- `gepExMem` with block 1 moved to address `2^64 - 4`: `hfit` fails there. -/
private def gepExMemTop : Mem :=
  {gepExMem with blocks := gepExMem.blocks.modify 1 fun k => {k with addr := BitVec.ofNat 64 (2 ^ 64 - 4)}}
private def gepExValL (off : Int) : Except Outcome PPtr → Bool
  | .ok (.val p) => p.blk == 1 && p.off.toInt == off | _ => false
example : ((gepExMemTop.meta? 1).map fun k => (k.size, k.addr.toNat)) = some (8, 2 ^ 64 - 4) := by
  decide +kernel
example : ((gepExMemTop.meta? 1).map fun k => decide (k.addr.toNat + k.size < 2 ^ 64)) = some false := by
  decide +kernel
/-- Without `hfit`: LLVM2Lean's `nuw` step by -1 from offset 4 is the pointer at offset 3 (Vellvm's
is poison, above). -/
example : gepExValL 3 (haveI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    runMG FVM.Orc.zero (LLVM2Lean.IR.gep {nuw := true} (.int 8) (.val ⟨1, 4, []⟩)
      [⟨64, .val (-1)⟩]) ({mem := gepExMemTop} : StG Mem)) = true := by decide +kernel

/-- `<4 x i8>` is in `LayoutAgree`'s scope; `<4 x i1>` is not. -/
example : layoutOk? (.DTYPE_Array true 4 (.DTYPE_Base (.DTYPE_I 8))) = true := by decide +kernel
example : layoutOk? (.DTYPE_Array true 4 (.DTYPE_Base (.DTYPE_I 1))) = false := by decide +kernel

end Gep

end Equiv.Ops
