import Equiv.Whole.F6Mutations

namespace Equiv.Whole.AASink
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-!
# The address-reading sink over a set of allocations

`BadAddrObs S F x` says that the head of Vellvm's position `x` reads the numeric address of an
allocation in the set `S`. `S` is a parameter. Two instances are intended:

- `UnnamedAid q x.st`. Then `BadAddrObs` contains `F6.BadUnnamedObs` (`badUnnamedObs_addrObs`); the
  only new arm is `BadAddrObsFree`.
- The relocated allocations of the AddrAdmissible variant (`NoRelocObs`): the heap
  blocks that Vellvm places at an address that LLVM2Lean does not use. `Mis16Aid` is a generic,
  log-based candidate: the allocations whose logged base is not a multiple of 16.

The four arms are the operations whose Vellvm result depends on an allocation's base address
rather than on its block and offset:

1. `BadAddrObsHead`: `ptrtoint`, or a pointer `icmp` against a non-null operand (A1), except an
   `icmp` of an operand with itself (`HeadICmpSelf`). Every value
   computed from the result (arithmetic, `inttoptr`, the poison of `lshr exact`/`udiv exact`/`nuw`/
   `nsw` on it) is downstream of this read, so it needs no arm of its own.
2. `BadAddrObsLoad`: a non-`ptr` load over a `BYTE_Pointer` byte (A2): the loaded bytes are
   the address.
3. `BadAddrObsPuts`: `puts` printing a `BYTE_Pointer` byte (A3).
4. `BadAddrObsFree`: `free` of a pointer with provenance in `S` whose Vellvm address is not a
   logged base of that allocation (the wider form of A4, D-0043). It contains the address-`0`
   case `BadAddrObsFree0` (Vellvm does nothing; at another base the pointer is not null) whenever
   the logged bases are nonzero (`badAddrObsFree_of_free0`), as `VAddrBound` gives.

Arms 1 to 3 are `F6.BadUnnamedObs`'s three arms word for word, with `UnnamedAid q x.st aid`
replaced by `S aid` and arm 1 restricted to heads that are not `icmp x, x`. There is no
`getelementptr` arm. A flagged (`inbounds`/`nusw`/`nuw`) `gep` that leaves its object is
`RunHypF3.GepExcused` (via `RunHypF3.gepInObject`), excluded by `¬ Bad6`;
an `inbounds` `gep` on a pointer without provenance is `NoInboundsWild`. An in-object flagged `gep`
does not read the base on either side: LLVM2Lean returns once the offsets stay in `[0, size]` of
the block (`IR/Sem/Gep.lean`, before `blockAddr?`), and Vellvm's wrap checks hold at any base with
`0 < base` and `base + size < 2^63` (`VAddrBound`, `hM.vab.base` in `Sim/GepF6.lean`). The poison of
`nuw`/`nusw` on an absolute address that wraps is therefore excluded by these premises, not by the
base being irrelevant in general.

The free arm holds vacuously in its third conjunct when `x.log aid = none`: a `free` of an
unlogged allocation of `S` counts as a sink. That is conservative.
-/

/-- **The head of `x` is an `icmp` of an operand with itself** (`icmp p, %h, %h`): the two operands
are the same expression (the same SSA value, global or constant). Its result is the same at every
placement of the operand's block (`icmp` of a value with itself), so it reads no address. -/
def HeadICmpSelf (x : VPos) : Prop :=
  ∃ (iid : instr_id) (ss : Bool) (cmp : icmp) (t : dtyp) (e : exp dtyp)
      (md : List (metadata dtyp)) (cc : code dtyp),
    x.top.code = ((iid, INSTR_Op (OP_ICmp ss cmp t e e)), md) :: cc

/-- **A head that is not an `icmp x, x`**: an instruction other than an `icmp` of an expression with
itself. -/
theorem not_headICmpSelf_of_code {x : VPos} {i : VInstrT} {c : code dtyp} (hc : x.top.code = i :: c)
    (hi : ∀ (iid : instr_id) (ss : Bool) (cmp : icmp) (t : dtyp) (e : exp dtyp)
        (md : List (metadata dtyp)), i ≠ ((iid, INSTR_Op (OP_ICmp ss cmp t e e)), md)) :
    ¬ HeadICmpSelf x := by
  rintro ⟨iid, ss, cmp, t, e, md, cc, h⟩
  rw [hc] at h
  exact hi iid ss cmp t e md (List.cons.inj h).1

/-- **An `icmp a, b` head with `a ≠ b` is not an `icmp x, x`.** -/
theorem not_headICmpSelf_icmp {x : VPos} {iid : instr_id} {ss : Bool} {cmp : icmp} {t : dtyp}
    {a b : exp dtyp} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Op (OP_ICmp ss cmp t a b)), md) :: c) (hab : a ≠ b) :
    ¬ HeadICmpSelf x :=
  not_headICmpSelf_of_code hc fun _ _ _ _ _ _ h => by
    simp only [Prod.mk.injEq, instr.INSTR_Op.injEq, exp.OP_ICmp.injEq] at h
    exact hab (h.1.2.2.2.2.1.trans h.1.2.2.2.2.2.symm)

/-- **Arm 1: `ptrtoint` or pointer `icmp`** at the head of `x` reads the address of an allocation
in `S` (`F6.BadUnnamedObs`'s first arm, over `S`), except an `icmp` of an operand with itself
(`HeadICmpSelf`; `RelF6.ReadersAA.icmpPtr_step_self` is the matching step). An `icmp` against `null`
is not exempt: a flagless `gep` can take a relocated pointer to a Vellvm address whose LLVM2Lean
counterpart is `0` (`icmp_null_wrap`). -/
def BadAddrObsHead (S : N → Prop) (F : FTab) (x : VPos) : Prop :=
  ∃ (o : dtyp × exp dtyp) (v : dvalue) (c : Z) (aid : N), o ∈ headAddrObs x ∧
    EvalTo F (some o.1) o.2 x.st v ∧ ptrOf v = some (c, aid) ∧ S aid ∧ ¬ HeadICmpSelf x

/-- **Arm 2: a non-`ptr` load of a pointer byte** into an allocation of `S` (`F6.BadUnnamedObs`'s
second arm, over `S`). -/
def BadAddrObsLoad (S : N → Prop) (F : FTab) (x : VPos) : Prop :=
  ∃ (t : dtyp) (k : N) (du : dtyp) (e : exp dtyp) (v : dvalue) (a : Z) (j : Nat) (mb : dvalue_bv 8)
      (aid' : Option N) (pp : ptr) (idx : N) (c : Z) (aid : N),
    headAccess x = some (t, k, du, e) ∧ (∃ id anns md cc, x.top.code =
      ((IId id, INSTR_Load t (du, e) anns), md) :: cc) ∧ t ≠ DTYPE_Base DTYPE_Pointer ∧
    EvalTo F (some du) e x.st v ∧ (∃ b, v = DVALUE_Base (DVALUE_Pointer b) ∧ b.1 = a) ∧
    j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∧
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + j)) = some (mb, aid') ∧
    mb = BYTE_Pointer pp idx ∧ ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aid) ∧ S aid

/-- **Arm 3: `puts` prints a pointer byte** into an allocation of `S` (`F6.BadUnnamedPuts`, over
`S`). -/
def BadAddrObsPuts (S : N → Prop) (F : FTab) (x : VPos) : Prop :=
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
    ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aid) ∧ S aid

/-- **`free` at Vellvm address `0`** of a pointer with the provenance of an allocation of `S`
(D-0043, `FreeZeroAddrF6`). Vellvm's `free` of address `0` does nothing; LLVM2Lean's address of the
same pointer is the block's base plus the offset, which is not `0` once the block is placed
elsewhere. This is the case the proof needs; arm 4 is the wider `BadAddrObsFree`. -/
def BadAddrObsFree0 (S : N → Prop) (F : FTab) (x : VPos) : Prop :=
  ∃ (t : dtyp) (e : exp dtyp) (a : ptr) (aid : N),
    GlueF4.headFree x = some (t, e) ∧ EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer a)) ∧
    a.1.toInt = 0 ∧ ptrOf (DVALUE_Base (DVALUE_Pointer a)) = some (a.1, aid) ∧ S aid

/-- **Arm 4: `free` off the block base** of a pointer with the provenance of an allocation of `S`
(root's wider form of A4): the freed Vellvm address is not a logged base of that allocation.
Whether such a `free` is a no-op (address `0`), refused, or resolved depends on the address, so
it reads it. -/
def BadAddrObsFree (S : N → Prop) (F : FTab) (x : VPos) : Prop :=
  ∃ (t : dtyp) (e : exp dtyp) (a : ptr) (aid : N),
    GlueF4.headFree x = some (t, e) ∧ EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer a)) ∧
    (∀ le : LogE, x.log aid = some le → a.1 ≠ le.base) ∧
    ptrOf (DVALUE_Base (DVALUE_Pointer a)) = some (a.1, aid) ∧ S aid

/-- **The wider free arm contains the address-`0` one** when the logged bases of `S` are nonzero
(on a reached position, `VAddrBound`'s `base > 0`). -/
theorem badAddrObsFree_of_free0 {S : N → Prop} {F : FTab} {x : VPos}
    (hpos : ∀ aid (le : LogE), S aid → x.log aid = some le → le.base.toInt ≠ 0)
    (h : BadAddrObsFree0 S F x) : BadAddrObsFree S F x := by
  obtain ⟨t, e, a, aid, h1, h2, h3, h4, h5⟩ := h
  refine ⟨t, e, a, aid, h1, h2, fun le hl heq => hpos aid le h5 hl ?_, h4, h5⟩
  rw [← heq]; exact h3

/-- **The address-reading sink over `S`**: the head of `x` reads the numeric address of an
allocation in `S` (module docstring). -/
def BadAddrObs (S : N → Prop) (F : FTab) (x : VPos) : Prop :=
  BadAddrObsHead S F x ∨ BadAddrObsLoad S F x ∨ BadAddrObsPuts S F x ∨ BadAddrObsFree S F x

/-- **No reached position reads the address of an allocation in `S`.** `S` may depend on the
position (`S F x`), so that a log- or state-defined set such as `Mis16Aid` can be used. -/
def NoAddrObs (p : Equiv.Fragment.Prog) (S : FTab → VPos → N → Prop) : Prop :=
  ∀ F x, Reach6 p F x → ¬ BadAddrObs (S F x) F x

/-- **A candidate `S`: the allocations whose logged base is not a multiple of 16.** On Vellvm's
run a `malloc` block is logged at its base with `mallocAlign = 8`; LLVM2Lean places every heap
block 16-aligned (`mallocAlignL`), so a heap block outside this set is one whose Vellvm base
LLVM2Lean can use. The set also contains the `alloca`s at an 8-mod-16 base; the relocated
set is a subset (`noAddrObs_mono`). -/
def Mis16Aid (x : VPos) (aid : N) : Prop :=
  ∃ le : LogE, x.log aid = some le ∧ ¬ (16 : Int) ∣ le.base.toInt

/-! ## Basic lemmas -/

theorem badAddrObs_mono {S S' : N → Prop} (hS : ∀ aid, S aid → S' aid) {F : FTab} {x : VPos}
    (h : BadAddrObs S F x) : BadAddrObs S' F x := by
  rcases h with ⟨o, v, c, aid, h1, h2, h3, h4⟩ |
    ⟨t, k, du, e, v, a, j, mb, aid', pp, idx, c, aid, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ |
    ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, sp, k, aid', pp, idx, c, aid, h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨t, e, a, aid, h1, h2, h3, h4, h5⟩
  · exact .inl ⟨o, v, c, aid, h1, h2, h3, hS _ h4.1, h4.2⟩
  · exact .inr (.inl ⟨t, k, du, e, v, a, j, mb, aid', pp, idx, c, aid, h1, h2, h3, h4, h5, h6, h7, h8, h9, hS _ h10⟩)
  · exact .inr (.inr (.inl ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, sp, k, aid', pp, idx, c, aid,
      h1, h2, h3, h4, h5, h6, h7, hS _ h8⟩))
  · exact .inr (.inr (.inr ⟨t, e, a, aid, h1, h2, h3, h4, hS _ h5⟩))

/-- **A smaller set has fewer sinks**: `NoAddrObs` at `S'` gives it at any `S ⊆ S'`. -/
theorem noAddrObs_mono {p : Equiv.Fragment.Prog} {S S' : FTab → VPos → N → Prop}
    (hS : ∀ F x aid, S F x aid → S' F x aid) (h : NoAddrObs p S') : NoAddrObs p S :=
  fun F x hR hB => h F x hR (badAddrObs_mono (hS F x) hB)

/-- **`BadUnnamedObs` is the sink at `UnnamedAid`, outside `icmp x, x`**: its three arms are
`BadAddrObs`'s first three at `S = UnnamedAid q x.st`, except that `BadAddrObsHead` exempts an
`icmp` of an operand with itself. Clause 4 keeps that case: LLVM2Lean's `ptrIcmp` refuses any
`icmp` on an `unnamed_addr` address, `x, x` included. -/
theorem badUnnamedObs_addrObs {q : mcfg dtyp} {F : FTab} {x : VPos} (h : BadUnnamedObs q F x) :
    BadAddrObs (UnnamedAid q x.st) F x ∨ HeadICmpSelf x := by
  by_cases hs : HeadICmpSelf x
  · exact .inr hs
  rcases h with ⟨o, v, c, aid, h1, h2, h3, h4⟩ | h | h
  · exact .inl (.inl ⟨o, v, c, aid, h1, h2, h3, h4, hs⟩)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))

/-- **`NoAddrObs` at `UnnamedAid` gives clause 4, `NoUnnamedAddrObs`**, given clause 4 at the
reached `icmp x, x` heads. -/
theorem noUnnamedAddrObs_of_noAddrObs {p : Equiv.Fragment.Prog}
    (h : NoAddrObs p (fun _ x => UnnamedAid (lower p) x.st))
    (hs : ∀ F x, Reach6 p F x → HeadICmpSelf x → ¬ BadUnnamedObs (lower p) F x) :
    NoUnnamedAddrObs p :=
  fun F x hR hB => (badUnnamedObs_addrObs hB).elim (h F x hR) (fun hx => hs F x hR hx hB)

/-- **An `icmp x, x` head is not the sink**, at every `S`: the head arm exempts it, and the other
three arms need a `load`, a call of `puts` or a `free` at the head. -/
theorem not_badAddrObs_of_icmpSelf {S : N → Prop} {F : FTab} {x : VPos} (hs : HeadICmpSelf x) :
    ¬ BadAddrObs S F x := by
  obtain ⟨iid, ss, cmp, t, e, md, cc, hc⟩ := hs
  rintro (⟨_, _, _, _, _, _, _, _, hn⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, ⟨_, _, _, _, hh⟩, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩ | ⟨_, _, _, _, hh, -⟩)
  · exact hn ⟨iid, ss, cmp, t, e, md, cc, hc⟩
  · rw [hc] at hh; cases hh
  · rw [hc] at hh; cases hh
  · simp [GlueF4.headFree, hc] at hh

/-- **Vellvm's pointer bytes avoid `S`** at `s`: no `BYTE_Pointer` byte of Vellvm's memory points
into an allocation of `S` (`F6MemTyping.PtrBytesAvoid`, over `S`). -/
def PtrBytesAvoidS (S : N → Prop) (s : FusedS) : Prop :=
  ∀ (a : Z) (pp : ptr) (idx : N) (aid' : Option N) (c : Z) (aid : N),
    read_byte_raw_mem (vmem s.1) a = some (BYTE_Pointer pp idx, aid') →
    ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aid) → ¬ S aid

/-- **The load and puts arms are impossible when the pointer bytes avoid `S`**: the sink is then
a `ptrtoint`/`icmp` or a `free` off the block base, two syntactic heads. -/
theorem badAddrObs_head_free_of_avoid {S : N → Prop} {F : FTab} {x : VPos}
    (h : PtrBytesAvoidS S x.st) (hB : BadAddrObs S F x) :
    BadAddrObsHead S F x ∨ BadAddrObsFree S F x := by
  rcases hB with hB | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hr, hmb, hp, hS⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hr, hp, hS⟩ | hB
  · exact .inl hB
  · subst hmb; exact absurd hS (h _ _ _ _ _ _ hr hp)
  · exact absurd hS (h _ _ _ _ _ _ hr hp)
  · exact .inr hB

/-- **`NoAddrObs` from its two syntactic arms** when, at every reached position, Vellvm's pointer
bytes avoid `S`. -/
theorem noAddrObs_of_avoid {p : Equiv.Fragment.Prog} {S : FTab → VPos → N → Prop}
    (hA : ∀ F x, Reach6 p F x → PtrBytesAvoidS (S F x) x.st)
    (hH : ∀ F x, Reach6 p F x → ¬ BadAddrObsHead (S F x) F x)
    (hF : ∀ F x, Reach6 p F x → ¬ BadAddrObsFree (S F x) F x) : NoAddrObs p S :=
  fun F x hR hB => (badAddrObs_head_free_of_avoid (hA F x hR) hB).elim (hH F x hR) (hF F x hR)

end Equiv.Whole.AASink
