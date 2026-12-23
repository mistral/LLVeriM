import Equiv.Sim.InstrF3Code
import Equiv.Sim.LocalsLive4
import Equiv.Whole.GlueF4
import Equiv.Ops.HeapCallClose

/-!
# F4's code step: `CodeSim4` and the library call sites

F4's blocks contain calls of `malloc`, `free` and `llvm.memcpy`/`memmove`/`memset`. On Vellvm's
side they are intrinsics run by the memory handler (`GlueF4.LibCallStep.intr`), so they are
in-block code steps like F3's instructions. `CodeSim4` is `InstrF3.CodeSim3` with two changes:

* **The callee is LLVM2Lean's own**. `CodeSim3`'s
  LLVM2Lean conjuncts hold for *every* `call : CallTarget → M Ret`, because an F3 instruction calls
  nothing. A `malloc`/`free` call runs `Code.decl d` through `call`, so that is false at F4. The ok
  and UB alternatives of `CodeSim4` quantify over the `call`s that agree with
  `Module.call {} m` on declarations (`DeclCallOk`); the block step uses `Module.call {} m` itself.
* **The excuse also covers `malloc` over the budget** (`ExcusedI4 = ExcusedI3 ∨ MallocBoundI`):
  `MallocBoundI` is `GlueF4.BadBoundMalloc` at the instruction (the same request, alignment
  `mallocAlign` and Vellvm address `nextAddr`), as `InstrF3.MemBoundFails` is `RunHypF3.BadBound`.
  `GlueF4.MallocBound` excludes it on a reachable position.

`codeSim4_of_codeSim3` lifts every F3 code step (`instr_sim3`, `prefix_sim3`). The call
site `memIntr_sim4` is in `MemIntrSim4Dispatch`; `mallocCall_sim4`/`freeCall_sim4` are in
`MallocSim4`/`FreeSim4` (proved), from `HeapSite.mallocSite_close`/`freeSite_close`
(`Ops/HeapCallClose.lean`); `memIntr_sim4` uses the `memsetSite_sim3` family. The malloc and free
premises are `instr_sim3`'s plus the site invariant `PlainActs` (`HeapCallClose`; `LiveMarks` is
not a premise), the call shape (`mallocCallOk`/`freeCallOk`), the declaration's attributes
(`hdecl`), the oracle condition of `LibOk` and, for `free`, the freed local's root
`FreeSim4.FreeRoot` (from `HeapRoots.RootsInv`, carried as `RelF4.RootsF4`;
`LocalsLive4.HeapPtr` carries no root).

**Changes for heap and global pointers in locals**:
`CodeOk4`'s locals conjunct is `LocalsLive4.LocalsLive4` (stack, heap or global pointers);
`CodeOk4`/`CodeSim4` take the global environment `genv`, and their Vellvm conjuncts assume
`globals st = genv` (the `@g` operand is read from it); `ExcusedI4` takes `genv` and adds
`LocalsLive4.ExcusedRest4`, the access excuses of an `@g` address. The call-site stubs take `genv`
and `LocalsLive4`. `load`/`store`/`gep` at F4 are in `InstrF4Mem`.

Duplication: the opens are `InstrF3`'s.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.LocalsLive4 (LocalsLive4 MetaKeep4)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open Equiv.Corr (instrMentionsD)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St instsB Who SemCfg CallTarget Term
  DeclId Ty FnAttrs)
open FVM (Orc blockStep)
set_option autoImplicit false

namespace Equiv.Sim.CodeSim4

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block
variable [Who]

/-- **A callee that runs declarations as LLVM2Lean's module does**: on
every `Code.decl` target, `call` is `Module.call {} m`. `Module.call {} m` itself satisfies it
(`declCallOk_self`). -/
def DeclCallOk (m : Module) (o : Orc) (call : CallTarget → M Ret) : Prop :=
  ∀ (d : DeclId) (vs : List Val) (tys : List Ty) (site : FnAttrs) (s : St),
    (call ⟨.decl d, vs, tys, site⟩).run o s = (Module.call {} m ⟨.decl d, vs, tys, site⟩ : M Ret).run o s

theorem declCallOk_self (m : Module) (o : Orc) : DeclCallOk m o (Module.call {} m) :=
  fun _ _ _ _ _ => rfl

end Block

/-- **Route C gives `DeclCallOk` for every oracle**: `GlueF4.declFix m X` sends every `Code.decl`
target to `Module.call {} m` (at the main thread, as `R_F4`'s run clauses), whatever `X` is. So a
`CodeSim4` result at `DeclCallOk` callees applies to `R_F4`'s `∀ X, cl.run X = … (declFix m X) …`
clauses at every `X`. -/
theorem declCallOk_declFix (m : Module) (o : Orc) (X : CallTarget → M Ret) :
    (haveI : Who := Who.main; DeclCallOk m o (Equiv.Whole.GlueF4.declFix m X)) :=
  fun _ _ _ _ _ => rfl

section Block
variable [Who]

/-- **A `malloc` over the budget** at the instruction `vi` (`ExcusedI4`): `GlueF4.BadBoundMalloc`
read at Vellvm's state `σ` and locals `l`. The size is the `unsigned` value of the argument
(`handle_malloc`, `Implementations/Memory.lean:325-331`), the alignment `GlueF4.mallocAlign` (`8`,
`Memory.lean:369`), and the address Vellvm would choose `RunHypF3.nextAddr`; the condition is
`¬ RunHypF3.AllocOk`, so it includes `2^63 ≤ size` and the `2^62` address bound. -/
def MallocBoundI (σ : VState) (l : local_env) : (instr_id × instr dtyp) × Equiv.Corr.VMd → Prop
  | ((_, INSTR_Call (_, f) [((t, e), _)] _ _), _) =>
      Equiv.Whole.GlueF4.isMallocExp f = true ∧
      ∃ (v : dvalue) (vb : dvalue_base), InstrF2.atomVal2 l (some t) e = some v ∧
        dvalue_to_dvalue_base v = raise_ret vb ∧
        ¬ Equiv.Whole.RunHypF3.AllocOk (Equiv.Whole.RunHypF3.vlive σ)
          (Z.to_N (dvalue_base_int_unsigned vb)).toNat Equiv.Whole.GlueF4.mallocAlign.toNat
          (Equiv.Whole.RunHypF3.nextAddr σ Equiv.Whole.GlueF4.mallocAlign.toNat)
  | _ => False

/-- **The access differences of a memory intrinsic** (exactly
`GlueF4.BadIntrAccess`'s three cases, read at the memories): the pointer `av` is an allocation's
pointer `(addr, some [aid])` into LLVM2Lean's block `b` with record `k`, and for the `n` accessed
bytes
* they leave `[0, 2^64)` at Vellvm's address (D-0045, `BadIntrAccess`'s first disjunct verbatim), or
* the block is a stack, heap, global or constant block (the kinds `GlueF4.logG` holds: `alloca`,
  `malloc` in `x.log`, the globals' entries in `globalLogE`; `LogMatch` gives `le.base = base`,
  `le.size = μ.size aid`, and for a global Vellvm's allocation is `Store_size g_typ`) and the bytes
  leave Vellvm's allocation `[base, base + μ.size aid)` (D-0026, `BadIntrAccess`'s `inAlloc`
  disjunct over `logG`; a global past Vellvm's size where LLVM2Lean's block is larger), or
* the access writes and the block is a `const` block (D-0008: LLVM2Lean allocates exactly the
  `constant` globals as `.const`, `Mem.allocGlobal`; `BadIntrAccess`'s third disjunct).
The other `BlockExcused` cases (a negative offset with Vellvm's address in range, a dead, hidden,
misaligned or function block) are not excused: the dispatch sends them
to `MemIntrSim4.memIntr_sim4_rest` (both sides UB, or impossible under `LocalsLive4`). -/
def IntrAccessX (μ : MemMap) (m : LLVM2Lean.IR.Mem) (av : dvalue) (n : Nat) (w : Bool) : Prop :=
  ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
    av = Equiv.Ops.vptr (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
    (¬ (0 ≤ addr.toInt ∧ addr.toInt + (n : Int) ≤ 2 ^ 64) ∨
     ((k.kind = .stack ∨ (∃ fam, k.kind = .heap fam) ∨ k.kind = .global ∨ k.kind = .const) ∧
       Equiv.Whole.RunHypF3.inAlloc (addr.toInt - base.toInt) n (μ.size aid) = false) ∨
     (w = true ∧ k.kind = .const))

/-- **An excused memory-intrinsic access** at the instruction `vi` in `memIntr_sim4`: a call of
`llvm.memcpy`/`memmove`/`memset` (`GlueF4.intrAccesses`) whose length
operand has `unsigned` value `n > 0`, and one of whose accessed pointer operands, read by
`LocalsLive4.atomVal4`, is `IntrAccessX` for `n` bytes and the operand's write flag. The matching
run hypothesis is `GlueF4.IntrAccessOk` (`BadIntrAccess`); `IntrAccessX`'s three disjuncts are its
three (D-0045, D-0026, D-0008), so the excuse is contained in `Bad4`. -/
def MemIntrExcusedI (genv : Vellvm.Semantics.Handlers.Global.global_env) (μ : MemMap)
    (m : LLVM2Lean.IR.Mem) (l : local_env) : (instr_id × instr dtyp) × Equiv.Corr.VMd → Prop
  | ((_, INSTR_Call (_, EXP_Ident (ID_Global (Name s))) args _ _), _) =>
      ∃ (i : LLVM2Lean.IR.Intrinsic) (a : dtyp × exp dtyp) (w : Bool) (tl : dtyp) (el : exp dtyp)
          (lv : dvalue) (lb : dvalue_base) (av : dvalue),
        Equiv.Corr.memIntr? s = some i ∧
        (a, w) ∈ Equiv.Whole.GlueF4.intrAccesses i (args.map Prod.fst) ∧
        (args.map Prod.fst)[2]? = some (tl, el) ∧
        InstrF2.atomVal2 l (some tl) el = some lv ∧
        dvalue_to_dvalue_base lv = raise_ret lb ∧ 0 < (dvalue_base_int_unsigned lb).toInt ∧
        Equiv.Sim.LocalsLive4.atomVal4 l genv (some a.1) a.2 = some av ∧
        IntrAccessX μ m av (dvalue_base_int_unsigned lb).toInt.toNat w
  | _ => False

/-- **F4's excused instructions**: F3's, a `malloc` over the budget, F3's `ExcusedRest` through
a global's address (`LocalsLive4.ExcusedRest4`), and an excused
memory-intrinsic access (`MemIntrExcusedI`). -/
def ExcusedI4 (genv : Vellvm.Semantics.Handlers.Global.global_env) (μ : MemMap) (σ : VState)
    (m : LLVM2Lean.IR.Mem) (l : local_env) (vi : (instr_id × instr dtyp) × Equiv.Corr.VMd) : Prop :=
  ExcusedI3 μ σ m l vi ∨ MallocBoundI σ l vi ∨ Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ m l vi ∨
    MemIntrExcusedI genv μ m l vi

omit [Who] in
theorem ExcusedI4.of3 {genv : Vellvm.Semantics.Handlers.Global.global_env} {μ : MemMap}
    {σ : VState} {m : LLVM2Lean.IR.Mem} {l : local_env}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} (h : ExcusedI3 μ σ m l vi) :
    ExcusedI4 genv μ σ m l vi := .inl h

/-! ## F4's allocation log and record keep -/

/-- **The allocations an F4 code step added**: `InstrF3.AllocaNew`'s `alloca` clause, or a block
that is new in this step (`m.blocks.size ≤ b`, `m` the memory before) and a `malloc` heap block of
the memory after (`malloc`'s result). The alignment, frame and size facts of the log are kept for
`alloca`s only, so the glue's `LogMatch` sees stack aids through the first disjunct. No liveness
conjunct on the heap disjunct: a later `free` in the same code may free the block, and the log
composes along a code (`AllocaNew4.cons`). -/
def AllocaNew4 (μ μ' : MemMap) (m m' : LLVM2Lean.IR.Mem) (pre : code dtyp) (l' : local_env) : Prop :=
  ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
    (∃ (x : local_id) (dt : dtyp) (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
      (k : LLVM2Lean.IR.BlockMeta),
      ((IId x, INSTR_Alloca dt anns), md) ∈ pre ∧
      Maps.lookup x l' = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
      m'.meta? b = some k ∧ k.kind = .stack ∧ k.live = .alive ∧ k.hidden = false ∧
      k.readOnly = false ∧ (∃ fr ∈ m'.frames.head?, b ∈ fr.blks) ∧
      μ'.size aid = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat ∧
      (Equiv.Whole.RunHypF3.declAlign dt anns).toNat ∣ k.align ∧ 0 < k.align) ∨
    (m.blocks.size ≤ b ∧ ∃ k : LLVM2Lean.IR.BlockMeta, m'.meta? b = some k ∧
      k.kind = .heap .malloc)

omit [Who] in
/-- F3's log is F4's (its first disjunct). -/
theorem AllocaNew4.of3 {μ μ' : MemMap} {m m' : LLVM2Lean.IR.Mem} {pre : code dtyp}
    {l' : local_env} (h : AllocaNew μ μ' m' pre l') : AllocaNew4 μ μ' m m' pre l' :=
  fun aid b base h0 h1 => .inl (h aid b base h0 h1)

/-- **The record change an F4 code step may make**: none, or a live heap block becomes `freed`
(`Mem.free`'s `setLive`), every other field equal. Stack, global, constant and function records
are kept exactly. -/
def RecKeep4 (m m' : LLVM2Lean.IR.Mem) : Prop :=
  ∀ b k, m.meta? b = some k → m'.meta? b = some k ∨
    ((∃ fam, k.kind = .heap fam) ∧ k.live = .alive ∧ m'.meta? b = some { k with live := .freed })

/-- **What an F4 code step keeps**: `InstrF3.CodeKeep` with its record clause relaxed to
`RecKeep4` (`free`); the other three conjuncts, including W7c (an alloca-free code adds no block
to the top frame: `malloc` makes a heap block, outside the frames), are `CodeKeep`'s verbatim. -/
def CodeKeep4 (m m' : LLVM2Lean.IR.Mem) (pre : code dtyp) (l l' : local_env) : Prop :=
  (∀ y, some y ∉ codeSlots pre → Maps.lookup y l' = Maps.lookup y l) ∧
  RecKeep4 m m' ∧
  (∀ fr ∈ m.frames.head?, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames.head?, b ∈ fr'.blks) ∧
  ((∀ y t anns md, ((IId y, INSTR_Alloca t anns), md) ∉ pre) →
    ∀ fr' ∈ m'.frames.head?, ∀ b ∈ fr'.blks, ∃ fr ∈ m.frames.head?, b ∈ fr.blks)

omit [Who] in
theorem RecKeep4.of_eq {m m' : LLVM2Lean.IR.Mem}
    (h : ∀ b k, m.meta? b = some k → m'.meta? b = some k) : RecKeep4 m m' :=
  fun b k hk => .inl (h b k hk)

omit [Who] in
/-- A non-heap record is kept exactly. -/
theorem RecKeep4.nonheap {m m' : LLVM2Lean.IR.Mem} (h : RecKeep4 m m') {b : LLVM2Lean.IR.BlockId}
    {k : LLVM2Lean.IR.BlockMeta} (hk : m.meta? b = some k) (hn : ∀ fam, k.kind ≠ .heap fam) :
    m'.meta? b = some k := by
  rcases h b k hk with h' | ⟨⟨fam, hf⟩, -, -⟩
  · exact h'
  · exact absurd hf (hn fam)

omit [Who] in
/-- The fixed fields (kind, size, address, alignment) of every record are kept. -/
theorem RecKeep4.fixed {m m' : LLVM2Lean.IR.Mem} (h : RecKeep4 m m') {b : LLVM2Lean.IR.BlockId}
    {k : LLVM2Lean.IR.BlockMeta} (hk : m.meta? b = some k) :
    ∃ k', m'.meta? b = some k' ∧ k'.fixed = k.fixed := by
  rcases h b k hk with h' | ⟨-, -, h'⟩
  · exact ⟨k, h', rfl⟩
  · exact ⟨_, h', rfl⟩

omit [Who] in
theorem RecKeep4.trans {m1 m2 m3 : LLVM2Lean.IR.Mem} (h1 : RecKeep4 m1 m2) (h2 : RecKeep4 m2 m3) :
    RecKeep4 m1 m3 := by
  intro b k hk
  rcases h1 b k hk with h1' | ⟨hh, hl, h1'⟩
  · exact h2 b k h1'
  · rcases h2 b _ h1' with h2' | ⟨-, hl', -⟩
    · exact .inr ⟨hh, hl, h2'⟩
    · exact absurd hl' (by simp)

omit [Who] in
/-- `RecKeep4` gives `LocalsLive4`'s `MetaKeep4`. -/
theorem RecKeep4.metaKeep4 {m m' : LLVM2Lean.IR.Mem} (h : RecKeep4 m m') : MetaKeep4 m m' := by
  intro b k hk
  rcases h b k hk with h' | ⟨⟨fam, hf⟩, -, h'⟩
  · exact .inl h'
  · exact .inr ⟨fam, _, hf, h', rfl⟩

omit [Who] in
/-- A kept record keeps the block count from below. -/
theorem RecKeep4.size_le {m m' : LLVM2Lean.IR.Mem} (h : RecKeep4 m m') :
    m.blocks.size ≤ m'.blocks.size := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have hb : m.blocks.size - 1 < m.blocks.size := by omega
  have hk : m.meta? (m.blocks.size - 1) = some m.blocks[m.blocks.size - 1] := by
    simp [LLVM2Lean.IR.Mem.meta?, hb]
  have hn : m'.meta? (m.blocks.size - 1) = none := by
    simp only [LLVM2Lean.IR.Mem.meta?]; exact Array.getElem?_eq_none (by omega)
  rcases h _ _ hk with h' | ⟨-, -, h'⟩ <;> rw [hn] at h' <;> cases h'

omit [Who] in
theorem CodeKeep4.of3 {m m' : LLVM2Lean.IR.Mem} {pre : code dtyp} {l l' : local_env}
    (h : CodeKeep m m' pre l l') : CodeKeep4 m m' pre l l' :=
  ⟨h.1, RecKeep4.of_eq h.2.1, h.2.2.1, h.2.2.2⟩

theorem CodeKeep4.refl (m : LLVM2Lean.IR.Mem) (pre : code dtyp) (l : local_env) :
    CodeKeep4 m m pre l l := CodeKeep4.of3 (CodeKeep.refl m pre l)

omit [Who] in
/-- `CodeKeep4` composes along `vi :: rest`. -/
theorem CodeKeep4.cons {m m1 m2 : LLVM2Lean.IR.Mem} {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd}
    {rest : code dtyp} {l l1 l2 : local_env}
    (h1 : CodeKeep4 m m1 [vi] l l1) (h2 : CodeKeep4 m1 m2 rest l1 l2) :
    CodeKeep4 m m2 (vi :: rest) l l2 := by
  refine ⟨fun y hy => ?_, h1.2.1.trans h2.2.1, fun fr h b hb => ?_, fun hna fr h b hb => ?_⟩
  · simp only [codeSlots, List.map_cons, List.mem_cons, not_or] at hy
    rw [h2.1 y (by simpa [codeSlots] using hy.2), h1.1 y (by simp [codeSlots, hy.1])]
  · obtain ⟨fr1, h1', hb1⟩ := h1.2.2.1 fr h b hb
    exact h2.2.2.1 fr1 h1' b hb1
  · obtain ⟨fr1, h1', hb1⟩ := h2.2.2.2 (fun y t anns md hm => hna y t anns md (List.mem_cons_of_mem _ hm))
      fr h b hb
    exact h1.2.2.2 (fun y t anns md hm => hna y t anns md (by
      simp only [List.mem_singleton] at hm; rw [hm]; exact List.mem_cons_self ..)) fr1 h1' b hb1

omit [Who] in
/-- **`AllocaNew4` composes** along `vi :: rest` (`InstrF3.AllocaNew.cons`'s conditions, with
`CodeKeep4`). -/
theorem AllocaNew4.cons {μ μ1 μ2 : MemMap} {m m1 m2 : LLVM2Lean.IR.Mem}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {rest : code dtyp} {l1 l2 : local_env}
    (h1 : AllocaNew4 μ μ1 m m1 [vi] l1) (h2 : AllocaNew4 μ1 μ2 m1 m2 rest l2) (hle : μ1.Le μ2)
    (hK0 : RecKeep4 m m1)
    (hK : CodeKeep4 m1 m2 rest l1 l2) (hs : ∀ x, vi.1.1 = IId x → some x ∉ codeSlots rest) :
    AllocaNew4 μ μ2 m m2 (vi :: rest) l2 := by
  intro aid b base h0 h0'
  cases h1e : μ1.ι.blockOf aid with
  | none =>
    rcases h2 aid b base h1e h0' with ⟨x, dt, anns, md, k, hmem, hrest⟩ | ⟨hsz, hk⟩
    · exact .inl ⟨x, dt, anns, md, k, List.mem_cons_of_mem _ hmem, hrest⟩
    · exact .inr ⟨Nat.le_trans hK0.size_le hsz, hk⟩
  | some e =>
    have he := hle.ι aid e h1e
    rw [h0'] at he; cases he
    rcases h1 aid b base h0 h1e with
      ⟨x, dt, anns, md, k, hmem, hlk, hk, hks, hkl, hkh, hkr, ⟨fr, hfr, hbf⟩, hsz, hal⟩ |
      ⟨hsz, k, hk, hkk⟩
    · simp only [List.mem_singleton] at hmem
      subst hmem
      obtain ⟨fr', hfr', hbf'⟩ := hK.2.2.1 fr hfr b hbf
      refine .inl ⟨x, dt, anns, md, k, List.mem_cons_self .., ?_,
        RecKeep4.nonheap hK.2.1 hk (fun fam e => by rw [hks] at e; cases e), hks, hkl, hkh, hkr,
        ⟨fr', hfr', hbf'⟩, by rw [hle.size aid _ h1e]; exact hsz, hal⟩
      rw [hK.1 x (hs x rfl)]; exact hlk
    · obtain ⟨k', hk', hf⟩ := RecKeep4.fixed hK.2.1 hk
      exact .inr ⟨hsz, k', hk', by
        have : k'.kind = k.kind := congrArg (·.kind) hf
        rw [this, hkk]⟩

/-- **The ok case of the F4 code step**: `CodeOk3` with LLVM2Lean's block step for the callees
of `DeclCallOk`, `LocalsLive4`, and the F4 log/keep: `AllocaNew4` (a new allocation is an `alloca`
or a new `malloc` block) and `CodeKeep4` (a record may only go from alive to freed on a heap
block). -/
abbrev CodeOk4 (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst)
    (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St) : Prop :=
  μ.Le μ' ∧
  EnvRel μ'.ι (sc ++ codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
  MemF3 μ' σ' s'.mem ∧ LocalsLive4 μ' s'.mem ex l' ρ' ∧ AllocaNew4 μ μ' s.mem s'.mem pre l' ∧
  AllocaFresh μ pre l' ∧
  CodeKeep4 s.mem s'.mem pre l l' ∧ VFrameStep σ σ' ∧ LFrameStep s s' ∧
  (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
    st.1 = σ → locals st = l → globals st = genv →
    TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (r.run (kv ()) (withLocals (σ', st.2) l'))) ∧
  ∀ (call : CallTarget → M Ret), DeclCallOk m o call → ∀ (t : Term) (rest : List Inst),
    (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
      (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s'

/-- **The F4 code step** (module docstring): `CodeSim3`'s three alternatives, with `CodeOk4`,
the UB alternative at the callees of `DeclCallOk`, and `ExcusedI4`. -/
def CodeSim4 (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst) : Prop :=
  -- 1. ok, at some `μ' ≥ μ`
  (∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s') ∨
  -- 2. UB on both sides
  (∃ (msg : string) (why : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), MemUbLaw r → IntrUbLaw r → ∀ (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → globals st = genv →
      TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
    ∀ (call : CallTarget → M Ret), DeclCallOk m o call → ∀ (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s = .ret [] (.error (.ub why), s')) ∨
  -- 3. excused: Vellvm reaches an excused instruction of `pre`, at the state the instructions
  -- before it reach (F3's G4 shape)
  (∃ (pre1 post : code dtyp) (vi : (instr_id × instr dtyp) × Equiv.Corr.VMd) (isp1 isp2 : List Inst)
      (μ1 : MemMap) (l1 : local_env) (ρ1 : Env) (σ1 : VState) (s1 : St),
    pre = pre1 ++ vi :: post ∧ isp = isp1 ++ isp2 ∧ isp1.length = pre1.length ∧
    CodeOk4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre1 isp1 μ1 l1 ρ1 σ1 s1 ∧
    (pre1 = [] → μ1 = μ ∧ l1 = l ∧ ρ1 = ρ ∧ σ1 = σ ∧ s1 = s) ∧
    ExcusedI4 genv μ1 σ1 s1.mem l1 vi)

theorem CodeOk4.of3 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : VState} {s' : St}
    (h : CodeOk3 cfg m f fn lb o μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s') :
    CodeOk4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  ⟨h1, h2, h3, LocalsLive4.of3 h4, AllocaNew4.of3 h5, h6, CodeKeep4.of3 h7, h8, h9,
    fun r va kv st e1 e2 _ => h10 r va kv st e1 e2, fun call _ t rest => h11 call t rest⟩

/-- **F3's code steps are F4's**: `CodeSim3`'s conjuncts hold for every callee, so for those of
`DeclCallOk`, and `ExcusedI3 ⊆ ExcusedI4`. This lifts `instr_sim3`, `prefix_sim3` and
`code_call_sim3`'s prefix. -/
theorem codeSim4_of_codeSim3 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {o : Orc} {genv : Vellvm.Semantics.Handlers.Global.global_env} {μ : MemMap}
    {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    (h : CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s pre isp) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp := by
  rcases h with ⟨μ', l', ρ', σ', s', h⟩ | ⟨msg, why, s', hV, hL⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, h1, h2, h3, h4, h5, h6⟩
  · exact .inl ⟨μ', l', ρ', σ', s', CodeOk4.of3 h⟩
  · exact .inr (.inl ⟨msg, why, s', fun r h1 h2 va kv st e1 e2 _ => hV r h1 h2 va kv st e1 e2,
      fun call _ t rest => hL call t rest⟩)
  · exact .inr (.inr ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, h1, h2, h3, CodeOk4.of3 h4, h6,
      ExcusedI4.of3 h5⟩)

/-! ## The library call sites -/

/-! The `malloc` and `free` call sites are `MallocSim4.mallocCall_sim4` and
`FreeSim4.freeCall_sim4`: their proofs use `InstrF4Mem` and `LocalsLive4`'s
upkeep lemmas, which import this file. Their premises are the former stubs' less `hb`, `hxa`,
`hA`, `hVf` and `hmarks` (unused by the step), plus the call shape (`mallocCallOk`/`freeCallOk`,
from `HeapCallDec.heapCallsOkD`), the declaration's attributes (`hdecl`) and, for `free`, the
freed local's root (`FreeSim4.FreeRoot`). -/

/-! The `llvm.memcpy`/`memmove`/`memset` call site `memIntr_sim4` is in
`Equiv/Sim/MemIntrSim4Dispatch.lean`: it takes `InstrF4Mem.NoFrag4`, and `InstrF4Mem` imports
this file. -/

end Block

end Equiv.Sim.CodeSim4
