import Equiv.Sim.InstrF4Mem

/-!
# `NoFrag4` across F4's non-call code steps

`InstrF4Mem.NoFrag4 μ s ex l` is a
run invariant. This file has the generic preservation lemma `noFrag4_step` and its instances for
the code steps that are not calls; `malloc`/`free`/memory intrinsics, the call/return boundary and
the entry are the other half.

`noFrag4_step` asks that

* no new fragment byte appears (`NoNewFrag s.mem s'.mem`: every fragment byte of `s'` was one of
  `s`), except that the stack blocks of `s'` have none at all (`MemF3.nofrag`);
* `s.addrs.globals` is unchanged and `μ` only grows (`MemMap.Le`), a newly mapped allocation's
  block holding no fragment byte in `s`;
* every pointer leaf `(addr, some [aid])` of a local of `l'` other than `ex` is the allocation of a
  leaf of a local of `l` other than `ex`, or lies in a global's block (`@g` or a `gep` off it), or
  in a stack block of `s'`.

Instances (each a non-call code step of F4, the new local's leaves stated by the caller or read off
the instruction's value):

* `noFrag4_add`: one new local, memory unchanged (arithmetic, comparisons, casts, `select`,
  `extractvalue`/`insertvalue`; each leaf `LeafOk.old`, `.global` or `.stack`);
* `noFrag4_add_noPtr`: a pointer-free new local (integers; a `load` at a `memTyD` type);
* `noFrag4_gep`: `getelementptr`, its leaves sharing the base's allocation (`gep_leaf`);
* `noFrag4_setMem`/`noFrag4_store`: a write of fragment-free bytes (`store` at a `memTyD` type,
  `encode_noFrag_of_memTyD`);
* `noFrag4_alloca`: a new stack block, its pointer the new local (`byteAt_alloca_self`).

Duplication: the opens are `InstrF4Mem`'s.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
open Equiv.Sim.InstrF4Mem (NoFrag4)
open LLVM2Lean.IR (Mem)
set_option autoImplicit false

namespace Equiv.Sim.NoFrag4Code

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **No new fragment byte**: every fragment byte of `m'` is the same fragment byte in `m`. -/
def NoNewFrag (m m' : Mem) : Prop :=
  ∀ b o q j as, m'.byteAt b o = .frag q j as → m.byteAt b o = .frag q j as

theorem NoNewFrag.refl (m : Mem) : NoNewFrag m m := fun _ _ _ _ _ h => h

theorem NoNewFrag.trans {m₁ m₂ m₃ : Mem} (h₁ : NoNewFrag m₁ m₂) (h₂ : NoNewFrag m₂ m₃) :
    NoNewFrag m₁ m₃ := fun b o q j as h => h₁ b o q j as (h₂ b o q j as h)

/-- **Writing fragment-free bytes adds no fragment** (`Ops.writeBytes_noFrag`). -/
theorem NoNewFrag.writeBytes (m : Mem) (b0 : LLVM2Lean.IR.BlockId) (o0 : Nat)
    (bs : List LLVM2Lean.IR.Byte) (hbs : ∀ x ∈ bs, ∀ q j as, x ≠ .frag q j as) :
    NoNewFrag m (m.writeBytes b0 o0 bs) :=
  fun b o q j as h => Equiv.Ops.writeBytes_noFrag m b0 o0 bs hbs b o q j as h

/-- **Where a pointer leaf of a new local may point** (`noFrag4_step`'s `hleaf`): the allocation of
a leaf of an old local other than `ex`, a global's block, a stack block of `s'`, or an allocation
`μ` does not map (a fresh one, e.g. `malloc`'s heap block: `noFrag4_step`'s `hfresh` covers it).

The third disjunct is a statement about every block `μ'` maps `aid` to, so it also holds, vacuously,
when `μ'` does not map `aid` at all. That is harmless: `NoFrag4` constrains only the leaves whose
allocation the map relates to a block. -/
def LeafOk (μ μ' : MemMap) (s s' : St) (ex : Option local_id) (l : local_env) (aid : N) : Prop :=
  (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
  (∃ (g : Nat) (pl : LLVM2Lean.IR.Ptr) (base : Z), s.addrs.globals[g]? = some pl ∧
    μ'.ι.blockOf aid = some (pl.blk, base)) ∨
  (∀ b base, μ'.ι.blockOf aid = some (b, base) →
    ∃ k, s'.mem.meta? b = some k ∧ k.kind = .stack) ∨
  μ.ι.blockOf aid = none

/-- **`NoFrag4` is preserved by a step** that adds no fragment byte, keeps the globals' table, only
grows `μ` (onto blocks with no fragment byte), keeps the stack fragment-free, and creates pointer
leaves only as `LeafOk` allows. -/
theorem noFrag4_step {μ μ' : MemMap} {s s' : St} {ex : Option local_id} {l l' : local_env}
    (hN : NoFrag4 μ s ex l) (hle : μ.Le μ')
    (hg : s'.addrs.globals = s.addrs.globals) (hB : NoNewFrag s.mem s'.mem)
    (hSt : ∀ b k, s'.mem.meta? b = some k → k.kind = .stack →
      ∀ o q j as, s'.mem.byteAt b o ≠ .frag q j as)
    (hfresh : ∀ aid e, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some e →
      ∀ o q j as, s.mem.byteAt e.1 o ≠ .frag q j as)
    (hleaf : ∀ x v, Maps.lookup x l' = some v → ex ≠ some x → ∀ addr aid,
      PtrIn (addr, some [aid]) v → LeafOk μ μ' s s' ex l aid) :
    NoFrag4 μ' s' ex l' := by
  intro b o q j as hf
  have hf0 := hB b o q j as hf
  obtain ⟨hG, hL⟩ := hN b o q j as hf0
  refine ⟨fun g pl hpl => hG g pl (hg ▸ hpl), ?_⟩
  rintro x v hx hex p hp addr aid base rfl hab
  rcases hleaf x v hx hex addr aid hp with ⟨y, u, a', hy, hey, hu⟩ | ⟨g, pl, base', hpl, hb⟩ |
    hs
  · cases hμ : μ.ι.blockOf aid with
    | none => exact hfresh aid _ hμ hab o q j as hf0
    | some e =>
      have he := hle.ι aid e hμ
      rw [hab] at he
      cases he
      exact hL y u hy hey _ hu a' aid base rfl hμ
  · rw [hab] at hb
    cases hb
    exact hG g pl hpl rfl
  · rcases hs with hs | hμ
    · obtain ⟨k, hk, hks⟩ := hs b base hab
      exact hSt b k hk hks o q j as hf
    · exact hfresh aid _ hμ hab o q j as hf0

/-! ## `LeafOk` introductions -/

/-- A leaf of an old local other than `ex` (`select`, `extractvalue`, `insertvalue`, a copy). -/
theorem LeafOk.old {μ μ' : MemMap} {s s' : St} {ex : Option local_id} {l : local_env} {aid : N}
    {y : local_id} {u : dvalue} {a' : Z} (hy : Maps.lookup y l = some u) (hey : ex ≠ some y)
    (hu : PtrIn (a', some [aid]) u) : LeafOk μ μ' s s' ex l aid :=
  .inl ⟨y, u, a', hy, hey, hu⟩

/-- The allocation of a global's address (`@g`, or a `gep` off it): its LLVM2Lean pointer is the
global's, `s.addrs.globals[g]? = some pl` (`GlobalsLive4`). -/
theorem LeafOk.global {μ μ' : MemMap} {s s' : St} {ex : Option local_id} {l : local_env}
    {aid : N} {a : Z} {g : Nat} {pl : LLVM2Lean.IR.Ptr} (hle : μ.Le μ')
    (hpl : s.addrs.globals[g]? = some pl)
    (hr : Equiv.Bridge.PtrRel μ.ι (a, some [aid]) (.val pl)) : LeafOk μ μ' s s' ex l aid := by
  cases hr with
  | alloc a aid b base h => exact .inr (.inl ⟨g, _, base, hpl, hle.ι _ _ h⟩)

/-- The allocation of a stack block of `s'`. -/
theorem LeafOk.stack {μ μ' : MemMap} {s s' : St} {ex : Option local_id} {l : local_env} {aid : N}
    {b0 : LLVM2Lean.IR.BlockId} {base0 : Z} {k0 : LLVM2Lean.IR.BlockMeta}
    (hι : μ'.ι.blockOf aid = some (b0, base0)) (hk : s'.mem.meta? b0 = some k0)
    (hs : k0.kind = .stack) : LeafOk μ μ' s s' ex l aid :=
  .inr (.inr (.inl fun b base h => by
    rw [hι] at h
    cases h
    exact ⟨k0, hk, hs⟩))

/-- A `LeafOk` survives a step that keeps `μ`'s map and the stack records. -/
theorem LeafOk.mono {μ μ' μ'' : MemMap} {s s' s'' : St} {ex : Option local_id} {l : local_env}
    {aid : N} (h : LeafOk μ μ' s s' ex l aid) (hι : ∀ aid e, μ'.ι.blockOf aid = some e →
      μ''.ι.blockOf aid = some e)
    (hι' : ∀ aid e, μ''.ι.blockOf aid = some e → μ'.ι.blockOf aid = some e)
    (hst : ∀ b k, s'.mem.meta? b = some k → k.kind = .stack → s''.mem.meta? b = some k) :
    LeafOk μ μ'' s s'' ex l aid := by
  rcases h with h | ⟨g, pl, base, hpl, hb⟩ | h | h
  · exact .inl h
  · exact .inr (.inl ⟨g, pl, base, hpl, hι _ _ hb⟩)
  · exact .inr (.inr (.inl fun b base hb => by
      obtain ⟨k, hk, hks⟩ := h b base (hι' _ _ hb)
      exact ⟨k, hst b k hk hks, hks⟩))
  · exact .inr (.inr (.inr h))

/-! ## Instances -/

/-- **A new local, memory unchanged** (arithmetic, comparisons, casts, `select`, aggregates, `gep`,
a `load` at a `memTyD` type): the value's pointer leaves are `LeafOk`; the other locals stay. -/
theorem noFrag4_add {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {x : local_id} {v : dvalue} (hN : NoFrag4 μ s ex l)
    (hSt : ∀ b k, s.mem.meta? b = some k → k.kind = .stack →
      ∀ o q j as, s.mem.byteAt b o ≠ .frag q j as)
    (hv : ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v → LeafOk μ μ s s ex l aid) :
    NoFrag4 μ s ex (Maps.add x v l) := by
  refine noFrag4_step hN (MemMap.Le.refl μ) rfl (NoNewFrag.refl _) hSt
    (fun aid e h1 h2 => by rw [h1] at h2; cases h2) ?_
  intro y u hy hey addr aid hu
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true] at hy
    cases hy
    exact hv hey addr aid hu
  · simp only [hxy, ite_false] at hy
    exact .inl ⟨y, u, addr, hy, hey, hu⟩

/-- **A pointer-free new local** (an integer result, or a `load` at a `memTyD` type, whose value
has no pointer below F6). -/
theorem noFrag4_add_noPtr {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {x : local_id} {v : dvalue} (hN : NoFrag4 μ s ex l)
    (hv : ∀ p, ¬ PtrIn p v) : NoFrag4 μ s ex (Maps.add x v l) := by
  intro b o q j as hf
  obtain ⟨hG, hL⟩ := hN b o q j as hf
  refine ⟨hG, fun y u hy hey p hp => ?_⟩
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true] at hy
    cases hy
    exact absurd hp (hv p)
  · simp only [hxy, ite_false] at hy
    exact hL y u hy hey p hp

/-- **A write that adds no fragment byte** (`store` of fragment-free bytes, `NoNewFrag.writeBytes`;
`memset`), locals and `μ` unchanged. -/
theorem noFrag4_setMem {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {m' : Mem} (hN : NoFrag4 μ s ex l) (hB : NoNewFrag s.mem m') :
    NoFrag4 μ (s.setMem m') ex l := by
  intro b o q j as hf
  exact hN b o q j as (hB b o q j as hf)

/-- **`alloca`**: a new stack block (no byte of it is a fragment in a well-formed memory,
`byteAt_alloca_self`), `μ` extended onto it only, and the new local is a pointer into it. -/
theorem noFrag4_alloca {μ μ' : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {x : local_id} {size al c : Nat} {d : Bool} {q : LLVM2Lean.IR.Ptr} {m' : Mem}
    {a : Z} {aid : N} {base : Z}
    (hN : NoFrag4 μ s ex l) (hle : μ.Le μ') (hw : s.mem.Wf)
    (hSt : ∀ b k, s.mem.meta? b = some k → k.kind = .stack →
      ∀ o q j as, s.mem.byteAt b o ≠ .frag q j as)
    (hL : s.mem.alloca size al d c = .ok (q, m'))
    (hnew : ∀ aid e, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some e → e.1 = q.blk)
    (hι : μ'.ι.blockOf aid = some (q.blk, base)) :
    NoFrag4 μ' (s.setMem m') ex
      (Maps.add x (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) l) := by
  obtain ⟨-, -, k, hk, -, -, hks, -⟩ := LLVMKit.MemOps.alloca_new hL
  refine noFrag4_step hN hle rfl ?_ ?_ ?_ ?_
  · intro b o q j as h
    simpa [LLVMKit.MemOps.byteAt_alloca hL] using h
  · exact MemF3.nofrag_alloca hw hSt hL
  · intro aid e h1 h2 o q' j as hf
    have he := hnew aid e h1 h2
    have := LLVMKit.MemOps.byteAt_alloca_self hw hL o
    rw [LLVMKit.MemOps.byteAt_alloca hL] at this
    rw [he, this] at hf
    simp [LLVM2Lean.IR.Byte.poison] at hf
  · intro y u hy hey addr aid' hu
    rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true] at hy
      cases hy
      cases hu
      exact LeafOk.stack hι (by simpa using hk) hks
    · simp only [hxy, ite_false] at hy
      exact .inl ⟨y, u, addr, hy, hey, hu⟩

/-- **A `getelementptr` keeps its base's allocation**: every pointer leaf of the result of a `gep`
off `(a, pv)` has provenance `pv` (`InstrF3LoadGep.eval_gep_prov`), so its `LeafOk` is the
base's. -/
theorem gep_leaf {fl : gep_flags} {dt : dtyp} {a : Equiv.Bridge.VPtr} {vs : List dvalue}
    {v : dvalue} (h : Vellvm.Semantics.Operations.Gep.eval_gep fl dt (Equiv.Ops.vptr a) vs = .raise_ret v) :
    ∀ addr aid, PtrIn (addr, some [aid]) v → a.2 = some [aid] := by
  intro addr aid hp
  rcases Equiv.Sim.InstrF3.eval_gep_prov h with rfl | ⟨a', rfl⟩
  · cases hp
  · generalize hq : (a', a.2) = q at hp
    cases hp
    exact (congrArg Prod.snd hq)

/-- **`store` at a `memTyD` type**: the bytes written are `encode t w`, which holds no fragment
(`encode_noFrag_of_memTyD`), so the step adds no fragment byte; locals and `μ` unchanged. -/
theorem noFrag4_store {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {dt : dtyp} {t : LLVM2Lean.IR.Ty} {p : LLVM2Lean.IR.PPtr} {w : Val} {al : Nat} {m' : Mem}
    (hN : NoFrag4 μ s ex l) (ht : TyRel dt t) (hd : Equiv.Corr.memTyD dt = true)
    (hS : s.mem.store t p w al = .ok m') : NoFrag4 μ (s.setMem m') ex l := by
  obtain ⟨q, k, -, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hS
  exact noFrag4_setMem hN (NoNewFrag.writeBytes _ _ _ _ (encode_noFrag_of_memTyD ht hd w))

/-- **`getelementptr`**: the new local's leaves share the base pointer's allocation (`gep_leaf`),
which is `LeafOk` (an old local's leaf, a global's, or a stack block's); memory unchanged. -/
theorem noFrag4_gep {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {x : local_id} {fl : gep_flags} {dt : dtyp} {a : Equiv.Bridge.VPtr} {vs : List dvalue}
    {v : dvalue} (hN : NoFrag4 μ s ex l)
    (hSt : ∀ b k, s.mem.meta? b = some k → k.kind = .stack →
      ∀ o q j as, s.mem.byteAt b o ≠ .frag q j as)
    (h : Vellvm.Semantics.Operations.Gep.eval_gep fl dt (Equiv.Ops.vptr a) vs = .raise_ret v)
    (hbase : ∀ aid, a.2 = some [aid] → LeafOk μ μ s s ex l aid) :
    NoFrag4 μ s ex (Maps.add x v l) :=
  noFrag4_add hN hSt fun _ addr aid hp => hbase aid (gep_leaf h addr aid hp)


end Equiv.Sim.NoFrag4Code
