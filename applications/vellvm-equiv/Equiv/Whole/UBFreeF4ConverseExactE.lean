import Equiv.Whole.UBFreeF4ConverseAlloca
import Equiv.Whole.UBFreeF4ConversePres
import Equiv.Whole.UBFreeF4AllocEndVecE

/-!
# (a): the step cores at `LogExactE V`

The memory half of `Exact3E`'s preservation (`UBFreeF4AllocEndVecE`). `Exact3V V` is
`LogExactE V ∧ ConstExact ∧ HeapAlivePos` at a fixed ghost set `V`, so
`Exact3E ↔ ∃ V, Exact3V V ∧ VecPadOnly V` (`exact3E_iff`). The cores mirror
`UBFreeF4ConverseExact`/`ConversePres`/`ConverseAlloca`:

* `exactV_frame`, `exactV_step_meta`/`_store`/`_free`: a step that logs nothing keeps `Exact3V V`.
* `exactV_extend`: a new log entry at a fresh `aid`, with `V ⊆ V'`; the new entry's size clause is
  `LogExactE`'s at `V'`.
* `exactV_step_malloc`: `V` unchanged (a `malloc` block never enters `V`).
* `exactV_step_alloca`: `hsz` is relaxed to `AllocSzOkE`'s disjunction. Off `vecPadD`, `V` is
  unchanged. At a `vecPadD` type, `V' = V ∪ {aid}` and the logged size is at most the block's.
  This is the step where the ghost set grows: `exact_alloca` populates `V`.

`VecPadOnly`'s preservation is the walk's part (b): it reads locals and `AllocEndVecElem`, not memory.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4ConverseExactE

open Equiv.Bridge (MemMap)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.GlueF4 (logG)
open Equiv.Whole.UBFreeF4 (AlignLCand)
open Equiv.Whole.UBFreeF4Converse4 (Exact3 LogExact ConstExact HeapAlivePos FixedFwd HeapAliveBack)
open Equiv.Whole.UBFreeF4ConverseAlloca (alloca_fixedFwd alloca_heapAliveBack)
open Equiv.Whole.UBFreeF4AllocEndVecE (vecPadD LogExactE VecPadOnly Exact3E)
open LLVM2Lean.IR (Mem Fixed)

set_option autoImplicit false

/-- `Exact3E` at a fixed ghost set, without `VecPadOnly`. -/
def Exact3V (q : mcfg dtyp) (V : N → Prop) (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  LogExactE V q μ x mem ∧ ConstExact q μ x mem ∧ HeapAlivePos mem

theorem exact3E_iff {q : mcfg dtyp} {μ : MemMap} {x : VPos} {mem : Mem} :
    Exact3E q μ x mem ↔ ∃ V, Exact3V q V μ x mem ∧ VecPadOnly q V x :=
  ⟨fun ⟨V, h1, h2, h3, h4⟩ => ⟨V, ⟨h1, h3, h4⟩, h2⟩, fun ⟨V, ⟨h1, h3, h4⟩, h2⟩ => ⟨V, h1, h2, h3, h4⟩⟩

/-- `Exact3` is `Exact3V ∅`. -/
theorem exactV_of_exact3 {q : mcfg dtyp} {μ : MemMap} {x : VPos} {mem : Mem}
    (h : Exact3 q μ x mem) : Exact3V q (fun _ => False) μ x mem := by
  obtain ⟨hL, hC, hH⟩ := h
  refine ⟨?_, hC, hH⟩
  intro aid le hl
  obtain ⟨b, k, h1, h2, h3, h4⟩ := hL aid le hl
  exact ⟨b, k, h1, h2, .inl h3, h4⟩

/-- `Exact3V ∅` is `Exact3`. -/
theorem exact3_of_exactV {q : mcfg dtyp} {μ : MemMap} {x : VPos} {mem : Mem}
    (h : Exact3V q (fun _ => False) μ x mem) : Exact3 q μ x mem := by
  obtain ⟨hL, hC, hH⟩ := h
  refine ⟨?_, hC, hH⟩
  intro aid le hl
  obtain ⟨b, k, h1, h2, h3 | ⟨h3, -⟩, h4⟩ := hL aid le hl
  · exact ⟨b, k, h1, h2, h3, h4⟩
  · exact h3.elim

/-- The `LogExactE` size clause moves along a fixed-field-preserving block and `V ⊆ V'`. -/
theorem size_mono {V V' : N → Prop} (hV : ∀ a, V a → V' a) {a : N} {s : Nat} {k k' : LLVM2Lean.IR.BlockMeta}
    (hf : k'.fixed = k.fixed) (h : k.size = s ∨ (V a ∧ s ≤ k.size)) :
    k'.size = s ∨ (V' a ∧ s ≤ k'.size) := by
  have : k'.size = k.size := congrArg Fixed.size hf
  rw [this]
  rcases h with h | ⟨hv, h⟩
  · exact .inl h
  · exact .inr ⟨hV a hv, h⟩

theorem exactV_frame (q : mcfg dtyp) {V : N → Prop} {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    (hle : μ.Le μ') (hF : FixedFwd mem mem') (hH : HeapAliveBack mem mem')
    (hlog : x'.log = x.log) (hg : globals x'.st = globals x.st) :
    Exact3V q V μ x mem → Exact3V q V μ' x' mem' := by
  rintro ⟨hLE, hCE, hHA⟩
  have hlg : logG q x' = logG q x := by
    funext a; simp only [logG, Equiv.Whole.GlueF4.globalLogE, hlog, hg]
  refine ⟨?_, ?_, ?_⟩
  · intro aid le hl
    rw [hlg] at hl
    obtain ⟨b, k, hb, hk, hsz, hal⟩ := hLE aid le hl
    obtain ⟨k', hk', hf⟩ := hF b k hk
    refine ⟨b, k', hle.ι _ _ hb, hk', size_mono (fun _ h => h) hf hsz, ?_⟩
    have : k'.align = k.align := congrArg Fixed.align hf
    rw [this]
    rcases hal with h | h
    · exact .inl h
    · refine .inr ?_
      rcases h with h | ⟨h1, h2⟩
      · exact .inl (by simpa only [hg] using h)
      · exact .inr ⟨by rw [hlog]; exact h1, h2⟩
  · intro g gv gaddr aid hg' hc hlk hp
    rw [hg] at hlk
    obtain ⟨b, r, k, hb, hk, hkind⟩ := hCE g gv gaddr aid hg' hc hlk hp
    obtain ⟨k', hk', hf⟩ := hF b k hk
    exact ⟨b, r, k', hle.ι _ _ hb, hk', by rw [← hkind]; exact congrArg Fixed.kind hf⟩
  · intro b k' fam hk' hkind hlive
    obtain ⟨k, hk, hf, hl⟩ := hH b k' fam hk' hkind hlive
    have h1 : k.size = k'.size := congrArg Fixed.size hf
    have h2 : k.kind = k'.kind := congrArg Fixed.kind hf
    rw [← h1]; exact hHA b k fam hk (h2.trans hkind) hl

theorem exactV_step_meta (q : mcfg dtyp) {V : N → Prop} {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    (hm : ∀ b, mem'.meta? b = mem.meta? b)
    (hle : μ.Le μ') (hlog : x'.log = x.log) (hg : globals x'.st = globals x.st) :
    Exact3V q V μ x mem → Exact3V q V μ' x' mem' :=
  exactV_frame q hle (fun b k hk => ⟨k, by rw [hm]; exact hk, rfl⟩)
    (fun b k' _ hk _ hl => ⟨k', by rw [← hm]; exact hk, rfl, hl⟩) hlog hg

theorem exactV_step_store (q : mcfg dtyp) {V : N → Prop} {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {t : LLVM2Lean.IR.Ty} {p : LLVM2Lean.IR.PPtr} {v : LLVM2Lean.IR.Val} {a : Nat}
    (hs : mem.store t p v a = .ok mem')
    (hle : μ.Le μ') (hlog : x'.log = x.log) (hg : globals x'.st = globals x.st) :
    Exact3V q V μ x mem → Exact3V q V μ' x' mem' := by
  have hm : ∀ b, mem'.meta? b = mem.meta? b := by
    intro b
    simp only [Mem.meta?, (Mem.store_meta hs).1]
  exact exactV_step_meta q hm hle hlog hg

theorem exactV_step_free (q : mcfg dtyp) {V : N → Prop} {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (hf : mem.free fam p = .ok mem')
    (hle : μ.Le μ') (hlog : x'.log = x.log) (hg : globals x'.st = globals x.st) :
    Exact3V q V μ x mem → Exact3V q V μ' x' mem' := by
  rcases Equiv.Whole.UBFreeF4ConversePres.free_shape hf with rfl | ⟨b0, rfl⟩
  · exact exactV_frame q hle (fun b k hk => ⟨k, hk, rfl⟩)
      (fun b k' fam hk _ hl => ⟨k', hk, rfl, hl⟩) hlog hg
  · refine exactV_frame q hle (fun b k hk => ?_) (fun b k' fam' hk _ hl => ?_) hlog hg
    · by_cases h : b0 = b
      · subst h
        exact ⟨{ k with live := .freed }, by simp [Mem.setLive, hk], rfl⟩
      · exact ⟨k, by rw [Mem.setLive, Mem.meta?_modifyMeta_ne _ _ h]; exact hk, rfl⟩
    · by_cases h : b0 = b
      · subst h
        simp only [Mem.setLive, Mem.meta?_modifyMeta_self, Option.map_eq_some_iff] at hk
        obtain ⟨k0, -, rfl⟩ := hk
        simp at hl
      · rw [Mem.setLive, Mem.meta?_modifyMeta_ne _ _ h] at hk
        exact ⟨k', hk, rfl, hl⟩

/-- **A new log entry** at a fresh `aid`, with the ghost set growing from `V` to `V'`. -/
theorem exactV_extend (q : mcfg dtyp) {V V' : N → Prop} {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {aid : N} {e : Equiv.Whole.RunHypF3.LogE}
    (hV : ∀ a, V a → V' a)
    (hle : μ.Le μ') (hF : FixedFwd mem mem')
    (hlog : x'.log = fun a => if a = aid then some e else x.log a)
    (hg : globals x'.st = globals x.st)
    (hnew : ∃ b k, μ'.ι.blockOf aid = some (b, e.base) ∧ mem'.meta? b = some k ∧
      (k.size = e.size.toNat ∨ (V' aid ∧ e.size.toNat ≤ k.size)) ∧
      ((∀ al ∈ [1, 2, 4, 8], al ∣ k.align → al ∣ e.align.toNat) ∨ AlignLCand q x' aid e k.align))
    (hHA' : HeapAlivePos mem') :
    Exact3V q V μ x mem → Exact3V q V' μ' x' mem' := by
  rintro ⟨hLE, hCE, -⟩
  refine ⟨?_, ?_, hHA'⟩
  · intro a le hl
    by_cases ha : a = aid
    · subst ha
      have : logG q x' a = some e := by simp [logG, hlog]
      rw [this] at hl; cases hl; exact hnew
    · have hl0 : logG q x a = some le := by
        have : logG q x' a = logG q x a := by
          simp only [logG, Equiv.Whole.GlueF4.globalLogE, hlog, hg, ha, ite_false]
        rwa [this] at hl
      obtain ⟨b, k, hb, hk, hsz, hal⟩ := hLE a le hl0
      obtain ⟨k', hk', hf⟩ := hF b k hk
      refine ⟨b, k', hle.ι _ _ hb, hk', size_mono hV hf hsz, ?_⟩
      have : k'.align = k.align := congrArg Fixed.align hf
      rw [this]
      rcases hal with h | h
      · exact .inl h
      · refine .inr ?_
        rcases h with h | ⟨h1, h2⟩
        · exact .inl (by simpa only [hg] using h)
        · exact .inr ⟨by simp only [hlog, ha, ite_false]; exact h1, h2⟩
  · intro g gv gaddr a hg' hc hlk hp
    rw [hg] at hlk
    obtain ⟨b, r, k, hb, hk, hkind⟩ := hCE g gv gaddr a hg' hc hlk hp
    obtain ⟨k', hk', hf⟩ := hF b k hk
    exact ⟨b, r, k', hle.ι _ _ hb, hk', by rw [← hkind]; exact congrArg Fixed.kind hf⟩

/-- **`malloc`**: `V` unchanged. -/
theorem exactV_step_malloc (q : mcfg dtyp) {V : N → Prop} {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {fam : LLVM2Lean.IR.Fam} {n : N} {ok : Bool} {c : Nat} {p : LLVM2Lean.IR.Ptr}
    {aid : N} {base : Z}
    (hm : mem.malloc fam n.toNat 16 ok c = .ok (p, mem')) (hp : p ≠ LLVM2Lean.IR.Ptr.null)
    (hpos : 0 < n.toNat)
    (hle : μ.Le μ') (hι : μ'.ι.blockOf aid = some (p.blk, base))
    (hlog : x'.log = fun a => if a = aid then some ⟨base, n, Equiv.Whole.GlueF4.mallocAlign⟩ else x.log a)
    (hg : globals x'.st = globals x.st) :
    Exact3V q V μ x mem → Exact3V q V μ' x' mem' := by
  intro h3
  obtain ⟨-, hnone, ⟨a, hnew⟩, hold, -, -⟩ := Mem.malloc_fresh hm hp
  refine exactV_extend q (fun _ h => h) hle (fun b k hk => ?_) hlog hg
    ⟨p.blk, _, hι, hnew, .inl rfl, .inl ?_⟩ ?_ h3
  · have hb : b ≠ p.blk := by rintro rfl; rw [hnone] at hk; cases hk
    exact ⟨k, by rw [hold b hb]; exact hk, rfl⟩
  · intro al hal' hd
    simp only [Equiv.Whole.GlueF4.mallocAlign]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hal'
    rcases hal' with rfl | rfl | rfl | rfl <;> decide
  · intro b k' fam' hk' hkind' hlive
    by_cases hb : b = p.blk
    · subst hb; rw [hnew] at hk'; cases hk'; exact hpos
    · rw [hold b hb] at hk'
      exact h3.2.2 b k' fam' hk' hkind' hlive

/-- **`alloca`** with `AllocSzOkE`'s size: off `vecPadD`, `V` is unchanged; at a `vecPadD` type
`aid` joins `V` and Vellvm's logged size is at most LLVM2Lean's block. -/
theorem exactV_step_alloca (q : mcfg dtyp) {V : N → Prop} {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {size al c : Nat} {sd : Bool} {p : LLVM2Lean.IR.Ptr} {aid : N} {base : Z}
    {d : definition dtyp (cfg dtyp)} {blk : block dtyp} {iid : instr_id} {t : dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {n : N}
    (hm : mem.alloca size al sd c = .ok (p, mem'))
    (hle : μ.Le μ') (hι : μ'.ι.blockOf aid = some (p.blk, base))
    (hd : d ∈ q.m_definitions) (hb : blk ∈ (df_instrs d).blks)
    (hi : ((iid, INSTR_Alloca t anns), md) ∈ blk.blk_code)
    (hsz : size = (n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∨
      (vecPadD t = true ∧ (n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ≤ size))
    (hal : (∀ a ∈ [1, 2, 4, 8], a ∣ al → a ∣ (Equiv.Whole.RunHypF3.declAlign t anns).toNat) ∨
      (Vellvm.Semantics.Attributes.explicit_alignment anns = none ∧
        ∃ u, Equiv.Bridge.toTy? t = some u ∧ al = u.prefAlign))
    (hlog : x'.log = fun a => if a = aid then
      some ⟨base, n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
        Equiv.Whole.RunHypF3.declAlign t anns⟩ else x.log a)
    (hg : globals x'.st = globals x.st) :
    Exact3V q V μ x mem →
      Exact3V q (fun a => V a ∨ (a = aid ∧ vecPadD t = true)) μ' x' mem' := by
  intro h3
  obtain ⟨-, -, ⟨a, hnew⟩, -⟩ := Mem.alloca_fresh hm
  have hF := alloca_fixedFwd hm
  have hH := alloca_heapAliveBack hm
  refine exactV_extend q (fun _ h => .inl h) hle hF hlog hg ⟨p.blk, _, hι, hnew, ?_, ?_⟩ ?_ h3
  · rcases hsz with h | ⟨hv, h⟩
    · exact .inl h
    · exact .inr ⟨.inr ⟨rfl, hv⟩, h⟩
  · rcases hal with h | ⟨hea, u, hu, hau⟩
    · exact .inl h
    · exact .inr (.inr ⟨by simp [hlog], d, blk, iid, t, anns, md, u, hd, hb, hi, hea, rfl, hu, hau⟩)
  · intro b k' fam' hk' hkind' hlive
    obtain ⟨k, hk0, hf, hl⟩ := hH b k' fam' hk' hkind' hlive
    have h1 : k.size = k'.size := congrArg Fixed.size hf
    have h2 : k.kind = k'.kind := congrArg Fixed.kind hf
    rw [← h1]; exact h3.2.2 b k fam' hk0 (h2.trans hkind') hl

end Equiv.Whole.UBFreeF4ConverseExactE
