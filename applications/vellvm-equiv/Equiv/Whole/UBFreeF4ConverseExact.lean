import Equiv.Whole.UBFreeF4Converse4

/-!
# The step cores for `LogExact ∧ ConstExact ∧ HeapAlivePos`

`converse4_stmt`'s `MidBlockF4` inv is `InvF4 ∧ Exact3`. This file proves, once, how `Exact3`
moves across a step, from step facts discharged on the real step:
* `exact_frame`: a step that adds no log entry (`store`, `free`, a non-alloca instruction,
  `putchar`/`puts`, frame push/pop): every old block keeps its fixed fields (`FixedFwd`) and every
  alive heap block was already an alive heap block (`HeapAliveBack`; `free` only turns `alive`
  into `freed`).
* `exact_malloc`: a `malloc` logging `⟨base, n, mallocAlign⟩` at a fresh `aid`, LLVM2Lean's new
  heap block of size `n > 0` and alignment 16.
* `exact_alloca`: an `alloca` logging `⟨base, n * store size, declAlign t anns⟩`, LLVM2Lean's new
  block of that size, aligned either within the log's small powers of two or at `prefAlign`
  without an explicit `align` (`AlignLCand`'s alloca disjunct, D-0050). `hsz` fails for a
  `vecPad` type (D-0026): the alloca case discharges it under `AllocEndVec`.
-/

namespace Equiv.Whole.UBFreeF4Converse4
open Equiv.Bridge (MemMap)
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
open Equiv.Whole.GlueF4 (GlobalsInv LibTable logG withLogG)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 InvF4)
open Equiv.Whole.UBFreeF4 (AlignLCand BadAlignL BadIntrRange)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open LLVM2Lean.IR (Module Mem St Fixed)

set_option autoImplicit false

/-- The triple carried beside `InvF4`. -/
abbrev Exact3 (q : mcfg dtyp) (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  LogExact q μ x mem ∧ ConstExact q μ x mem ∧ HeapAlivePos mem

/-- Every old block keeps its fixed fields. -/
def FixedFwd (mem mem' : Mem) : Prop :=
  ∀ b k, mem.meta? b = some k → ∃ k', mem'.meta? b = some k' ∧ k'.fixed = k.fixed

/-- An alive heap block of `mem'` was an alive heap block of `mem`, with the same fixed fields. -/
def HeapAliveBack (mem mem' : Mem) : Prop :=
  ∀ b k' fam, mem'.meta? b = some k' → k'.kind = .heap fam → k'.live = .alive →
    ∃ k, mem.meta? b = some k ∧ k.fixed = k'.fixed ∧ k.live = .alive

theorem exact_frame (q : mcfg dtyp) {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    (hle : μ.Le μ') (hF : FixedFwd mem mem') (hH : HeapAliveBack mem mem')
    (hlog : x'.log = x.log) (hg : globals x'.st = globals x.st) :
    Exact3 q μ x mem → Exact3 q μ' x' mem' := by
  rintro ⟨hLE, hCE, hHA⟩
  have hlg : logG q x' = logG q x := by
    funext a; simp only [logG, Equiv.Whole.GlueF4.globalLogE, hlog, hg]
  refine ⟨?_, ?_, ?_⟩
  · intro aid le hl
    rw [hlg] at hl
    obtain ⟨b, k, hb, hk, hsz, hal⟩ := hLE aid le hl
    obtain ⟨k', hk', hf⟩ := hF b k hk
    refine ⟨b, k', hle.ι _ _ hb, hk', ?_, ?_⟩
    · have : k'.size = k.size := congrArg Fixed.size hf
      rw [this, hsz]
    · have : k'.align = k.align := congrArg Fixed.align hf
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

/-- **A new log entry** `e` at a fresh `aid` (the `malloc`/`alloca` cores): the old entries move
along `FixedFwd`, the new one is given by `hnew`. -/
theorem exact_extend (q : mcfg dtyp) {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {aid : N} {e : Equiv.Whole.RunHypF3.LogE}
    (hle : μ.Le μ') (hF : FixedFwd mem mem')
    (hlog : x'.log = fun a => if a = aid then some e else x.log a)
    (hg : globals x'.st = globals x.st)
    (hnew : ∃ b k, μ'.ι.blockOf aid = some (b, e.base) ∧ mem'.meta? b = some k ∧
      k.size = e.size.toNat ∧
      ((∀ al ∈ [1, 2, 4, 8], al ∣ k.align → al ∣ e.align.toNat) ∨ AlignLCand q x' aid e k.align))
    (hHA' : HeapAlivePos mem') :
    Exact3 q μ x mem → Exact3 q μ' x' mem' := by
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
      refine ⟨b, k', hle.ι _ _ hb, hk', ?_, ?_⟩
      · have : k'.size = k.size := congrArg Fixed.size hf
        rw [this, hsz]
      · have : k'.align = k.align := congrArg Fixed.align hf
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

theorem exact_malloc (q : mcfg dtyp) {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {aid : N} {bN : LLVM2Lean.IR.BlockId} {base : Z} {kN : LLVM2Lean.IR.BlockMeta}
    {n : N}
    (hle : μ.Le μ') (hF : FixedFwd mem mem')
    (hH : ∀ b k' fam', mem'.meta? b = some k' → k'.kind = .heap fam' → k'.live = .alive →
      b = bN ∨ ∃ k, mem.meta? b = some k ∧ k.fixed = k'.fixed ∧ k.live = .alive)
    (hι : μ'.ι.blockOf aid = some (bN, base))
    (hk : mem'.meta? bN = some kN) (hsz : kN.size = n.toNat)
    (hal : kN.align = 16) (hpos : 0 < n.toNat)
    (hlog : x'.log = fun a => if a = aid then some ⟨base, n, GlueF4.mallocAlign⟩ else x.log a)
    (hg : globals x'.st = globals x.st) :
    Exact3 q μ x mem → Exact3 q μ' x' mem' := by
  intro h3
  refine exact_extend q hle hF hlog hg ⟨bN, kN, hι, hk, hsz, .inl ?_⟩ ?_ h3
  · intro al hal' hd
    rw [hal] at hd
    simp only [GlueF4.mallocAlign]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hal'
    rcases hal' with rfl | rfl | rfl | rfl <;> decide
  · intro b k' fam' hk' hkind' hlive
    rcases hH b k' fam' hk' hkind' hlive with rfl | ⟨k, hk0, hf, hl⟩
    · rw [hk] at hk'; cases hk'; rw [hsz]; exact hpos
    · have h1 : k.size = k'.size := congrArg Fixed.size hf
      have h2 : k.kind = k'.kind := congrArg Fixed.kind hf
      rw [← h1]; exact h3.2.2 b k fam' hk0 (h2.trans hkind') hl

theorem exact_alloca (q : mcfg dtyp) {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {aid : N} {bN : LLVM2Lean.IR.BlockId} {base : Z} {kN : LLVM2Lean.IR.BlockMeta}
    {d : definition dtyp (cfg dtyp)} {blk : block dtyp} {iid : instr_id} {t : dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {n : N}
    (hle : μ.Le μ') (hF : FixedFwd mem mem') (hH : HeapAliveBack mem mem')
    (hι : μ'.ι.blockOf aid = some (bN, base))
    (hk : mem'.meta? bN = some kN)
    (hd : d ∈ q.m_definitions) (hb : blk ∈ (df_instrs d).blks)
    (hi : ((iid, INSTR_Alloca t anns), md) ∈ blk.blk_code)
    (hsz : kN.size = (n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    (hal : (∀ al ∈ [1, 2, 4, 8], al ∣ kN.align → al ∣ (Equiv.Whole.RunHypF3.declAlign t anns).toNat) ∨
      (Vellvm.Semantics.Attributes.explicit_alignment anns = none ∧
        ∃ u, Equiv.Bridge.toTy? t = some u ∧ kN.align = u.prefAlign))
    (hlog : x'.log = fun a => if a = aid then
      some ⟨base, n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
        Equiv.Whole.RunHypF3.declAlign t anns⟩ else x.log a)
    (hg : globals x'.st = globals x.st) :
    Exact3 q μ x mem → Exact3 q μ' x' mem' := by
  intro h3
  refine exact_extend q hle hF hlog hg ⟨bN, kN, hι, hk, hsz, ?_⟩ ?_ h3
  · rcases hal with h | ⟨hea, u, hu, hau⟩
    · exact .inl h
    · exact .inr (.inr ⟨by simp [hlog], d, blk, iid, t, anns, md, u, hd, hb, hi, hea, rfl, hu, hau⟩)
  · intro b k' fam' hk' hkind' hlive
    obtain ⟨k, hk0, hf, hl⟩ := hH b k' fam' hk' hkind' hlive
    have h1 : k.size = k'.size := congrArg Fixed.size hf
    have h2 : k.kind = k'.kind := congrArg Fixed.kind hf
    rw [← h1]; exact h3.2.2 b k fam' hk0 (h2.trans hkind') hl

end Equiv.Whole.UBFreeF4Converse4
