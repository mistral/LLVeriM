import Equiv.Whole.HeapF6
import Equiv.Ops.HeapCallAddrs
import Equiv.Whole.WalkOkF6

/-!
# F6's `malloc` and `free` call steps

The per-instruction layer over `HeapF6`, in the shape of `MemIntrF6Set.memset_step6`: LLVM2Lean's
call of the `malloc`/`free` declaration runs (`HeapSite.mallocSite_run`/`freeSite_close`), Vellvm's
handler answers, and `MemF6`, `WalkOkF6.LocalsLive6` and `GlobalsLive4` hold after. They are the F6
counterparts of `MallocSim4.mallocSite_core4` and `FreeSim4.freeSite_core4` without the `CodeSim4`
wrapper; the full `OtherIntrStep6` (`WalkStepF6`) consumes them once its generic code route exists.

* `malloc_step6`: LLVM2Lean's oracle answers the placement with Vellvm's next address `c`
  (`PlaceOk`, so LLVM2Lean's block sits where Vellvm's does, `malloc_eq_vellvm`); the map grows by
  the fresh allocation and `x` is bound to the related pointers.
* `free_step6`: `free` of the start of a mapped `malloc` block, at the same map.

Rule 6 (`HeapF6StepExamples`): the placement answer must be `c` (`PlaceOk`'s `c ≠ 1` mutation is
`F6Oracle.not_ok_place_one`), and a `free` whose Vellvm heap entry is missing is UB, not a step.
-/

namespace Equiv.Whole.RelF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.RawIdMaps Equiv.Sim.VInstr
open Equiv.Bridge (MemMap PtrMap VState VPtr ValRel)
open Equiv.Ops (runMemE blockPtr)
open Equiv.Ops.HeapSite (PlainActs NofreeYoung EnvPlain)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 MetaKeep4)
open LLVM2Lean.IR (Mem BlockMeta BlockId Ptr Fam Env Val Module St Who Ret M Decl DeclId Ty FnAttrs)
open FVM (Orc)
open Equiv.Whole.WalkOkF6 (StackPtr6 LivePtr6 LocalsLive6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## `LocalsLive6` across the heap steps

`WalkOkF6.LocalsLive6`'s forms of `LocalsLive4.mono`, `add_heap_extend` and `free`. A `StackPtr6`
names a non-heap record, which `MetaKeep4` keeps exactly; it has no frame conjunct, so no frame
premise is needed. -/

theorem livePtr6_mono {μ μ' : MemMap} {m m' : Mem} {p : VPtr} {wild : Bool}
    (h : LivePtr6 μ m p wild) (hle : μ.Le μ') (hmeta : MetaKeep4 m m') : LivePtr6 μ' m' p wild := by
  cases wild
  all_goals
    rcases h with h | h | h | h
    · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hh, hp⟩ := h
      have hk' := hmeta.nonheap hk (fun fam e => by rw [hs] at e; cases e)
      exact .inl ⟨addr, aid, b, base, k, rfl, hle.ι _ _ hb, hk', hs, hh, fun o => hle.pad ▸ hp o⟩
    · obtain ⟨addr, aid, b, base, k, fam, rfl, hb, hk, hs, hp⟩ := h
      rcases hmeta b k hk with h' | ⟨-, k', -, hk', hkk⟩
      · exact .inr (.inl ⟨addr, aid, b, base, k, fam, rfl, hle.ι _ _ hb, h', hs,
          fun o => hle.pad ▸ hp o⟩)
      · exact .inr (.inl ⟨addr, aid, b, base, k', fam, rfl, hle.ι _ _ hb, hk', hkk.trans hs,
          fun o => hle.pad ▸ hp o⟩)
    · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl, hh, hp⟩ := h
      have hk' := hmeta.nonheap hk (fun fam e => by rcases hs with hs | hs <;> rw [hs] at e <;> cases e)
      exact .inr (.inr (.inl ⟨addr, aid, b, base, k, rfl, hle.ι _ _ hb, hk', hs, hl, hh,
        fun o => hle.pad ▸ hp o⟩))
    · exact .inr (.inr (.inr h))

/-- **`LocalsLive6` is monotone** under `μ ≤ μ'` and `MetaKeep4` (`LocalsLive4.mono` without its
frame premise). -/
theorem localsLive6_mono {μ μ' : MemMap} {m m' : Mem} {ex : Option local_id} {l : local_env}
    {ρ : Env} {wild : Bool} (h : LocalsLive6 μ m ex l ρ wild) (hle : μ.Le μ') (hmeta : MetaKeep4 m m') :
    LocalsLive6 μ' m' ex l ρ wild :=
  ⟨fun x v hx hex p hp => livePtr6_mono (h.1 x v hx hex p hp) hle hmeta, h.2⟩

/-- **`malloc`'s result** (`LocalsLive4.add_heap_extend` at F6). -/
theorem localsLive6_add_heap_extend {μ : MemMap} {m m' : Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {w : Val} {wild : Bool} (h : LocalsLive6 μ m ex l ρ wild) {aid : N}
    {b : BlockId} {addr : Z} {n : Nat} (hle : μ.Le (μ.extend aid b addr n)) (hmeta : MetaKeep4 m m')
    {k : BlockMeta} {fam : Fam} (hk : m'.meta? b = some k) (hkind : k.kind = .heap fam)
    (hpad : ∀ o, μ.pad b o = false) (hw : Equiv.Whole.RelF3.valNoprov w = false) (x : local_id) :
    LocalsLive6 (μ.extend aid b addr n) m' ex
      (Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l) (ρ.push w) wild := by
  have h' := localsLive6_mono h hle hmeta
  have hx : ∀ y u, Maps.lookup y (Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l) =
      some u → ex ≠ some y → ∀ p, Equiv.Sim.InstrF3.PtrIn p u → LivePtr6 (μ.extend aid b addr n) m' p wild := by
    intro y u hy hey p hp
    rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy
      rw [Equiv.Sim.InstrF3.ptrIn_vptr hp]
      have hH : Equiv.Sim.LocalsLive4.HeapPtr (μ.extend aid b addr n) m' (addr, some [aid]) :=
        ⟨addr, aid, b, addr, k, fam, rfl, by simp [MemMap.extend], hk, hkind, hpad⟩
      cases wild
      · exact .inr (.inl hH)
      · exact .inr (.inl hH)
    · simp only [hxy, ite_false] at hy; exact h'.1 y u hy hey p hp
  cases wild
  · refine ⟨hx, fun u hu => ?_⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h'.2 u hu
    · exact hw
  · exact ⟨hx, trivial⟩

/-- **`Mem.free` keeps `LocalsLive6`** (`LocalsLive4.free` at F6): every record keeps its kind, a
non-heap one exactly. -/
theorem localsLive6_free {μ : MemMap} {m m' : Mem} {ex : Option local_id} {l : local_env}
    {ρ : Env} {wild : Bool} (h : LocalsLive6 μ m ex l ρ wild) {fam : Fam} {p : Ptr}
    (hL : m.free fam (.val p) = .ok m') : LocalsLive6 μ m' ex l ρ wild := by
  by_cases hp : p = Ptr.null
  · subst hp; rw [LLVM2Lean.IR.Mem.free_null] at hL; cases hL; exact h
  obtain ⟨k0, hk0, -, -, hkind0, rfl⟩ := LLVM2Lean.IR.Mem.free_eq_ok hL hp
  refine localsLive6_mono h (MemMap.Le.refl μ) (MetaKeep4.of_kind fun b k hb => ?_)
  unfold LLVM2Lean.IR.Mem.setLive
  rw [LLVM2Lean.IR.Mem.meta?_modifyMeta]
  by_cases he : p.blk = b
  · subst he; rw [hk0] at hb; cases hb
    exact ⟨{ k0 with live := .freed }, by simp [hk0], rfl, fun hn => absurd hkind0 (hn fam)⟩
  · simp only [he, ite_false]; exact ⟨k, hb, rfl, fun _ => rfl⟩

section Step
variable [Who]

/-- **F6's `malloc` call step** (module docstring). `hans`: LLVM2Lean's placement read is answered
with Vellvm's next address `c` (`F6.Rq6`'s `.place` request, `oracleOf6`), `hplace` the
`PlaceOk` that `¬ F6.BadPlace` gives, `hna` that Vellvm's fresh allocation is not `argv`'s. -/
theorem malloc_step6 {μ : MemMap} {σ : VState} {m : Module} {genv} {ex : Option local_id}
    {l : local_env} {ρ : Env} (gs) (s : St) (o : Orc)
    (hM : MemF6 μ σ s.mem) (hL : LocalsLive6 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (sz : positive) (xv : Vellvm.Numeric.Integers.bit_int sz) (nb : BitVec 64)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz xv).toInt.toNat) (hpos : 0 < nb.toNat)
    (hmax : nb.toNat < Mem.maxAlloc)
    (d : DeclId) (dc : Decl) (tys : List Ty) (site : FnAttrs)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hok : o.int (FVM.HasTicks.tick s .int) ≠ 1) {c : Int}
    (hc : c = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt)
    (hplace : F6.PlaceOk σ nb.toNat F6.mallocAlignL c)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    (hans : o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int) = c.toNat)
    (x : local_id) :
    ∃ (s' : St) (σ' : VState) (q : Ptr) (aid : N) (addr : Z),
      (Module.call {} m ⟨.decl d, [.int 64 (.val nb)], tys, site⟩ : M Ret).run o s =
        .ret [] (.ok (.ret (.ptr (.val q))), s') ∧
      runMemE (handle_malloc [.DVALUE_I sz xv] 8) σ = .raise_ret (σ', (addr, some [aid])) ∧
      μ.Le (μ.extend aid q.blk addr nb.toNat) ∧
      MemF6 (μ.extend aid q.blk addr nb.toNat) σ' s'.mem ∧
      LocalsLive6 (μ.extend aid q.blk addr nb.toNat) s'.mem ex
        (Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l) (ρ.push (.ptr (.val q))) ∧
      GlobalsLive4 (μ.extend aid q.blk addr nb.toNat) m genv s' ∧
      ValRel (μ.extend aid q.blk addr nb.toNat).ι Equiv.Ops.ptrT
        (Equiv.Ops.vptr (addr, some [aid])) (.ptr (.val q)) ∧
      PlainActs s'.acts := by
  obtain ⟨m', -, hL', -⟩ := malloc_eq_vellvm hM hplace hmax
  have hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int)) =
      .ok (⟨s.mem.blocks.size, 0, []⟩, m') := by rw [hans]; exact hL'
  obtain ⟨s', hmc, hm, hac, -, -, -⟩ := Equiv.Ops.HeapSite.mallocSite_run m d dc nb tys site o s
    _ m' hd hb hrep hat hpa (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hok hmax hM.inv.wf.nonnull hr
  have haddrs : s'.addrs = s.addrs := Equiv.Ops.HeapSite.mallocSite_run_addrs m d dc nb tys site o s
    _ m' hd hb hrep hat hpa (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hok hmax hM.inv.wf.nonnull hr hmc
  obtain ⟨σ', v, hv⟩ : ∃ σ' v, runMemE (handle_malloc [.DVALUE_I sz xv] 8) σ = .raise_ret (σ', v) := by
    rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes]; exact ⟨_, _, rfl⟩
  obtain ⟨aid, addr, -, rfl, hqn, hle, hM', hval⟩ :=
    memF6_malloc hM gs hpad sz xv nb.toNat hn hpos hmax hc hplace hna hv hL'
  obtain ⟨-, hfresh, ⟨a, hk0⟩, hother, -, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hL' hqn
  have hmeta : ∀ b k, s.mem.meta? b = some k → m'.meta? b = some k := fun b k hk => by
    have hne : b ≠ s.mem.blocks.size := fun he => by
      rw [he] at hk; rw [hfresh] at hk; cases hk
    rw [hother b hne]; exact hk
  have hpq : ∀ o, μ.pad s.mem.blocks.size o = false := fun o => by
    cases hp : μ.pad s.mem.blocks.size o
    · rfl
    · obtain ⟨k, hk, -⟩ := hM.padG _ _ hp
      rw [hfresh] at hk; cases hk
  refine ⟨s', σ', _, aid, addr, hmc, hv, hle, hm ▸ hM', ?_, ?_, hval, hac ▸ hplain⟩
  · rw [hm]
    exact localsLive6_add_heap_extend hL hle (MetaKeep4.of_eq hmeta) hk0 rfl hpq (by simp [Equiv.Whole.RelF3.valNoprov]) x
  · exact hG.mono hle (MetaKeep4.of_eq (hm ▸ hmeta)) (by rw [haddrs])

/-- **F6's `free` call step** (module docstring): `free` of the start of the `malloc` block `b` that
`aid` maps to (`hroot`: Vellvm's heap entry at `addr` roots at `aid`), with `HeapSite.freeSite_close`'s
premises. `μ` is unchanged; `MemF6` is `memF6_free`'s. -/
theorem free_step6 {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {genv} {ex : Option local_id}
    {l : local_env} {ρ : Env} (gs) (s : St) (o : Orc)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hL : LocalsLive6 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (a : BitVec 64) (m' : Mem)
    (hyoung : NofreeYoung s.acts b) (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : -2 ^ 64 < addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hapos : 0 < addr.toInt)
    (hD4 : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    (hfam : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → fam = .malloc)
    (d : DeclId) (dc : Decl) (tys : List Ty) (site : FnAttrs)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hnf : (dc.attrs.meet site).nofree = false)
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hp : (LLVM2Lean.IR.PPtr.val (blockPtr b addr base)).addr? s.mem = some a)
    (hr : s.mem.free .malloc (.val (blockPtr b addr base)) = .ok m') :
    ∃ (s' : St) (σ' : VState),
      (Module.call {} m ⟨.decl d, [.ptr (.val (blockPtr b addr base))], tys, site⟩ : M Ret).run
          o s = .ret [] (.ok (.ret .unit), s') ∧
      runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) σ = .raise_ret (σ', ()) ∧
      MemF6 μ σ' s'.mem (Ad := Ad) ∧ LocalsLive6 μ s'.mem ex l ρ ∧ GlobalsLive4 μ m genv s' ∧
      PlainActs s'.acts := by
  have hb0 : b ≠ 0 := hM.inv.rel.inj.1 aid b base hι
  have hqn : blockPtr b addr base ≠ Ptr.null := fun h' => hb0 (congrArg Ptr.blk h')
  obtain ⟨s', σ', hmc, hm, hac, -, -, -, hv, hinv, hpl'⟩ :=
    Equiv.Ops.HeapSite.freeSite_close μ gs σ m d dc addr aid b base a tys site o s m'
      hM.inv hpad hplain hyoung hι hoff hapos hD4 hroot hfam hd hb hrep hat hnf hpa ht hp hr
  have hfam' : ∀ k fam, s.mem.fixedOf (blockPtr b addr base).blk = some k →
      k.kind = .heap fam → fam = .malloc := by
    intro k fam hk hkind
    simp only [LLVM2Lean.IR.Mem.fixedOf, Option.map_eq_some_iff] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    exact hfam k' fam hk' hkind
  have haddrs : s'.addrs = s.addrs := Equiv.Ops.HeapSite.freeSite_run_addrs m d dc
    (blockPtr b addr base) a tys site o s m' hd hb hrep hat hpa
    (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hp
    (by
      intro h0; subst h0
      exact Equiv.Ops.addrOf_ne_zero_of_free hM.inv.wf hb0 hr
        (by rw [← LLVM2Lean.IR.PPtr.addr?_val]; exact hp)) hqn
    (Equiv.Ops.HeapSite.hff_of_plain hplain hnf hyoung _) (Equiv.Ops.HeapSite.hcut_of_plain hplain _ b)
    hfam' hr hmc
  have h0 : addr.toInt ≠ 0 := by omega
  obtain ⟨ps, hl⟩ : ∃ ps, Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) = some ps := by
    cases hl0 : Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) with
    | none =>
      obtain ⟨e, he⟩ := Equiv.Ops.runMemE_free_none σ addr (some [aid]) h0 hl0
      rw [he] at hv; cases hv
    | some ps => exact ⟨ps, rfl⟩
  refine ⟨s', σ', hmc, hv, hm ▸ memF6_free hM hinv hqn hv hr h0 hl hι (hroot ps hl), hm ▸ localsLive6_free hL hr,
    hG.mono (MemMap.Le.refl μ) (hm ▸ (Equiv.Sim.CodeSim4.RecKeep4.metaKeep4
      (Equiv.Sim.FreeSim4.recKeep4_free hM.inv.heapNotDead hqn hr))) (by rw [haddrs]), hpl'⟩

end Step

end Equiv.Whole.RelF6
