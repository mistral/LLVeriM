import Equiv.Ops.MainEntryF4
import Equiv.Ops.MemAgg
import Equiv.Sim.VMainF1
import Equiv.Ops.MemInvInitLoop
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr Equiv.Ops.MainEntryF4 Vellvm.Utils.ListUtil
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV


/-!
# `@main`'s entry for F4 modules: the allocation phases

The allocation table `Tab` and the invariant `AInv` (`EntryInv`, every byte's allocation id
issued, the table), preserved by each binding `alloca` (`Tab.allocBind`); the declaration loop
(`decls_run`, intrinsics skipped) and the globals' allocation loop (`globals_alloc_run`). Each
table entry is a positive, aligned address in a block of its own allocation id, owning the
type's store-size bytes and nothing else.
-/

namespace Equiv.Ops.MainEntryF4
set_option linter.unusedSimpArgs false

/-- `n` bytes from `addr` are present and carry allocation id `aid`. -/
def Owns (σ : Equiv.Bridge.VState) (addr : Z) (aid : N) (n : Nat) : Prop :=
  ∀ i < n, ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + i)) = some (mb, some aid)

/-- `addr` is a multiple of `dt`'s preferred alignment (`alignTo` leaves it unchanged). -/
def Aligned (addr : Z) (dt : dtyp) : Prop :=
  LLVM2Lean.IR.alignTo addr.toInt.toNat (dtyp_alignment dt).preferred_alignment.toNat = addr.toInt.toNat

/-- **The allocation table** `L` (names with their types) in state `s`: each name is bound to a
pointer `(addr, some [aid])` with `addr` positive and aligned, `aid` already issued, and the
type's store-size bytes from `addr` owned by `aid`; names outside `L` are unbound; distinct names
have distinct allocation ids. -/
def Tab (s : FusedS) (L : List (raw_id × dtyp)) : Prop :=
  (∀ p ∈ L, ∃ addr aid, Maps.lookup p.1 s.2.2 = some (Equiv.Ops.vptr (addr, some [aid])) ∧ 0 < addr.toInt ∧
      Aligned addr p.2 ∧ aid.toNat ≤ s.1.state_provenance.toNat ∧
      Owns s.1 addr aid (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp p.2).toNat) ∧
  (∀ x, x ∉ L.map Prod.fst → Maps.lookup x s.2.2 = none) ∧
  (∀ p1 ∈ L, ∀ p2 ∈ L, ∀ a1 a2 aid, Maps.lookup p1.1 s.2.2 = some (Equiv.Ops.vptr (a1, some [aid])) →
      Maps.lookup p2.1 s.2.2 = some (Equiv.Ops.vptr (a2, some [aid])) → p1.1 = p2.1) ∧
  (∀ p ∈ L, ∀ addr aid, Maps.lookup p.1 s.2.2 = some (Equiv.Ops.vptr (addr, some [aid])) →
      ∀ z mb, read_byte_raw_mem (Equiv.Ops.memV s.1) z = some (mb, some aid) →
        addr.toInt ≤ z.toInt ∧ z.toInt < addr.toInt + (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp p.2).toNat)

/-- Every byte in memory carries an allocation id already issued. -/
def AidBound (σ : Equiv.Bridge.VState) : Prop :=
  ∀ z mb a, read_byte_raw_mem (Equiv.Ops.memV σ) z = some (mb, some a) → a.toNat ≤ σ.state_provenance.toNat

/-- `loop_monad` with an invariant indexed by the processed prefix. -/
theorem TopRet.loop_pre {A B : Type} (f : A → MCFGtop B) (l : List A) (I : List A → FusedS → Prop)
    (hstep : ∀ pre a post, pre ++ a :: post = l → ∀ s, I pre s → ∃ s' b, TopRet (f a) s s' b ∧ I (pre ++ [a]) s') :
    ∀ s, I [] s → ∃ s', TopRet (Vellvm.Utils.ListUtil.loop_monad f l) s s' () ∧ I l s' := by
  suffices H : ∀ rest pre s, pre ++ rest = l → I pre s →
      ∃ s', TopRet (Vellvm.Utils.ListUtil.loop_monad f rest) s s' () ∧ I l s' from
    fun s hs => H l [] s rfl hs
  intro rest
  induction rest with
  | nil => intro pre s he hs; simp at he; subst he
           exact ⟨s, by simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () s, hs⟩
  | cons a rest ih =>
    intro pre s he hs
    obtain ⟨s1, b, h1, hs1⟩ := hstep pre a rest he s hs
    obtain ⟨s2, h2, hs2⟩ := ih (pre ++ [a]) s1 (by simp [he]) hs1
    exact ⟨s2, by simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.seq h1 h2, hs2⟩

theorem next_key_aligned {A : Type} (mem : IM.t A) (dt : dtyp) :
    Aligned (next_key_with_alignment mem (dtyp_alignment dt).preferred_alignment) dt := by
  unfold Aligned next_key_with_alignment
  have e : ∀ x : N, (Z.of_N (Vellvm.Semantics.Handlers.Memory.pad_to (dtyp_alignment dt).preferred_alignment x)).toInt.toNat =
      LLVM2Lean.IR.alignTo x.toNat (dtyp_alignment dt).preferred_alignment.toNat := by
    intro x
    rw [Equiv.Bridge.Num.Z_of_N_toInt, Int.toNat_natCast]
    exact Equiv.Ops.pad_to_toNat _ _
  split <;> rw [e, LLVM2Lean.IR.alignTo_alignTo]


theorem alloc_bytes_len (dt : dtyp) :
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes dt))).length =
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by
  rw [Equiv.Ops.AllocaAux.bytes_eq]; simp

/-- Reading the state after the top-level `alloca`. -/
theorem read_alloc (σ : Equiv.Bridge.VState) (aid : N) (addr : Z) (bytes) (z : Z) :
    read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack
      { state_memory_stack := σ.state_memory_stack, state_provenance := aid } aid addr bytes)) z =
      if h : addr.toInt ≤ z.toInt ∧ z.toInt < addr.toInt + bytes.length then
        some (bytes[(z.toInt - addr.toInt).toNat]'(by omega), some aid)
      else read_byte_raw_mem (Equiv.Ops.memV σ) z := by
  split
  · rename_i h
    have hz : z = Z.ofInt (addr.toInt + ((z.toInt - addr.toInt).toNat : Nat)) := by
      apply Z.toInt_inj; rw [Z.toInt_ofInt]; omega
    conv => lhs; rw [hz]
    exact Equiv.Bridge.read_allocStack_in _ aid addr bytes _ (by omega)
  · rename_i h
    refine Equiv.Bridge.read_allocStack_out _ aid addr bytes z ?_
    intro j hj he; apply h; subst he; rw [Z.toInt_ofInt]; omega


/-- The state after a top-level `alloca dt 1` binding `x` (`allocate_global`'s and
`allocate_declaration`'s step). -/
def allocBind (s : FusedS) (x : raw_id) (dt : dtyp) : FusedS :=
  let aid := next_provenance s.1.state_provenance
  let addr := next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory (dtyp_alignment dt).preferred_alignment
  (Equiv.Bridge.VState.allocStack { state_memory_stack := s.1.state_memory_stack, state_provenance := aid } aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes dt))),
    (s.2.1, Maps.add x (Equiv.Ops.vptr (addr, some [aid])) s.2.2))

theorem allocBind_prov (s : FusedS) (x dt) :
    (allocBind s x dt).1.state_provenance.toNat = s.1.state_provenance.toNat + 1 :=
  Equiv.Bridge.Num.N_succ_toNat _

theorem AidBound.allocBind {s : FusedS} (h : AidBound s.1) (x dt) : AidBound (allocBind s x dt).1 := by
  intro z mb a hz
  rw [allocBind_prov]
  unfold MainEntryF4.allocBind at hz; simp only at hz
  rw [read_alloc] at hz
  split at hz
  · cases hz; exact Nat.le_of_eq (Equiv.Bridge.Num.N_succ_toNat _)
  · have := h z mb a hz; omega

/-- **`Tab` across one binding allocation.** -/
theorem Tab.allocBind {s : FusedS} {L : List (raw_id × dtyp)} (h : Tab s L) (hb : AidBound s.1)
    (x : raw_id) (dt : dtyp) (hx : x ∉ L.map Prod.fst) :
    Tab (allocBind s x dt) (L ++ [(x, dt)]) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold MainEntryF4.allocBind
  simp only
  have haidv : (next_provenance s.1.state_provenance).toNat = s.1.state_provenance.toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  generalize next_provenance s.1.state_provenance = aid at haidv ⊢
  have hnk := Equiv.Ops.AllocaAux.next_key_fresh s.1.state_memory_stack.Memory_stack_memory (dtyp_alignment dt).preferred_alignment
  have hpos := Equiv.Sim.VMainF1.next_key_pos s.1.state_memory_stack.Memory_stack_memory (dtyp_alignment dt).preferred_alignment
  have hali := next_key_aligned s.1.state_memory_stack.Memory_stack_memory dt
  generalize next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory (dtyp_alignment dt).preferred_alignment = addr at hnk hpos hali ⊢
  have hp : (Equiv.Bridge.VState.allocStack { state_memory_stack := s.1.state_memory_stack, state_provenance := aid } aid addr
      (concat_acc (repeatN 1 (generate_poison_bytes dt)))).state_provenance.toNat = s.1.state_provenance.toNat + 1 := haidv
  have hlen := alloc_bytes_len dt
  have hrd : ∀ z, read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack { state_memory_stack := s.1.state_memory_stack, state_provenance := aid } aid addr
      (concat_acc (repeatN 1 (generate_poison_bytes dt))))) z =
      if h : addr.toInt ≤ z.toInt ∧ z.toInt < addr.toInt + (concat_acc (repeatN 1 (generate_poison_bytes dt))).length then
        some ((concat_acc (repeatN 1 (generate_poison_bytes dt)))[(z.toInt - addr.toInt).toNat]'(by omega), some aid)
      else read_byte_raw_mem (Equiv.Ops.memV s.1) z := fun z => read_alloc _ _ _ _ z
  have hg : ∀ y, Maps.lookup y (Maps.add x (Equiv.Ops.vptr (addr, some [aid])) s.2.2) = if x = y then some (Equiv.Ops.vptr (addr, some [aid])) else Maps.lookup y s.2.2 :=
    fun y => Equiv.Sim.RMLaw.lookup_add y x _ s.2.2
  -- old present bytes are outside the new range
  have hfree : ∀ z mb, read_byte_raw_mem (Equiv.Ops.memV s.1) z = some mb → ¬ (addr.toInt ≤ z.toInt) := by
    intro z mb hz hle
    have := hnk (z.toInt - addr.toInt).toNat
    rw [show Z.ofInt (addr.toInt + ((z.toInt - addr.toInt).toNat : Nat)) = z by
      apply Z.toInt_inj; rw [Z.toInt_ofInt]; omega] at this
    unfold read_byte_raw_mem at hz; rw [this] at hz; cases hz
  -- old bindings have old aids
  have hold : ∀ p ∈ L, ∀ a' aid', Maps.lookup p.1 s.2.2 = some (Equiv.Ops.vptr (a', some [aid'])) → aid'.toNat ≤ s.1.state_provenance.toNat := by
    intro p hpL a' aid' hl
    obtain ⟨a2, aid2, hl2, -, -, hb2, -⟩ := h1 p hpL
    rw [hl] at hl2; cases hl2; exact hb2
  have hxL : ∀ p ∈ L, x ≠ p.1 := fun p hpL he => hx (he ▸ List.mem_map_of_mem hpL)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hpL
    rcases List.mem_append.1 hpL with hpL | hpL
    · obtain ⟨a', aid', hl, hpos, hal, hle, how⟩ := h1 p hpL
      refine ⟨a', aid', by rw [hg, if_neg (hxL p hpL)]; exact hl, hpos, hal, by dsimp only; omega, ?_⟩
      intro i hi
      obtain ⟨mb, hmb⟩ := how i hi
      exact ⟨mb, by rw [hrd, dif_neg (fun hh => hfree _ _ hmb hh.1)]; exact hmb⟩
    · simp only [List.mem_singleton] at hpL; subst hpL
      refine ⟨addr, aid, by rw [hg, if_pos rfl], hpos, hali, by dsimp only; omega, ?_⟩
      intro i hi; simp only at hi
      have hc : addr.toInt ≤ (Z.ofInt (addr.toInt + i)).toInt ∧ (Z.ofInt (addr.toInt + i)).toInt < addr.toInt + (concat_acc (repeatN 1 (generate_poison_bytes dt))).length := by
        rw [Z.toInt_ofInt]; omega
      exact ⟨_, by rw [hrd, dif_pos hc]⟩
  · intro y hy
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or] at hy
    rw [hg, if_neg (Ne.symm hy.2)]; exact h2 y hy.1
  · intro p1 hp1 p2 hp2 a1 a2 aid' l1 l2
    rw [hg] at l1 l2
    rcases List.mem_append.1 hp1 with m1 | m1 <;> rcases List.mem_append.1 hp2 with m2 | m2
    · rw [if_neg (hxL p1 m1)] at l1; rw [if_neg (hxL p2 m2)] at l2; exact h3 p1 m1 p2 m2 a1 a2 aid' l1 l2
    · simp only [List.mem_singleton] at m2; subst m2
      rw [if_neg (hxL p1 m1)] at l1; simp at l2; obtain ⟨-, rfl⟩ := l2
      have := hold p1 m1 _ _ l1; omega
    · simp only [List.mem_singleton] at m1; subst m1
      rw [if_neg (hxL p2 m2)] at l2; simp at l1; obtain ⟨-, rfl⟩ := l1
      have := hold p2 m2 _ _ l2; omega
    · simp only [List.mem_singleton] at m1 m2; subst m1 m2; rfl
  · intro p hpL a' aid' hl z mb hz
    rw [hg] at hl
    rw [hrd] at hz
    rcases List.mem_append.1 hpL with m | m
    · rw [if_neg (hxL p m)] at hl
      have := hold p m _ _ hl
      split at hz
      · cases hz; omega
      · exact h4 p m a' aid' hl z mb hz
    · simp only [List.mem_singleton] at m; subst m
      simp at hl; obtain ⟨rfl, rfl⟩ := hl
      split at hz
      · rename_i hh; simp only at *; omega
      · have := hb z mb _ hz; omega

theorem not_mem_of_nodup_mid {α : Type _} {A B : List α} {x : α} (h : (A ++ x :: B).Nodup) : x ∉ A := by
  intro hx
  rw [List.nodup_append] at h
  exact h.2.2 x hx x (by simp) rfl

/-- The full invariant of the construction: `EntryInv`, `AidBound` and the table. -/
def AInv (L : List (raw_id × dtyp)) (s : FusedS) : Prop := EntryInv s ∧ AidBound s.1 ∧ Tab s L

theorem AInv.allocBind {L} {s : FusedS} (h : AInv L s) (x dt) (hx : x ∉ L.map Prod.fst) :
    AInv (L ++ [(x, dt)]) (allocBind s x dt) :=
  ⟨EntryInv.gwrite (EntryInv.allocStack h.1 _ _ _ _ rfl) _ _, h.2.1.allocBind x dt, h.2.2.allocBind h.2.1 x dt hx⟩

/-- The table entries a list of declarations contributes: one pointer-typed entry per
non-intrinsic declaration. -/
def declTab (ds : List (declaration dtyp)) : List (raw_id × dtyp) :=
  (ds.filter fun d => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d)).map
    fun d => (dc_name d, DTYPE_Base DTYPE_Pointer)

/-- The table entries of a list of (non-alias) globals. -/
def globTab (gs : List (global dtyp)) : List (raw_id × dtyp) := gs.map fun g => (g.g_ident, g.g_typ)

/-- `VAllocs` chains compose. -/
theorem _root_.Equiv.Ops.VAllocs.append {s s1 s2 : Equiv.Bridge.VState} {ys zs : List AllocE}
    (h1 : VAllocs s ys s1) (h2 : VAllocs s1 zs s2) : VAllocs s (ys ++ zs) s2 := by
  revert h2
  induction h1 with
  | nil => intro h2; simpa using h2
  | cons dt n al hv hrun _ ih => intro h2; exact VAllocs.cons dt n al hv hrun (ih h2)

/-- The binding `alloca` of `allocBind` as a run of the memory handler (`AllocaAux.alloca_run`):
its allocation is `allocE s.1 dt 1 none`. -/
theorem allocBind_run (s : FusedS) (x : raw_id) (dt : dtyp) (hv : dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false) :
    runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt 1 none)) s.1 =
      .raise_ret ((allocBind s x dt).1,
        Equiv.Ops.vptr ((allocE s.1 dt 1 none).2.1, some [(allocE s.1 dt 1 none).1])) :=
  Equiv.Ops.AllocaAux.alloca_run dt 1 none s.1 hv

theorem _root_.Equiv.Ops.VAllocs.snoc_allocBind {σ0 : Equiv.Bridge.VState} {ys : List AllocE} {s : FusedS} (h : VAllocs σ0 ys s.1)
    (x : raw_id) (dt : dtyp) (hv : dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false) :
    VAllocs σ0 (ys ++ [allocE s.1 dt 1 none]) (allocBind s x dt).1 :=
  h.append (VAllocs.cons dt 1 none hv (allocBind_run s x dt hv) (VAllocs.nil _))

/-- **The table against Vellvm's allocations**: `ys[i]` is the allocation (id, address, size) of
the `i`-th table entry, read off the global environment of `s`. -/
def TabRun (s : FusedS) (L : List (raw_id × dtyp)) (ys : List AllocE) : Prop :=
  ys.length = L.length ∧ ∀ py ∈ L.zip ys,
    Maps.lookup py.1.1 s.2.2 = some (Equiv.Ops.vptr (py.2.2.1, some [py.2.1])) ∧
      py.2.2.2 = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp py.1.2).toNat

theorem TabRun.nil (s : FusedS) : TabRun s [] [] := ⟨rfl, by simp⟩

theorem TabRun.allocBind {s : FusedS} {L ys} (h : TabRun s L ys) (x : raw_id) (dt : dtyp)
    (hx : x ∉ L.map Prod.fst) :
    TabRun (allocBind s x dt) (L ++ [(x, dt)]) (ys ++ [allocE s.1 dt 1 none]) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simp [hl], ?_⟩
  rw [List.zip_append hl.symm]
  intro py hpy
  rcases List.mem_append.1 hpy with hpy | hpy
  · obtain ⟨h1, h2⟩ := h py hpy
    refine ⟨?_, h2⟩
    have hne : x ≠ py.1.1 := fun he => hx (by rw [he]; exact List.mem_map_of_mem (List.of_mem_zip hpy).1)
    show Maps.lookup _ (Maps.add x _ s.2.2) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hne]; exact h1
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hpy
    subst hpy
    refine ⟨?_, ?_⟩
    · show Maps.lookup x (Maps.add x _ s.2.2) = _
      rw [lookup_add_self]; rfl
    · show (1 : N).toNat * _ = _
      rw [show (1 : N).toNat = 1 from rfl, Nat.one_mul]

/-- **`allocate_declarations`** under the invariant. -/
theorem decls_run (ds : List (declaration dtyp)) (L : List (raw_id × dtyp)) (s : FusedS) (h : AInv L s)
    (hnd : (L.map Prod.fst ++ (declTab ds).map Prod.fst).Nodup)
    {σ0 : Equiv.Bridge.VState} {ys0 : List AllocE} (hr : TabRun s L ys0) (hva : VAllocs σ0 ys0 s.1) :
    ∃ s', TopRet (allocate_declarations ds) s s' () ∧ AInv (L ++ declTab ds) s' ∧
      ∃ ys, TabRun s' (L ++ declTab ds) ys ∧ VAllocs σ0 ys s'.1 := by
  unfold allocate_declarations
  refine TopRet.loop_pre allocate_declaration ds
    (fun pre s => AInv (L ++ declTab pre) s ∧ ∃ ys, TabRun s (L ++ declTab pre) ys ∧ VAllocs σ0 ys s.1) ?_ s
    (by simp only [declTab, List.filter_nil, List.map_nil, List.append_nil]; exact ⟨h, ys0, hr, hva⟩)
  intro pre d post he s ⟨hs, ys, hr, hva⟩
  unfold allocate_declaration
  cases hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d)
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨allocBind s (dc_name d) (DTYPE_Base DTYPE_Pointer), (), TopRet.seq (TopRet.alloca _ 1 none s rfl) (TopRet.gwrite _ _ _), ?_⟩
    have e : declTab (pre ++ [d]) = declTab pre ++ [(dc_name d, DTYPE_Base DTYPE_Pointer)] := by
      simp [declTab, List.filter_append, hi]
    rw [e, ← List.append_assoc]
    have hx : dc_name d ∉ (L ++ declTab pre).map Prod.fst := by
      intro hm
      have e2 : declTab ds = declTab pre ++ (dc_name d, DTYPE_Base DTYPE_Pointer) :: declTab post := by
        rw [← he]; simp [declTab, List.filter_append, hi]
      rw [e2] at hnd
      simp only [List.map_append, List.map_cons] at hnd hm
      rw [← List.append_assoc] at hnd
      exact not_mem_of_nodup_mid hnd hm
    exact ⟨hs.allocBind _ _ hx, _, hr.allocBind _ _ hx, hva.snoc_allocBind _ _ rfl⟩
  · simp only [ite_true]
    refine ⟨s, (), TopRet.ret () s, ?_⟩
    have e : declTab (pre ++ [d]) = declTab pre := by simp [declTab, List.filter_append, hi]
    rw [e]; exact ⟨hs, ys, hr, hva⟩

/-- **`allocate_globals`** (non-alias, non-void globals) under the invariant. -/
theorem globals_alloc_run (gs : List (global dtyp)) (L : List (raw_id × dtyp)) (s : FusedS) (h : AInv L s)
    (hal : ∀ g ∈ gs, g.g_alias = false) (hv : ∀ g ∈ gs, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hnd : (L.map Prod.fst ++ gs.map (·.g_ident)).Nodup)
    {σ0 : Equiv.Bridge.VState} {ys0 : List AllocE} (hr : TabRun s L ys0) (hva : VAllocs σ0 ys0 s.1) :
    ∃ s', TopRet (allocate_globals gs) s s' () ∧ AInv (L ++ globTab gs) s' ∧
      ∃ ys, TabRun s' (L ++ globTab gs) ys ∧ VAllocs σ0 ys s'.1 := by
  unfold allocate_globals
  refine TopRet.loop_pre allocate_global gs
    (fun pre s => AInv (L ++ globTab pre) s ∧ ∃ ys, TabRun s (L ++ globTab pre) ys ∧ VAllocs σ0 ys s.1) ?_ s
    (by simp only [globTab, List.map_nil, List.append_nil]; exact ⟨h, ys0, hr, hva⟩)
  intro pre g post he s ⟨hs, ys, hr, hva⟩
  have hg : g ∈ gs := by rw [← he]; simp
  refine ⟨allocBind s g.g_ident g.g_typ, (), (allocate_global_step g s hs.1 (hal g hg) (hv g hg)).1, ?_⟩
  have e : globTab (pre ++ [g]) = globTab pre ++ [(g.g_ident, g.g_typ)] := by simp [globTab]
  rw [e, ← List.append_assoc]
  have hx : g.g_ident ∉ (L ++ globTab pre).map Prod.fst := by
    intro hm
    rw [← he] at hnd
    simp only [globTab, List.map_append, List.map_cons, List.map_map, Function.comp_def] at hnd hm
    rw [← List.append_assoc] at hnd
    exact not_mem_of_nodup_mid hnd hm
  exact ⟨hs.allocBind _ _ hx, _, hr.allocBind _ _ hx, hva.snoc_allocBind _ _ (hv g hg)⟩

end Equiv.Ops.MainEntryF4
