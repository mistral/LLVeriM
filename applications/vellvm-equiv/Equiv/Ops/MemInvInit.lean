import Equiv.Ops.MemInv

/-!
# `MemInv` at the program entry

`memInv_empty`: `MemInv` between Vellvm's `initial_state` (one empty frame, the globals' frame,
empty memory and heap) and LLVM2Lean's `Mem.empty` (the null block only, no frame) at the empty
map `MemMap.empty pad`, for any padding table. This is the base of the entry invariant; module initialisation then extends it.
-/
namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open LLVM2Lean.IR (Mem Live)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- The empty `MemMap` with the padding table `pad`: no allocation, no size. `MemMap.Le` keeps the
padding fixed, so the entry map carries the module's initialiser padding from the start
(`μ.PadOf (globalTys M gp)` constrains it to D-0027's offsets); the global stores consume it. -/
def MemMap.empty (pad : LLVM2Lean.IR.BlockId → Nat → Bool := fun _ _ => false) : MemMap :=
  ⟨PtrMap.empty, fun _ => 0, pad, fun _ => false⟩

theorem initial_mem_find (a : Z) :
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack (initial_state : VState))) a = none :=
  Std.TreeMap.getElem?_emptyc

theorem initial_heap_lookup (r : Z) :
    Vellvm.Utils.IntMaps.lookup r (heapV (initial_state : VState)) = none :=
  Std.TreeMap.getElem?_emptyc

theorem initial_frames :
    framesV (Memory_stack_frame_stack (state_memory_stack (initial_state : VState))) = [[]] := rfl

theorem memRel_empty (pad) : MemRel (MemMap.empty pad) initial_state Mem.empty where
  inj := ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩
  mapped := fun _ _ _ h => nomatch h
  bytesV := fun a _ _ h => by rw [initial_mem_find] at h; cases h
  bytesL := fun _ _ _ _ _ h => nomatch h
  alive := by
    intro b k hb hk _ _ _
    simp only [Mem.empty, Mem.meta?] at hk
    match b, hk with
    | 0, _ => exact absurd rfl hb
  frames := ⟨[], [], initial_frames, .nil, fun _ h => (nomatch h)⟩
  heap := by
    refine ⟨fun r ps h => ?_, ?_⟩
    · rw [initial_heap_lookup] at h; cases h
    · intro b k fam hk hkind _ _
      simp only [Mem.empty, Mem.meta?] at hk
      match b, hk with
      | 0, hk => cases hk; simp [LLVM2Lean.IR.BlockMeta.null] at hkind

/-- **`MemInv` at the empty states.** -/
theorem memInv_empty (pad) : MemInv (MemMap.empty pad) initial_state Mem.empty where
  rel := memRel_empty pad
  prov := ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
  vframes := by
    refine ⟨fun f hf p hp => ?_, ?_⟩
    · rw [initial_frames] at hf; simp at hf; subst hf; cases hp
    · rw [initial_frames]; simp
  vheap := VHeapBytes.of_heap_empty initial_heap_lookup
  wf := Mem.Wf.empty
  heapNotDead := HeapNotDead.empty
  globs := GlobalsNotHeap.of_heap_empty initial_heap_lookup
  copyStack := CopyStack.empty

/-! ## A global's allocation

`build_global_environment` allocates each declaration, block address and global with Vellvm's
`alloca` while the only frame is the globals' (`Singleton`); LLVM2Lean allocates a frameless
alive block (`allocGlobal`, kind `.global`/`.const`, or `allocFunc`, kind `.func` of size 0). -/

section Global
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)
open LLVM2Lean.IR (BlockId BlockMeta Ptr Kind)

theorem add_all_to_frame_singleton (ks : List VPtr) (M f H) :
    add_all_to_frame ks (mkMemoryStack M (.Singleton f) H) =
      mkMemoryStack M (.Singleton (ks.reverse ++ f)) H := by
  revert f
  induction ks with
  | nil => intro f; rfl
  | cons k ks ih =>
    intro f
    show add_all_to_frame ks (mkMemoryStack M (.Singleton (k :: f)) H) = _
    rw [ih]; simp

theorem allocStack_frames_singleton (s : VState) (aid addr bytes) {g}
    (h : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g) :
    Memory_stack_frame_stack (state_memory_stack (s.allocStack aid addr bytes)) =
      .Singleton ((allocPtrs aid addr bytes.length).reverse ++ g) := by
  unfold VState.allocStack
  simp only
  rw [h]
  rw [show ({ Memory_stack_memory := _, Memory_stack_frame_stack := .Singleton g, Memory_stack_heap := _ } :
    Vellvm.Semantics.Implementations.Memory.Memory_stack) = mkMemoryStack _ (.Singleton g) _ from rfl,
    add_all_to_frame_singleton]

/-- **A global's allocation** (`build_global_environment`'s `alloca` against `allocGlobal` or
`allocFunc`): Vellvm adds poison `bytes` at fresh addresses under a fresh id to its only frame, the
globals'; LLVM2Lean adds an alive frameless block of kind `.global`, `.const` or `.func`, at least
as large as Vellvm's allocation unless it is a code block (size 0 against Vellvm's pointer-sized
slot, `MemRel.bytesV`'s `.func` case). The extended map relates the new states. -/
theorem MemRel.alloc_global {μ : MemMap} {s : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hw : m.Wf) {g : List VPtr} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    (aid : N) (haid : μ.ι.blockOf aid = none) (hvo : μ.vo aid = false) (addr : Z) (bytes : List memory_byte)
    (hpois : ∀ mb ∈ bytes, mb = poison_memory_byte)
    (hfree : ∀ i < bytes.length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (addr.toInt + i)) =
        none)
    {size align c : Nat} {kind : Kind} {u l : Bool} {sp r} {q : Ptr}
    (hL : m.alloc size align kind .alive c u l sp r false = .ok (q, m'))
    (hkind : kind = .global ∨ kind = .const ∨ kind = .func)
    (hsize : bytes.length ≤ size ∨ kind = .func) :
    MemRel (μ.extend aid q.blk addr bytes.length) (s.allocStack aid addr bytes) m' := by
  obtain ⟨x, -, hq, hm'⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok hL
  have hqb : q.blk = m.blocks.size := by rw [hq]
  have hmo : ∀ b, b ≠ q.blk → m'.meta? b = m.meta? b := fun b hb => by
    have : ¬ b = m.blocks.size := by rw [← hqb]; exact hb
    rw [hm', LLVM2Lean.IR.Mem.meta?_push]; simp [this]
  obtain ⟨kq, hkq', hkqs, hkqk, hkql⟩ : ∃ kq : BlockMeta, m'.meta? q.blk = some kq ∧ kq.size = size ∧
      kq.kind = kind ∧ kq.live = .alive :=
    by
      rw [hm', LLVM2Lean.IR.Mem.meta?_push, ite_eq_left_of_eq_true _ _ (eq_true hqb)]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
  have hfq : m.meta? q.blk = none := by
    rw [hqb]; simp [LLVM2Lean.IR.Mem.meta?]
  have hq0 : q.blk ≠ 0 := by rw [hqb]; exact Nat.ne_of_gt hw.nonnull
  have hne : ∀ b k, m.meta? b = some k → b ≠ q.blk := fun b k hk he => by
    rw [he, hfq] at hk; cases hk
  have hby : ∀ b o, m'.byteAt b o = m.byteAt b o := fun b o => by rw [hm']; rfl
  have hfrm : m'.frames = m.frames := by rw [hm']
  have hpq : ∀ o, m'.byteAt q.blk o = LLVM2Lean.IR.Byte.poison := fun o => by
    rw [hby]
    unfold LLVM2Lean.IR.Mem.byteAt
    apply Std.ExtTreeMap.getD_eq_fallback
    intro hmem
    obtain ⟨k, hk, -⟩ := hw.contents _ _ hmem
    rw [hfq] at hk; cases hk
  have hle := MemMap.le_extend haid hvo q.blk addr bytes.length
  have hιx : ∀ x, x ≠ aid → (μ.extend aid q.blk addr bytes.length).ι.blockOf x = μ.ι.blockOf x := fun x hx => by
    simp [MemMap.extend, hx]
  have hsx : ∀ x, x ≠ aid → (μ.extend aid q.blk addr bytes.length).size x = μ.size x := fun x hx => by
    simp [MemMap.extend, hx]
  have hιa : (μ.extend aid q.blk addr bytes.length).ι.blockOf aid = some (q.blk, addr) := by simp [MemMap.extend]
  have hsa : (μ.extend aid q.blk addr bytes.length).size aid = bytes.length := by simp [MemMap.extend]
  have hxa : ∀ x e, μ.ι.blockOf x = some e → x ≠ aid := fun x e hx he => by
    rw [he, haid] at hx; cases hx
  have hoff : ∀ j : Nat, (Z.ofInt (addr.toInt + j)).toInt - addr.toInt = j := fun j => by
    rw [Z.toInt_ofInt]; omega
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g', h6a, h6b, h6c⟩, h7⟩ := hmem
  -- Vellvm has one frame, so LLVM2Lean has none
  rw [hst] at h6a
  have hfs : fs = [] ∧ g' = g := by
    cases fs with
    | nil => simp [framesV] at h6a; exact ⟨rfl, h6a.symm⟩
    | cons _ fs => simp [framesV] at h6a
  obtain ⟨rfl, hgg⟩ := hfs
  rw [hgg] at h6c
  have hmf : m.frames = [] := by
    generalize m.frames = frs at h6b; cases h6b; rfl
  refine ⟨⟨fun x b base hx => ?_, fun x x' b base base' hx hx' => ?_⟩, fun x b base hx => ?_,
    fun a mb aid' ha => ?_, fun x b base k o hx hk hl ho => ?_, fun b k hb0 hk hl hsz hcp => ?_,
    ?_, ?_⟩
  · by_cases hxa' : x = aid
    · subst hxa'; rw [hιa] at hx; cases hx; exact hq0
    · rw [hιx x hxa'] at hx; exact h1.1 x b base hx
  · by_cases e1 : x = aid <;> by_cases e2 : x' = aid
    · rw [e1, e2]
    · subst e1; rw [hιa] at hx; cases hx; rw [hιx x' e2] at hx'
      obtain ⟨k, hk⟩ := h2 x' _ _ hx'; rw [hfq] at hk; cases hk
    · subst e2; rw [hιa] at hx'; cases hx'; rw [hιx x e1] at hx
      obtain ⟨k, hk⟩ := h2 x _ _ hx; rw [hfq] at hk; cases hk
    · rw [hιx x e1] at hx; rw [hιx x' e2] at hx'; exact h1.2 x x' b base base' hx hx'
  · by_cases hxa' : x = aid
    · subst hxa'; rw [hιa] at hx; cases hx; exact ⟨kq, hkq'⟩
    · rw [hιx x hxa'] at hx; obtain ⟨k, hk⟩ := h2 x b base hx
      exact ⟨k, (hmo b (hne b k hk)).trans hk⟩
  · by_cases hin : ∃ j : Nat, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocStack_in s aid addr bytes j hj] at ha
      cases ha
      refine .inr ⟨aid, q.blk, addr, kq, rfl, hιa, hkq', ?_, ?_, fun _ => ?_,
        (fun h => by rw [hkql] at h; cases h), (by rw [hkql]; simp)⟩
      · rw [Z.toInt_ofInt]; omega
      · rw [hoff, hsa]; simpa using hj
      · rw [hoff]; simp only [Int.toNat_natCast]
        split
        · left
          rw [hpois _ (List.getElem_mem hj), hpq]
          exact ByteRel.poison _ 0
        · rename_i hc
          rcases hsize with hs | hs
          · rw [hkqs] at hc; omega
          · rw [hkqk, hs]
    · have hout : ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j) := fun j hj he => hin ⟨j, hj, he⟩
      rw [read_allocStack_out s aid addr bytes a hout] at ha
      rcases h3 a mb aid' ha with ⟨x, e1, hvx⟩ | ⟨x, b, base, k, e1, e2, e3, e4, e5, e6, e7, e8⟩
      · exact .inl ⟨x, e1, hle.vo x hvx⟩
      have hx := hxa x _ e2
      have hb := hne b k e3
      refine .inr ⟨x, b, base, k, e1, (hιx x hx).trans e2, (hmo b hb).trans e3, e4, (by rw [hsx x hx]; exact e5),
        fun hl => ?_, e7, e8⟩
      have := e6 hl
      rw [hby]
      split at this
      · rename_i hc; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact CellRel.mono hle this
      · rename_i hc; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact this
  · by_cases hxa' : x = aid
    · subst hxa'; rw [hιa] at hx; cases hx; rw [hsa] at ho
      exact ⟨_, read_allocStack_in s x addr bytes o ho⟩
    · rw [hιx x hxa'] at hx; rw [hsx x hxa'] at ho
      obtain ⟨k0, hk0⟩ := h2 x b base hx
      have hb := hne b k0 hk0
      rw [hmo b hb] at hk
      obtain ⟨mb, hmb⟩ := h4 x b base k o hx hk hl ho
      refine ⟨mb, ?_⟩
      rw [read_allocStack_out]; · exact hmb
      intro j hj he; rw [he, hfree j hj] at hmb; cases hmb
  · by_cases hb : b = q.blk
    · subst hb; exact ⟨aid, addr, hιa⟩
    · rw [hmo b hb] at hk
      obtain ⟨x, base, hx⟩ := h5 b k hb0 hk hl hsz hcp
      exact ⟨x, base, hle.ι x _ hx⟩
  · refine ⟨[], (allocPtrs aid addr bytes.length).reverse ++ g, ?_, ?_, ?_⟩
    · rw [allocStack_frames_singleton s aid addr bytes hst]; rfl
    · rw [hfrm, hmf]; exact .nil
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨i, -, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp)
        exact .inr ⟨aid, q.blk, addr, rfl, hιa⟩
      · exact GlobalFrame.mono hle.ι hle.vo h6c p hp
  · rw [allocStack_heap]
    obtain ⟨t1, t2⟩ := h7
    refine ⟨fun r ps hr p hp => ?_, fun b k fam hk hkind' hl hsz => ?_⟩
    · obtain ⟨x, b, k, fam, a1, a2, a3, a4, a5⟩ := t1 r ps hr p hp
      exact ⟨x, b, k, fam, a1, hle.ι _ _ a2, (hmo b (hne b k a3)).trans a3, a4, a5⟩
    · by_cases hb : b = q.blk
      · subst hb; rw [hkq'] at hk; cases hk; rw [hkqk] at hkind'
        rcases hkind with h | h | h <;> rw [h] at hkind' <;> cases hkind'
      · rw [hmo b hb] at hk
        obtain ⟨x, r, ps, a1, a2, a3⟩ := t2 b k fam hk hkind' hl hsz
        exact ⟨x, r, ps, hle.ι _ _ a1, a2, a3⟩

/-- `VFrameBytes` across a stack allocation into the only frame (the globals'). -/
theorem VFrameBytes.alloc_singleton {s : VState} (h : VFrameBytes s) (aid : N)
    {g : List VPtr} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    (addr : Z) (bytes : List memory_byte)
    (hfree : ∀ i < bytes.length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (addr.toInt + i)) =
        none) :
    VFrameBytes (s.allocStack aid addr bytes) := by
  have hfs : framesV (Memory_stack_frame_stack (state_memory_stack (s.allocStack aid addr bytes))) =
      [(allocPtrs aid addr bytes.length).reverse ++ g] := by
    rw [allocStack_frames_singleton s aid addr bytes hst]; rfl
  refine ⟨fun f hf p hp => ?_, by rw [hfs]; simp⟩
  rw [hfs] at hf; simp only [List.mem_singleton] at hf; subst hf
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨i, hi, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp)
    exact ⟨aid, bytes[i], rfl, read_allocStack_in s aid addr bytes i hi⟩
  · obtain ⟨aid', mb, ha, hr⟩ := h.bytes g (by rw [hst]; simp [framesV]) p hp
    refine ⟨aid', mb, ha, ?_⟩
    rw [read_allocStack_out]; · exact hr
    intro j hj he; rw [he, hfree j hj] at hr; cases hr

/-- A block allocated by `alloc` of a kind other than `.heap` keeps `HeapNotDead`. -/
theorem HeapNotDead.alloc_notHeap {m m' : Mem} {size align c : Nat} {kind : Kind} {live : Live}
    {u l : Bool} {sp r} {cp : Bool} {q : Ptr} (h : HeapNotDead m)
    (hL : m.alloc size align kind live c u l sp r cp = .ok (q, m'))
    (hkind : ∀ fam, kind ≠ .heap fam) : HeapNotDead m' := by
  obtain ⟨x, -, -, hm'⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok hL
  intro b k fam hk hk'
  rw [hm', LLVM2Lean.IR.Mem.meta?_push] at hk
  split at hk
  · cases hk; exact absurd hk' (hkind fam)
  · exact h b k fam hk hk'

/-- **A global's allocation keeps `MemInv`**, with the extended map explicit (`MemInv.alloc_global`
hides it): the fresh id `aid` maps to LLVM2Lean's block at Vellvm's address `addr`, with Vellvm's
size. Chaining a later step on the same allocation (its initialiser store) needs the entry.
 (`build_global_environment`'s `alloca dt n`, while
Vellvm's only frame is the globals', against LLVM2Lean's `allocGlobal`/`allocFunc`, a frameless
alive block of kind `.global`, `.const` or `.func`): Vellvm's `alloca` returns, and the map
extended by its fresh id relates the new states under `MemInv`, with the returned pointers related.
LLVM2Lean's block must be at least as large as Vellvm's poison bytes unless it is a code block. -/
theorem MemInv.alloc_global_ext (μ : MemMap) (s : VState) (m : Mem) (h : MemInv μ s m)
    {g : List VPtr} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {size al c : Nat} {kind : Kind} {u l : Bool} {sp r} {q : Ptr} {m' : Mem}
    (hL : m.alloc size al kind .alive c u l sp r false = .ok (q, m'))
    (hkind : kind = .global ∨ kind = .const ∨ kind = .func)
    (hsize : n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat ≤ size ∨
      kind = .func) :
    ∃ s' aid addr, runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s =
        .raise_ret (s', vptr (addr, some [aid])) ∧ μ.ι.blockOf aid = none ∧ μ.vo aid = false ∧
        q = ⟨q.blk, 0, []⟩ ∧
        MemInv (μ.extend aid q.blk addr
          (n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat)) s' m' := by
  rw [AllocaAux.alloca_run dt n align s hv, AllocaAux.bytes_eq]
  have haid := h.prov.fresh
  have hvo := h.prov.fresh_vo
  have hnf := frames_not_fresh h.rel h.prov h.vframes
  have hnx : (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance).toNat =
      s.state_provenance.toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  have hnew : ∀ a mb, read_byte_raw_mem (memV s) a ≠
      some (mb, some (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)) :=
    fun a mb hb => by
      rcases h.rel.bytesV a mb _ hb with ⟨aid, e1, hv⟩ | ⟨aid, b, base, k, e1, e2, -⟩
      · cases e1; have := hv.1; rw [h.prov.fresh_vo] at this; cases this
      · cases e1
        rw [haid] at e2; cases e2
  have hvh := h.vheap
  have hgl := h.globs
  have hvf := h.vframes
  have hprov := h.prov
  have hfrq : ∀ i : Nat, read_byte_raw_mem (memV s) (Z.ofInt
      ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        s.state_memory_stack.Memory_stack_memory (match align with
          | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment
          | some a => a)).toInt + i)) = none :=
    fun i => AllocaAux.next_key_fresh _ _ i
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance = aid at haid hvo hnf hnx hnew ⊢
  generalize Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      s.state_memory_stack.Memory_stack_memory _ = addr at hfrq ⊢
  generalize n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = k at hsize ⊢
  let s0 : VState := { state_memory_stack := s.state_memory_stack, state_provenance := aid }
  have hm0 : MemRel μ s0 m := MemRel.of_memory_stack (s := s) (s' := s0) rfl h.rel
  have hpois : ∀ mb ∈ List.replicate k poison_memory_byte, mb = poison_memory_byte :=
    fun mb hmb => (List.mem_replicate.mp hmb).2
  have hfree : ∀ i < (List.replicate k poison_memory_byte).length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s0)) (Z.ofInt (addr.toInt + i)) =
        none := fun i _ => hfrq i
  have hsz : (List.replicate k poison_memory_byte).length ≤ size ∨ kind = .func := by
    rw [List.length_replicate]; exact hsize
  have hq : q = ⟨q.blk, 0, []⟩ := by
    obtain ⟨x, -, hq, -⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok hL; rw [hq]
  have hR := MemRel.alloc_global hm0 h.wf hst aid haid hvo addr _ hpois hfree hL hkind hsz
  rw [List.length_replicate] at hR
  refine ⟨_, aid, addr, rfl, haid, hvo, hq, ⟨hR, ?_, ?_, ?_, h.wf.alloc hL,
    h.heapNotDead.alloc_notHeap hL ?_, ?_, h.copyStack.alloc hL⟩⟩
  · refine ⟨fun x e hx => ?_, fun x hx => ?_⟩
    · show x.toNat ≤ aid.toNat
      by_cases hxa : x = aid
      · subst hxa; exact Nat.le_refl _
      · have : μ.ι.blockOf x = some e := by simpa [MemMap.extend, hxa] using hx
        have := hprov.1 x e this; omega
    · show x.toNat ≤ aid.toNat
      have := hprov.2 x hx; omega
  · exact VFrameBytes.alloc_singleton (s := s0) ⟨hvf.bytes, hvf.disj⟩ aid hst addr _ hfree
  · exact VHeapBytes.allocStack (s := s0) (hvh.of_memory_stack rfl) aid addr _ hfree hnew
  · intro fam he; rcases hkind with e | e | e <;> rw [e] at he <;> cases he
  · intro fs g' hfg r ps hl p hp q' hq'
    rw [allocStack_frames_singleton s0 aid addr _ hst] at hfg
    rw [show heapV (s0.allocStack aid addr (List.replicate k poison_memory_byte)) = heapV s from
      allocStack_heap s0 aid addr _] at hl
    have hfg' : fs = [] ∧ g' = (allocPtrs aid addr k).reverse ++ g := by
      cases fs with
      | nil => simp [framesV] at hfg; exact ⟨rfl, hfg.symm⟩
      | cons _ fs => simp [framesV] at hfg
    obtain ⟨rfl, rfl⟩ := hfg'
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, -, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp)
      obtain ⟨aid', mb, ha, hb⟩ := hvh.bytes r ps hl q' hq'
      rw [ha]
      intro he; cases he
      exact hnew _ _ hb
    · exact hgl [] g (by rw [hst]; rfl) r ps hl p hp q' hq'

/-- **A global's allocation keeps `MemInv`** (`build_global_environment`'s `alloca dt n`, while
Vellvm's only frame is the globals', against LLVM2Lean's `allocGlobal`/`allocFunc`, a frameless
alive block of kind `.global`, `.const` or `.func`): Vellvm's `alloca` returns, and the map
extended by its fresh id relates the new states under `MemInv`, with the returned pointers related.
LLVM2Lean's block must be at least as large as Vellvm's poison bytes unless it is a code block. -/
theorem MemInv.alloc_global (μ : MemMap) (s : VState) (m : Mem) (h : MemInv μ s m)
    {g : List VPtr} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {size al c : Nat} {kind : Kind} {u l : Bool} {sp r} {q : Ptr} {m' : Mem}
    (hL : m.alloc size al kind .alive c u l sp r false = .ok (q, m'))
    (hkind : kind = .global ∨ kind = .const ∨ kind = .func)
    (hsize : n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat ≤ size ∨
      kind = .func) :
    ∃ s' v μ', runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s =
        .raise_ret (s', v) ∧ μ.Le μ' ∧ MemInv μ' s' m' ∧ ValRel μ'.ι ptrT v (.ptr (.val q)) := by
  obtain ⟨s', aid, addr, hr, haid, hvo, hq, hinv⟩ :=
    MemInv.alloc_global_ext μ s m h hst dt n align hv hL hkind hsize
  refine ⟨s', _, _, hr, MemMap.le_extend haid hvo q.blk addr _, hinv, .ptr _ _ ?_⟩
  rw [hq]; exact MemRel.alloc_fresh_ptr μ aid q.blk addr _

end Global

end Equiv.Ops
