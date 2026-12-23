import LLVM2Lean
import Equiv.Ops.HeapCallClose

/-!
# F4's `malloc` roots: the local-to-block link at `free` sites

`HeapCallClose.freeSite_close` takes, at a call `free(p)`, the facts that tie `p` to a block
`malloc` made in the running activation: `hι`/`hoff` (`p` is the start of a mapped allocation),
`hapos` (its address is positive), `hfam` (the block is `malloc`'s family) and `hyoung` (no live
`nofree` activation is older than the block). F4's `FragX.freeOk` makes `free`'s argument a
`mallocRoots` local of the same definition (`FragX.freeOk_call`): a `malloc` result, or a φ /
`select` of such locals. This file gives the run invariant those locals satisfy and derives the
premises from it.

* `HeapRootBlk s b`: block `b` is a `malloc`-family heap block, young for every live activation
  (`NofreeYoung`). Made by `malloc` under `LiveMarks` (`heapRootBlk_malloc`); kept by every step
  whose global part moves by `MemInst.GRel` with the same activations (`heapRootBlk_grel`), in
  particular by a whole call that returns (`heapRootBlk_call`, `Module.call_kept_run`): the kind
  is a static field, and a returning call restores the caller's activations.
* `RootVal μ s v q`: Vellvm's pointer `v = (addr, some [aid])` and LLVM2Lean's `q` are the start of
  one root: `μ` maps `aid` to `q.blk` **from `addr` itself** (`q = blockPtr q.blk addr addr`, offset
  0), `0 < addr`, and `HeapRootBlk s q.blk`. Made by `malloc` (`rootVal_malloc`; the base is read off
  `HeapRel.toL` at Vellvm's new heap root, so it does not depend on how `malloc_agree` chose `μ'`),
  kept under `μ.Le` (`RootVal.mono`) and over returning calls (`RootVal.call`).
* `RootsInv`: every `mallocRoots` local bound on both sides holds a `RootVal`, with its updates
  (`rootsInv_bind_root` for a `malloc` result, `rootsInv_copy` for a φ / `select` that picks a root
  local, `rootsInv_bind_other` for a local that is no root, `rootsInv_bind_none` for a non-pointer
  value, `RootsInv.mono`, `RootsInv.call`).
* At the free site: `freeSite_root` is `freeSite_close` with `hι`, `hoff`, `hapos`, `hfam` and
  `hyoung` from one `RootVal`; `fnNofreeOnly_free` gives LLVM2Lean's `nofree`-only check false there
  (`StG.fnNofreeOnly`, through `hff_of_plain`).
* `nofree` on definitions: `fnNofreeOnly_freeOk` is the same conclusion at any
  F4 `free`, from `freeOk` and `RootsInv` (the freed block is newer than every live activation's
  entry, the `nofree` ones included); `fnNofreeOnly_malloc` is its block-level form.

What stays a premise: `hroot` and `hD4` with `hr` (the block is still live and Vellvm's root still
there): a second `free` of the same root is excluded by the run hypothesis `GlueF4.FreeOk`
(`RunHypF4`), not by this invariant. A `malloc` that returns null (oracle
exhaustion) gives no `RootVal`; it is no-claim (OOM), and `free(null)` is `freeSite_null_close`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Ops.HeapSite
local instance : Who := Who.main

/-! ## The block side -/

/-- Block `b` is a `malloc`-family heap block, young for every live activation. -/
def HeapRootBlk (s : St) (b : BlockId) : Prop :=
  (∃ k, s.mem.meta? b = some k ∧ k.kind = .heap .malloc) ∧ NofreeYoung s.acts b

/-- `freeSite_close`'s `hfam` from a root block. -/
theorem HeapRootBlk.fam {s : St} {b : BlockId} (h : HeapRootBlk s b) :
    ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → fam = .malloc := by
  intro k fam hk hkind
  obtain ⟨⟨k', hk', hkind'⟩, -⟩ := h
  rw [hk] at hk'; cases hk'
  rw [hkind'] at hkind; cases hkind; rfl

/-- A block's kind is kept by a step whose global part moves by `MemInst.GRel` (the kind is a
static field). -/
theorem kind_of_grel {m m' : Mem} (hg : MemInst.GRel (MemInst.globOf m) (MemInst.globOf m'))
    {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k) :
    ∃ k', m'.meta? b = some k' ∧ k'.kind = k.kind := by
  have hk0 : m.blocks[b]? = some k := hk
  have hg0 : (MemInst.globOf m).blocks[b]? = some (MemInst.normLive k) := by
    simp [MemInst.globOf, Array.getElem?_map, hk0]
  obtain ⟨k1, hk1, hs, -⟩ := hg.static b _ hg0
  cases hb' : m'.blocks[b]? with
  | none => simp [MemInst.globOf, Array.getElem?_map, hb'] at hk1
  | some k' =>
    have hg' : (MemInst.globOf m').blocks[b]? = some (MemInst.normLive k') := by
      simp [MemInst.globOf, Array.getElem?_map, hb']
    rw [hg'] at hk1; cases hk1
    exact ⟨k', hb', congrArg Fixed.kind hs⟩

/-- A root block stays one over a step that keeps the activations and moves the global part by
`GRel`. -/
theorem heapRootBlk_grel {s s' : St} {b : BlockId}
    (hg : MemInst.GRel (MemInst.globOf s.mem) (MemInst.globOf s'.mem)) (ha : s'.acts = s.acts)
    (h : HeapRootBlk s b) : HeapRootBlk s' b := by
  obtain ⟨⟨k, hk, hkind⟩, hy⟩ := h
  obtain ⟨k', hk', hkk⟩ := kind_of_grel hg hk
  exact ⟨⟨k', hk', hkk.trans hkind⟩, ha ▸ hy⟩

/-- **Over a whole call that returns** (`Module.call_kept_run`): a call of a definition, or of a
built-in (`free` of another block included), restores the caller's activations. -/
theorem heapRootBlk_call {cfg : SemCfg} {m : Module} (c : CallTarget) {o : Orc} {s s' : St}
    {l : List Event} {r : Ret} (hr : (Module.call cfg m c).run o s = .ret l (.ok r, s'))
    (ha : s'.acts = s.acts) {b : BlockId} (h : HeapRootBlk s b) : HeapRootBlk s' b :=
  heapRootBlk_grel (Module.call_kept_run c hr).grel ha h

/-- **Made by `malloc`**: under `LiveMarks`, the block `malloc` makes is a root block of the state
after the call (same activations, `mallocSite_close`'s `s'.acts = s.acts`). -/
theorem heapRootBlk_malloc {s s' : St} {m' : Mem} {n c : Nat} {q : Ptr} (hlive : LiveMarks s)
    (hmax : n < Mem.maxAlloc) (hr : s.mem.malloc .malloc n 16 true c = .ok (q, m'))
    (hq : q ≠ Ptr.null) (hm : s'.mem = m') (ha : s'.acts = s.acts) : HeapRootBlk s' q.blk := by
  obtain ⟨-, -, ⟨a, hk⟩, -⟩ := Mem.malloc_fresh hr hq
  exact ⟨⟨_, hm ▸ hk, rfl⟩, ha ▸ nofreeYoung_malloc_live hlive hmax hr⟩

section Agree
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## The value side -/

/-- **A root value**: Vellvm's `v` and LLVM2Lean's `q` are the start of one `malloc` block made in
the running activation: `v = (addr, some [aid])`, `μ` maps `aid` to `q.blk` from `addr`, `q` is
that block at offset 0, `0 < addr`, and `q.blk` is a root block. -/
def RootVal (μ : MemMap) (s : St) (v : VPtr) (q : Ptr) : Prop :=
  ∃ aid, v = (v.1, some [aid]) ∧ μ.ι.blockOf aid = some (q.blk, v.1) ∧
    q = blockPtr q.blk v.1 v.1 ∧ 0 < v.1.toInt ∧ HeapRootBlk s q.blk

theorem RootVal.mono {μ μ' : MemMap} {s : St} {v : VPtr} {q : Ptr} (hle : μ.Le μ')
    (h : RootVal μ s v q) : RootVal μ' s v q := by
  obtain ⟨aid, hv, hι, hq, hpos, hb⟩ := h
  exact ⟨aid, hv, hle.ι _ _ hι, hq, hpos, hb⟩

theorem RootVal.grel {μ : MemMap} {s s' : St} {v : VPtr} {q : Ptr}
    (hg : MemInst.GRel (MemInst.globOf s.mem) (MemInst.globOf s'.mem)) (ha : s'.acts = s.acts)
    (h : RootVal μ s v q) : RootVal μ s' v q := by
  obtain ⟨aid, hv, hι, hq, hpos, hb⟩ := h
  exact ⟨aid, hv, hι, hq, hpos, heapRootBlk_grel hg ha hb⟩

theorem RootVal.call {cfg : SemCfg} {m : Module} (c : CallTarget) {o : Orc} {s s' : St}
    {l : List Event} {r : Ret} (hr : (Module.call cfg m c).run o s = .ret l (.ok r, s'))
    (ha : s'.acts = s.acts) {μ : MemMap} {v : VPtr} {q : Ptr} (h : RootVal μ s v q) :
    RootVal μ s' v q :=
  h.grel (Module.call_kept_run c hr).grel ha

/-- Vellvm's `malloc` result is `(addr, some [aid])` with a heap root at `addr` that lists it. -/
theorem handle_malloc_root (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (vs vs' : VState)
    (v : VPtr) (hpos : 0 < (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hv : runMemE (handle_malloc [.DVALUE_I sz x] 8) vs = .raise_ret (vs', v)) :
    ∃ aid ps, v = (v.1, some [aid]) ∧ Vellvm.Utils.IntMaps.lookup v.1 (heapV vs') = some ps ∧
      v ∈ ps := by
  rw [handle_malloc_I, runMemE_malloc_bytes, generate_num_poison_bytes_eq] at hv
  cases hv
  have hn : 0 < (List.replicate (Z.to_N (Vellvm.Numeric.Integers.unsigned sz x)).toNat
      Vellvm.Semantics.MemoryBytes.poison_memory_byte).length := by
    rw [List.length_replicate, Equiv.Bridge.Num.Z_to_N_toNat]; exact hpos
  refine ⟨_, _, rfl, ((allocHeap_eq _ _ _ _).2.2 _).trans (if_pos ⟨rfl, hn⟩), ?_⟩
  · simp only [List.mem_append, List.mem_reverse]
    left
    rw [mem_allocPtrs]
    exact ⟨0, hn, by simp [Equiv.Bridge.Num.Z_ofInt_toInt]⟩

/-- **`malloc` makes a root value** (`mallocSite_close`'s results): the base of `aid` in `μ'` is
`addr`, read off `HeapRel.toL` at Vellvm's new heap root, and the block is a root block. -/
theorem rootVal_malloc {μ' : MemMap} (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz)
    {vs vs' : VState} {v : VPtr} {s s' : St} {m' : Mem} {n c : Nat} {q : Ptr}
    (hpos : 0 < (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hv : runMemE (handle_malloc [.DVALUE_I sz x] 8) vs = .raise_ret (vs', v))
    (hinv : MemInv μ' vs' m') (hval : ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)))
    (hapos : 0 < v.1.toInt) (hlive : LiveMarks s) (hmax : n < Mem.maxAlloc)
    (hr : s.mem.malloc .malloc n 16 true c = .ok (q, m')) (hm : s'.mem = m')
    (ha : s'.acts = s.acts) : RootVal μ' s' v q := by
  obtain ⟨aid, ps, hva, hl, hmem⟩ := handle_malloc_root sz x vs vs' v hpos hv
  obtain ⟨aid', b, k, fam, haid, hι, -, -, -⟩ := hinv.rel.heap.toL _ ps hl v hmem
  rw [hva] at haid; simp only [VPtr.aid?, Option.some.injEq] at haid; subst haid
  rw [hva] at hval
  cases hval with
  | ptr _ _ hp =>
    cases hp with
    | alloc _ _ b' base hι' =>
      rw [hι] at hι'; simp only [Option.some.injEq, Prod.mk.injEq] at hι'
      obtain ⟨rfl, rfl⟩ := hι'
      have hb0 : b ≠ 0 := hinv.rel.inj.1 _ _ _ hι
      have hq : (⟨b, BitVec.ofInt 64 (v.1.toInt - v.1.toInt), []⟩ : Ptr) ≠ Ptr.null := by
        intro h; exact hb0 (congrArg Ptr.blk h)
      exact ⟨aid, hva, hι, rfl, hapos, heapRootBlk_malloc hlive hmax hr hq hm ha⟩

/-- **`malloc` at an F4 call site, with its root**: `mallocSite_close`, and the result is a root
value of the state after the call. -/
theorem mallocSite_root (μ : MemMap) (gs) (vs : VState) (m : Module) (d : DeclId) (dc : Decl)
    (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (nb : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St) (q : Ptr) (m' : Mem)
    (h : MemInv μ vs s.mem) (hpad : μ.PadOf gs) (hplain : PlainActs s.acts) (hlive : LiveMarks s)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat) (hpos : 0 < nb.toNat)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .ok (q, m')) :
    ∃ s' vs' v μ',
      (Module.call {} m ⟨.decl d, [.int 64 (.val nb)], tys, site⟩ : M Ret).run o s =
        .ret [] (.ok (.ret (.ptr (.val q))), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      runMemE (handle_malloc [.DVALUE_I sz x] 8) vs = .raise_ret (vs', v) ∧
      μ.Le μ' ∧ MemInv μ' vs' m' ∧ ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)) ∧
      RootVal μ' s' v q ∧ PlainActs s'.acts ∧ LiveMarks s' := by
  obtain ⟨s', vs', v, μ', hc, hm, hac, -, -, -, hv, hle, hinv, hval, hapos, hblk, hpl⟩ :=
    mallocSite_close μ gs vs m d dc sz x nb tys site o s q m' h hpad hplain hn hpos hd hb hrep hat
      hpa ht hok hmax hr
  refine ⟨s', vs', v, μ', hc, hm, hac, hv, hle, hinv, hval,
    rootVal_malloc sz x (hn ▸ hpos) hv hinv hval hapos hlive hmax hr hm hac, hpl,
    liveMarks_call _ hc hlive hac⟩

/-! ## At the `free` site -/

/-- **`fnNofreeOnly` at a root** (LLVM2Lean's check that only a function's `nofree` forbids the
free, `StG.fnNofreeOnly`): false at `free`'s pushed state. -/
theorem fnNofreeOnly_free {μ : MemMap} {s : St} {v : VPtr} {q : Ptr} (hplain : PlainActs s.acts)
    (hrv : RootVal μ s v q) {a : FnAttrs} (hnf : a.nofree = false) (via : Option Ptr) :
    (pushed a s).fnNofreeOnly q.blk via = false := by
  obtain ⟨-, -, -, -, -, -, hy⟩ := hrv
  simp [StG.fnNofreeOnly, hff_of_plain hplain hnf hy via]

/-- **`free` of a root at an F4 call site**: `freeSite_close` with `hι`, `hoff`, `hapos`, `hfam`
and `hyoung` from `RootVal`. `hD4`, `hroot` and `hr` stay (`GlueF4.FreeOk`, a `RunHypF4`
conjunct: the root was not freed before). -/
theorem freeSite_root (μ : MemMap) (gs) (vs : VState) (m : Module) (d : DeclId) (dc : Decl)
    (addr : Z) (aid : N) (q : Ptr) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St) (m' : Mem)
    (h : MemInv μ vs s.mem) (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hrv : RootVal μ s (addr, some [aid]) q)
    (hD4 : ∀ k fam, s.mem.meta? q.blk = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV vs) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hnf : (dc.attrs.meet site).nofree = false)
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hp : (PPtr.val q).addr? s.mem = some a)
    (hr : s.mem.free .malloc (.val q) = .ok m') :
    ∃ s' vs',
      (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run
          o s = .ret [] (.ok (.ret .unit), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) vs = .raise_ret (vs', ()) ∧
      MemInv μ vs' m' ∧ PlainActs s'.acts := by
  obtain ⟨aid', hv, hι, hq, hapos, hblk⟩ := hrv
  simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true, true_and] at hv
  subst hv
  have hblk' := hblk
  obtain ⟨-, hy⟩ := hblk'
  rw [hq] at hp hr ⊢
  obtain ⟨s', vs', hc, hm, hac, -, -, -, hv, hinv, hpl⟩ :=
    freeSite_close μ gs vs m d dc addr aid q.blk addr a tys site o s m' h hpad hplain hy hι
      (by omega) hapos hD4 hroot hblk.fam hd hb hrep hat hnf hpa ht hp hr
  exact ⟨s', vs', hc, hm, hac, hv, hinv, hpl⟩

/-! ## The invariant on locals -/

/-- A local environment updated at one local. -/
def upd {L α : Type} [DecidableEq L] (f : L → α) (x : L) (a : α) : L → α :=
  fun y => if y = x then a else f y

@[simp] theorem upd_self {L α : Type} [DecidableEq L] (f : L → α) (x : L) (a : α) :
    upd f x a x = a := by simp [upd]

theorem upd_ne {L α : Type} [DecidableEq L] (f : L → α) {x y : L} (a : α) (h : y ≠ x) :
    upd f x a y = f y := by simp [upd, h]

/-- **The roots invariant** of one activation: every local of `R` (the definition's
`mallocRoots`) that holds a pointer on both sides (`lv`: Vellvm's, `ll`: LLVM2Lean's) holds a root
value. The consumer (StepF4) defines `lv`/`ll` from the real local environments, projecting every
value that is not a pointer (poison, an integer, an unbound local) to `none`; such a binding of a
root local is `rootsInv_bind_none`. -/
def RootsInv {L : Type} (μ : MemMap) (s : St) (R : List L) (lv : L → Option VPtr)
    (ll : L → Option Ptr) : Prop :=
  ∀ x ∈ R, ∀ v q, lv x = some v → ll x = some q → RootVal μ s v q

theorem RootsInv.mono {L : Type} {μ μ' : MemMap} {s : St} {R : List L} {lv ll}
    (hle : μ.Le μ') (h : RootsInv μ s R lv ll) : RootsInv μ' s R lv ll :=
  fun x hx v q hv hq => (h x hx v q hv hq).mono hle

theorem RootsInv.grel {L : Type} {μ : MemMap} {s s' : St} {R : List L} {lv ll}
    (hg : MemInst.GRel (MemInst.globOf s.mem) (MemInst.globOf s'.mem)) (ha : s'.acts = s.acts)
    (h : RootsInv μ s R lv ll) : RootsInv μ s' R lv ll :=
  fun x hx v q hv hq => (h x hx v q hv hq).grel hg ha

theorem RootsInv.call {L : Type} {cfg : SemCfg} {m : Module} (c : CallTarget) {o : Orc}
    {s s' : St} {l : List Event} {r : Ret}
    (hr : (Module.call cfg m c).run o s = .ret l (.ok r, s')) (ha : s'.acts = s.acts)
    {μ : MemMap} {R : List L} {lv ll} (h : RootsInv μ s R lv ll) : RootsInv μ s' R lv ll :=
  h.grel (Module.call_kept_run c hr).grel ha

/-- At the start of a definition no local is bound. -/
theorem rootsInv_empty {L : Type} (μ : MemMap) (s : St) (R : List L) :
    RootsInv μ s R (fun _ => none) (fun _ => none) :=
  fun _ _ _ _ hv => by cases hv

/-- Binding a local to a root value (a `malloc` result, `rootVal_malloc`). -/
theorem rootsInv_bind_root {L : Type} [DecidableEq L] {μ : MemMap} {s : St} {R : List L} {lv ll}
    (h : RootsInv μ s R lv ll) (x : L) {v : VPtr} {q : Ptr} (hrv : RootVal μ s v q) :
    RootsInv μ s R (upd lv x (some v)) (upd ll x (some q)) := by
  intro y hy v' q' hv hq
  by_cases hxy : y = x
  · subst hxy
    simp only [upd_self, Option.some.injEq] at hv hq
    subst hv; subst hq; exact hrv
  · rw [upd_ne _ _ hxy] at hv hq
    exact h y hy v' q' hv hq

/-- Binding a local to a root local's values (a φ or a `select` of root locals, `mallocStep`). -/
theorem rootsInv_copy {L : Type} [DecidableEq L] {μ : MemMap} {s : St} {R : List L} {lv ll}
    (h : RootsInv μ s R lv ll) (x y : L) (hy : y ∈ R) {v : VPtr} {q : Ptr} (hv : lv y = some v)
    (hq : ll y = some q) :
    RootsInv μ s R (upd lv x (some v)) (upd ll x (some q)) :=
  rootsInv_bind_root h x (h y hy v q hv hq)

/-- Binding a local outside `R`. -/
theorem rootsInv_bind_other {L : Type} [DecidableEq L] {μ : MemMap} {s : St} {R : List L}
    {lv ll} (h : RootsInv μ s R lv ll) (x : L) (hx : x ∉ R) (v : Option VPtr) (q : Option Ptr) :
    RootsInv μ s R (upd lv x v) (upd ll x q) := by
  intro y hy v' q' hv hq
  have hxy : y ≠ x := fun e => hx (e ▸ hy)
  rw [upd_ne _ _ hxy] at hv hq
  exact h y hy v' q' hv hq

/-- Binding a root local (or any local) to a value that projects to `none` on one side: a
non-pointer value, e.g. the result of a `select` on a poison condition. -/
theorem rootsInv_bind_none {L : Type} [DecidableEq L] {μ : MemMap} {s : St} {R : List L}
    {lv ll} (h : RootsInv μ s R lv ll) (x : L) (v : Option VPtr) (q : Option Ptr)
    (hn : v = none ∨ q = none) :
    RootsInv μ s R (upd lv x v) (upd ll x q) := by
  intro y hy v' q' hv hq
  by_cases hxy : y = x
  · subst hxy
    simp only [upd_self] at hv hq
    rcases hn with rfl | rfl <;> simp_all
  · rw [upd_ne _ _ hxy] at hv hq
    exact h y hy v' q' hv hq

end Agree
end Equiv.Ops.HeapSite

/-! ## The syntactic side: F4's `free` takes a root local -/

namespace Equiv.FragX
open Vellvm.Syntax.LLVMAst

/-- **`free`'s argument is a root local** (`freeOk`, which F2..F5 require of every definition when
`free` is declared): a call of `@free` in a block of `d` has one argument, a local of
`mallocRoots d`. -/
theorem freeOk_call {libs : List function_id} {d : definition typ (block typ × List (block typ))}
    (h : freeOk libs d = true) (hl : libs.contains (nm "free") = true) {b : block typ}
    (hb : b ∈ blocksOf d) {iid : instr_id} {t : typ} {args : List (texp typ × List param_attr)}
    {anns : List (annotation typ)} {obs : List (operand_bundle typ)} {md : List (metadata typ)}
    (hi : ((iid, INSTR_Call (t, EXP_Ident (ID_Global (nm "free"))) args anns obs), md) ∈
      b.blk_code) :
    ∃ x τ pa, args = [((τ, EXP_Ident (ID_Local x)), pa)] ∧ (mallocRoots d).contains x = true := by
  unfold freeOk at h
  simp only [hl, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have h1 := h b hb _ hi
  simp only [bne_self_eq_false, Bool.false_or] at h1
  split at h1
  · exact ⟨_, _, _, rfl, h1⟩
  · cases h1

end Equiv.FragX

/-! ## `nofree` on definitions: the run-invariant form -/

namespace Equiv.Ops.HeapSite
open Equiv.Bridge Equiv.FragX Vellvm.Syntax.LLVMAst
local instance : Who := Who.main

/-- **`nofree` on a definition never decides an F4 `free`** (LLVM2Lean's `StG.fnNofreeOnly`, the
check that only a live activation's `nofree` forbids the free, is false). F4 admits `nofree` on
definitions (`inertAttrsL`); under `freeOk` the argument of every `free` in `d` is a local of
`mallocRoots d` (`freeOk_call`), and `RootsInv` for `mallocRoots d` makes its value a root: a block
`malloc` made with every live mark at most its id (`LiveMarks`, `heapRootBlk_malloc`), so it is newer
than every live activation's entry, the innermost one (the `nofree` one) included. This is the
run-invariant form next to `GlueF4.FreeOk` (`RunHypF4`): `RootsInv` (with `PlainActs`) at the `free` site, the
argument local bound on both sides to `v` and `q`. -/
theorem fnNofreeOnly_freeOk {libs : List function_id}
    {d : definition typ (block typ × List (block typ))} (hfo : freeOk libs d = true)
    (hl : libs.contains (nm "free") = true) {b : block typ} (hb : b ∈ blocksOf d) {iid : instr_id}
    {t : typ} {args : List (texp typ × List param_attr)} {anns : List (annotation typ)}
    {obs : List (operand_bundle typ)} {md : List (metadata typ)}
    (hi : ((iid, INSTR_Call (t, EXP_Ident (ID_Global (nm "free"))) args anns obs), md) ∈
      b.blk_code)
    {μ : MemMap} {s : St} {lv : local_id → Option VPtr} {ll : local_id → Option Ptr}
    (hplain : PlainActs s.acts) (hR : RootsInv μ s (mallocRoots d) lv ll) {v : VPtr} {q : Ptr}
    (hval : ∀ x τ pa, args = [((τ, EXP_Ident (ID_Local x)), pa)] → lv x = some v ∧ ll x = some q)
    {a : FnAttrs} (hnf : a.nofree = false)
    (via : Option Ptr) : (pushed a s).fnNofreeOnly q.blk via = false := by
  obtain ⟨x, τ, pa, ha, hx⟩ := freeOk_call hfo hl hb hi
  obtain ⟨hv, hq⟩ := hval x τ pa ha
  exact fnNofreeOnly_free hplain (hR x (List.contains_iff_mem.1 hx) v q hv hq) hnf via

/-- The block `malloc` makes under `LiveMarks` is not forbidden by any live activation's `nofree`,
the innermost one's included: the block-level form, before any local holds it. -/
theorem fnNofreeOnly_malloc {s s' : St} {m' : Mem} {n c : Nat} {q : Ptr} (hplain : PlainActs s.acts)
    (hlive : LiveMarks s) (hmax : n < Mem.maxAlloc)
    (hr : s.mem.malloc .malloc n 16 true c = .ok (q, m')) (ha : s'.acts = s.acts)
    {a : FnAttrs} (hnf : a.nofree = false)
    (via : Option Ptr) : (pushed a s').fnNofreeOnly q.blk via = false := by
  have hy : NofreeYoung s'.acts q.blk := ha ▸ nofreeYoung_malloc_live hlive hmax hr
  simp [StG.fnNofreeOnly, hff_of_plain (s := s') (ha ▸ hplain) hnf hy via]

end Equiv.Ops.HeapSite
