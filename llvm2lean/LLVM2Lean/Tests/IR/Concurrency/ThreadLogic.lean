import FVM.Core.Memory.SepTactic
import LLVM2Lean.IR.Concurrency.HeapKit
import FVM.Libraries.Concurrency.PoolLogic.Simple
import FVM.Core.Choice.Partial

/-!
# The pool's adequacy theorem on LLVM threads over the heap

The pool's program logic (docs: threads and GPU launches, "The pool logic on LLVM threads"),
instantiated on the LLVM instance: language state `St`, shared memory the heap (`Heap`, the memory
class's instance of `IR/Memory/Model/Heap.lean`), reached through `heapL`, errors `Outcome`, events
`Event`. The program is the fork/join of `FVM/Tests/Concurrency/PoolLogic/Logic.lean` (`ForkJoin`)
with LLVM's own memory steps: `main` spawns `A` and `B`, each stores its `i32` into its own cell
with the semantics' `store` (`memWrite (·.store …)`, what `Inst.exec` does for
`store i32 n, ptr p, align 4`), and `main` joins both.

* Each store is the heap's plain operation through `heapL`, so its triple comes from the guarded
  locality of `store` over `Mem` transferred to the heap, by `LTriple.memOp` (`triple_store32`,
  `IR/Concurrency/HeapKit.lean`): the heap instance's laws are what makes the pool's logic apply.
* The access guard of the two cells (`AccessOK`: the blocks exist, are writable, in bounds and
  aligned) is a fact on the heap's global part, which a store keeps; it is the **shared
  resource** (`S`): owned by no thread, re-established by every step. The threads' assertions own
  only their cells, so they are stable under any guarantee (`G := True`).
* `A`'s cell goes to `A` at its spawn and back to `main` at the join, with `A`'s result, and the
  same for `B` (`spec`). The assertions read only the owned memory, so the specification is an
  `SSpec` (`PoolLogic/Simple.lean`): stability, the guarantee and the wake-up come with it.

`main_result`: from any heap where `main` owns the two cells and the guard holds, in every
interleaving, a finished `main` returns `2100` and the heap holds `10` in `A`'s cell and `20` in
`B`'s (the bytes `encode` gives); `no_error`, `no_fault`: no thread error and no join fault is
reachable. The hypotheses hold of a concrete heap, two `i32` global blocks beside the null block
(`h₀ = heap32 2 []`: `h₀_wf`, `h₀_guard`, `own_h₀`), so the instantiation is not vacuous
(`main_result_h₀`, `run_no_fault_h₀`).

What this does not show: that every step of the LLVM machine (`tstep`, `IR/Concurrency/Thread.lean`)
has such a triple. The machine's steps reach memory through sites that are not all lawful
operations yet (`IR/Spec/MemModel/Coverage.lean`: the access policy's writes, 4(a), and the
environment step, 2b), so a specification of a whole LLVM program in the pool needs one triple per
reachable machine step, proved site by site.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.ThreadLogic

open Lean.Order Std.WP
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  MemModel MProp

abbrev t32 : Ty := .int 32

/-- The `i32` value `n`. -/
def v32 (n : Nat) : Val := .int 32 (.val (BitVec.ofNat 32 n))

/-- `A`'s cell, block 1, and `B`'s, block 2. -/
def pA : Ptr := ⟨1, 0, []⟩
def pB : Ptr := ⟨2, 0, []⟩

/-- `store i32 n, ptr p, align 4`, as `Inst.exec` writes it. -/
def st32 (p : Ptr) (n : Nat) : M Unit := store32 p (BitVec.ofNat 32 n)

/-! ## The program -/

/-- Main: `m0` spawns `A`, `m1 a` spawns `B`, `m2 a b` joins `A`, `m3 b ra` joins `B`, `m4 ra rb`
finishes with `100 * ra + 1000 * rb`. `wa`: `A` stores `10` into its cell and finishes with `1`;
`wb`: `B` stores `20` into its cell and finishes with `2`. -/
inductive K where
  | m0
  | m1 (a : Tid)
  | m2 (a b : Tid)
  | m3 (b : Tid) (ra : Nat)
  | m4 (ra rb : Nat)
  | wa
  | wb

/-- A child's language state: its memory component is not read. -/
def st₀ : St := { mem := Mem.empty }

def step : Tid → K → M (Next St Heap K Nat)
  | _, .m0 => pure (.spawn .wa st₀ fun a => .m1 a)
  | _, .m1 a => pure (.spawn .wb st₀ fun b => .m2 a b)
  | _, .m2 a b => pure (.block (.join a fun ra => .m3 b ra))
  | _, .m3 b ra => pure (.block (.join b fun rb => .m4 ra rb))
  | _, .m4 ra rb => pure (.done (100 * ra + 1000 * rb))
  | _, .wa => st32 pA 10 >>= fun _ => pure (.done 1)
  | _, .wb => st32 pB 20 >>= fun _ => pure (.done 2)

def prog : Prog St Heap Outcome Event K Nat Unit := { L := heapL, step }

/-! ## The specification -/

inductive Role where
  | main
  | wa
  | wb

abbrev SA := HAssn

/-- The cell at `p`, holding anything. -/
abbrev anyAt (p : Ptr) : LProp := any32 p

/-- The cell at `p`, holding the `i32` `n`. -/
abbrev holds (p : Ptr) (n : Nat) : LProp := pt32 Perm.full p (BitVec.ofNat 32 n)

/-- The access guard of both cells. -/
def Φ (g : Glob) : Prop :=
  AccessOK g pA t32.storeSize 4 .write ∧ AccessOK g pB t32.storeSize 4 .write

def Guard : Heap → Prop := onGlob Φ

/-- **The shared resource**: the guard, owning nothing. -/
abbrev S : Heap → LProp := fun h r => Guard h ∧ emp r

def Iv : Tid → Role → Perms Role → K → LProp
  | _, .main, _, .m0 => anyAt pA ∗ anyAt pB
  | _, .main, P, .m1 a => fun r => P a = some .wa ∧ anyAt pB r
  | _, .main, P, .m2 a b => fun r => P a = some .wa ∧ P b = some .wb ∧ emp r
  | _, .main, P, .m3 b ra => fun r => P b = some .wb ∧ ra = 1 ∧ holds pA 10 r
  | _, .main, _, .m4 ra rb => fun r => ra = 1 ∧ rb = 2 ∧ (holds pA 10 ∗ holds pB 20) r
  | _, .wa, _, .wa => anyAt pA
  | _, .wb, _, .wb => anyAt pB
  | _, _, _, _ => fun _ => False

def Po : Tid → Role → Nat → LProp
  | _, .main, v => fun r => v = 2100 ∧ (holds pA 10 ∗ holds pB 20) r
  | _, .wa, v => fun r => v = 1 ∧ holds pA 10 r
  | _, .wb, v => fun r => v = 2 ∧ holds pB 20 r

/-- `main` blocked on a join: of `A`, holding `B`'s permission, or of `B`, with `A`'s cell. -/
def Jn : Tid → Role → Perms Role → Tid → (Nat → K) → LProp
  | _, .main, P, t, f => fun r =>
    (∃ b, P t = some .wa ∧ P b = some .wb ∧ (∀ v, f v = .m3 b v) ∧ emp r) ∨
      (P t = some .wb ∧ (∀ v, f v = .m4 1 v) ∧ holds pA 10 r)
  | _, _, _, _, _ => fun _ => False

/-- No thread errs. -/
def QE0 {τ : Type} : τ → SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event :=
  fun _ _ _ _ _ => False

/-! ## The threads' steps -/

abbrev StepT (i : Tid) (x : Role) (P : Perms Role) (c : K) : Prop :=
  LTriple heapL (step i c) (withS heapL S (MProp.lift (Iv i x P c)))
    (fun nx => withS heapL S (nxS heapL Iv Po Jn i x P nx)) (QE0 i) (fun _ => True)

/-- **A worker's store** into its cell, then its end with result `v`. -/
theorem triple_store {i : Tid} {x : Role} {P : Perms Role} {c : K} {p : Ptr} {n v : Nat}
    (hΦ : ∀ g, Φ g → AccessOK g p 4 4 .write) (hc : ∀ r, Iv i x P c r → anyAt p r)
    (hv : ∀ r, holds p n r → Po i x v r) :
    LTriple heapL (st32 p n >>= fun _ => pure (Next.done v) : M (Next St Heap K Nat))
      (withS heapL S (MProp.lift (Iv i x P c))) (fun nx => withS heapL S (nxS heapL Iv Po Jn i x P nx))
      (QE0 i) (fun _ => True) :=
  LTriple.bind_ret ((triple_store32 hΦ _ emp).pre fun _ _ _ _ h =>
      let ⟨hg, h⟩ := withS_emp.1 h; ⟨hg, by rw [sep_emp]; exact hc _ h⟩)
    fun _ _ _ _ _ ⟨hg, h⟩ => withS_emp.2 ⟨hg, hv _ (by rw [sep_emp] at h; exact h)⟩

theorem triple_wa (i : Tid) (P : Perms Role) : StepT i .wa P .wa :=
  triple_store (fun _ h => h.1) (fun _ h => h) fun _ h => ⟨rfl, h⟩

theorem triple_wb (i : Tid) (P : Perms Role) : StepT i .wb P .wb :=
  triple_store (fun _ h => h.2) (fun _ h => h) fun _ h => ⟨rfl, h⟩

theorem triple_m0 (i : Tid) (P : Perms Role) : StepT i .main P .m0 :=
  LTriple.retS fun _ _ _ _ ⟨a₁, a₂, h12, hA, hB⟩ =>
    nxA_spawn Role.wa fun _ _ _ => ⟨a₂, a₁, h12.comm, ⟨Perms.add_self _ _ _, hB⟩, hA⟩

theorem triple_m1 (i a : Tid) (P : Perms Role) : StepT i .main P (.m1 a) := by
  refine LTriple.retS ?_
  rintro o s h r ⟨ha, hB⟩ n o' _ hn
  have hna : a ≠ n := by rintro rfl; rw [hn] at ha; cases ha
  refine ⟨.wb, Perms.empty, Perms.empty_sub _, Res.emp, r, Res.Join.emp_left_iff.2 rfl,
    ⟨?_, Perms.add_self _ _ _, rfl⟩, hB⟩
  simp [Perms.add, hna, ha]

theorem triple_m2 (i a b : Tid) (P : Perms Role) : StepT i .main P (.m2 a b) :=
  LTriple.retS fun _ _ _ _ ⟨ha, hb, he⟩ =>
    ⟨⟨_, ha⟩, .inl ⟨b, ha, hb, fun _ => rfl, he⟩⟩

theorem triple_m3 (i b : Tid) (ra : Nat) (P : Perms Role) : StepT i .main P (.m3 b ra) :=
  LTriple.retS fun _ _ _ _ ⟨hb, e, hc⟩ =>
    ⟨⟨_, hb⟩, .inr ⟨hb, fun _ => by rw [e], hc⟩⟩

theorem triple_m4 (i : Tid) (ra rb : Nat) (P : Perms Role) : StepT i .main P (.m4 ra rb) :=
  LTriple.retS fun _ _ _ _ ⟨e, e', hc⟩ => ⟨by rw [e, e'], hc⟩

/-! ## The specification and its consequences -/

def sspec : SSpec prog Role where
  S := S
  Inv := Iv
  Post := Po
  Jn := Jn
  QE := QE0
  triple i x P c := by
    cases x <;> cases c
    case main.m0 => exact triple_m0 i P
    case main.m1 a => exact triple_m1 i a P
    case main.m2 a b => exact triple_m2 i a b P
    case main.m3 b ra => exact triple_m3 i b ra P
    case main.m4 ra rb => exact triple_m4 i ra rb P
    case wa.wa => exact triple_wa i P
    case wb.wb => exact triple_wb i P
    all_goals exact LTriple.of_falseS fun _ _ _ _ h => h
  join _ x P t f _ v a hxt ha := by
    cases x with
    | wa => exact (sep_elim_left ha fun _ h => h).elim
    | wb => exact (sep_elim_left ha fun _ h => h).elim
    | main =>
      obtain ⟨c, d, hj, hW, hpost⟩ := ha
      rcases hW with ⟨b, hta, hb, hf, hc⟩ | ⟨htb, hf, hc⟩
      · rw [hta] at hxt; cases hxt
        rw [hf v]
        have hbt : b ≠ t := by rintro rfl; rw [hta] at hb; cases hb
        have : a = d := by subst hc; exact Res.Join.emp_left_iff.1 hj
        subst this
        exact ⟨by simp [Perms.erase, hbt, hb], hpost.1, hpost.2⟩
      · rw [htb] at hxt; cases hxt
        rw [hf v]
        exact ⟨rfl, hpost.1, c, d, hj, hc, hpost.2⟩

def spec : PSpec prog Role := sspec.toPSpec

/-- The pool's start from heap `h₀`: `main` alone, at `m0`. -/
def k₀ (h₀ : Heap) : Cfg St Heap Event K Nat := Cfg.init h₀ st₀ .m0

def g₀ : Ghost Role := Ghost.start fun _ => .main

/-- **The start satisfies the pool invariant** on a heap that satisfies its invariant, where
`main` owns the two cells and the guard holds. -/
theorem start_inv (po : POrc) {h₀ : Heap} (hwf : Heap.Wf h₀) (hg : Guard h₀)
    (hown : own (anyAt pA ∗ anyAt pB) h₀) : PInv spec po g₀ (k₀ h₀) :=
  PInv.init spec po .main hwf
    (own_mono (fun r hr => ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, ⟨hg, rfl⟩, hr⟩) hown)

/-- **Each join hands back the joined worker's cell and result**: in every interleaving, a
finished `main` returns `100 * 1 + 1000 * 2`, and the heap holds the bytes of `10` in `A`'s cell
and of `20` in `B`'s. -/
theorem main_result (po : POrc) {h₀ : Heap} (hwf : Heap.Wf h₀) (hg : Guard h₀)
    (hown : own (anyAt pA ∗ anyAt pB) h₀) {l : List (Ev Event Unit)} {k : Cfg St Heap Event K Nat}
    (hr : Reach prog po (k₀ h₀) l k) {th : Thr St Heap Event K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) :
    v = 2100 ∧
      (∀ l, cellsIn 1 0 4 l → cell? k.mem l = some ((encode t32 (v32 10))[l.2 - 0]?)) ∧
      (∀ l, cellsIn 2 0 4 l → cell? k.mem l = some ((encode t32 (v32 20))[l.2 - 0]?)) := by
  obtain ⟨x, hx, hown'⟩ := adequacy_done spec (start_inv po hwf hg hown) hr hth hd hj
  obtain rfl : x = .main := hx (by simp [k₀, Cfg.init])
  obtain ⟨b, c, hjn, hv, a₁, a₂, h12, h₁, h₂⟩ := hown'
  have hin := ViewPart.split h12 ⟨c, hjn⟩
  obtain ⟨d₁, hd₁⟩ := hin.1
  obtain ⟨d₂, hd₂⟩ := hin.2
  exact ⟨hv, fun l hl => Res.cell_of_join hd₁ (h₁.1 l hl),
    fun l hl => Res.cell_of_join hd₂ (h₂.1 l hl)⟩

/-- **No thread error and no join fault is reachable**: the logic proves the run safe. -/
theorem no_error (po : POrc) {h₀ : Heap} (hwf : Heap.Wf h₀) (hg : Guard h₀)
    (hown : own (anyAt pA ∗ anyAt pB) h₀) {l l' : List (Ev Event Unit)}
    {k k' : Cfg St Heap Event K Nat} (hr : Reach prog po (k₀ h₀) l k) {i : Tid}
    {f : Fault Outcome} (he : MoveFault prog po k i l' f k') : False := by
  cases f with
  | err e =>
    obtain ⟨_, _, _, _, _, _, -, -, -, -, h⟩ := safety spec (start_inv po hwf hg hown) hr he
    exact h
  | join t _ => exact no_join_fault spec (start_inv po hwf hg hown) hr he
  | bar b why => exact no_bar_fault spec (start_inv po hwf hg hown) hr he

/-- The scheduler-driven run never ends in a fault. -/
theorem run_no_fault (po : POrc) {h₀ : Heap} (hwf : Heap.Wf h₀) (hg : Guard h₀)
    (hown : own (anyAt pA ∗ anyAt pB) h₀) {l : List (Ev Event Unit)}
    {k' : Cfg St Heap Event K Nat} {i : Tid} {f : Fault Outcome}
    (h : run prog po (k₀ h₀) = .ret l (.error (i, f), k')) : False := by
  obtain ⟨k, l₁, l₂, hr, he, -⟩ := run_sound prog po (k₀ h₀) h
  exact no_error po hwf hg hown hr he

/-! ## A heap that satisfies the start's hypotheses -/

/-- The null block, `A`'s block at 16, `B`'s at 32; no byte stored. -/
def h₀ : Heap := heap32 2 []

theorem h₀_wf : Heap.Wf h₀ := heap32_wf (by decide) (by decide)

theorem h₀_guard : Guard h₀ := ⟨heap32_access (by decide) (by decide),
  heap32_access (by decide) (by decide)⟩

theorem own_h₀ : own (anyAt pA ∗ anyAt pB) h₀ :=
  own_mono (fun _ h => by
    simp only [List.range', sepAll, sep_emp] at h
    sep_frame using cell32_any32) (own_heap32 2 [])

/-- **The instantiation is not vacuous**: from `h₀`, in every interleaving, a finished `main`
returns `2100`, and the run never faults. -/
theorem main_result_h₀ (po : POrc) {l : List (Ev Event Unit)} {k : Cfg St Heap Event K Nat}
    (hr : Reach prog po (k₀ h₀) l k) {th : Thr St Heap Event K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) : v = 2100 :=
  (main_result po h₀_wf h₀_guard own_h₀ hr hth hd hj).1

theorem run_no_fault_h₀ (po : POrc) {l : List (Ev Event Unit)} {k' : Cfg St Heap Event K Nat}
    {i : Tid} {f : Fault Outcome} (h : run prog po (k₀ h₀) = .ret l (.error (i, f), k')) : False :=
  run_no_fault po h₀_wf h₀_guard own_h₀ h

end LLVM2Lean.Tests.IR.Concurrency.ThreadLogic
