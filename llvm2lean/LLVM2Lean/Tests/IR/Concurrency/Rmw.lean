import FVM.Libraries.Concurrency.PoolLogic.VCGen
import LLVM2Lean.IR.Concurrency.MutexSpec
import FVM.Core.Choice.Partial
import FVM.Core.Effects.Rets

/-!
# The pool's program logic on a mutex taken by LLVM's own read-modify-writes

The pool's program logic (docs: threads and GPU launches, "The pool logic on LLVM threads"), with
the blocking reason `Wait.cond`, on the LLVM instance over the heap (`heapL`), as
`LLVM2Lean/Tests/IR/Concurrency/ThreadLogic.lean`: the lock is the one of `pthread_mutex_lock` and
`_unlock` (`FVM.SyncObjects.Mutex.lock` and `unlock` at LLVM's accesses,
`IR/Concurrency/ThreadLib.lean`) without their environment frame (`mutexLockH`, `mutexUnlockH`,
`IR/Concurrency/Rmw.lean`), with its specification from `IR/Concurrency/MutexSpec.lean`
(`triple_lockF`, `triple_unlockF`) and the data cell's store from `IR/Concurrency/HeapKit.lean`
(`triple_store32`), through which the executor `lvcgen` (`FVM/Core/Memory/VCGen.lean`) proves every
step but the spawn. Its word at `pL` is `0` when free and `ownerWord n = n + 1` while the thread
whose id has the code `n` (`Tid.enc`) holds it; taking it is a compare-exchange from `0` to the
owner word; on failure the thread blocks until the word changes and retries; releasing it is an
exchange with `0`, whose result is checked against the owner word. A relock, a release by a thread
that does not hold the lock and a destroyed mutex are UB, as in `FVM.SyncObjects.Mutex.lock`.

**The resources.** The shared resource (`S`) is the access guard of the lock word and of the data
cell `pD` (global), and the lock resource (`lockRes`) protecting the data cell, with the tokens
`pM` of `main` (code `0`) and `pA` of `A` (codes above `0`): free, the word `0` in full with the
data cell; or held, half of the word at the holder's owner word with its token. A thread trying
the lock owns its own token, which excludes the state in which it holds the lock (two copies of a
token, a cell in full, cannot coexist), so a relock is excluded with no ghost state.

Thread ids: `main` is the main thread (code `0`); `A` is spawned with any id other than `main`'s
(the logic's spawn rule), so its code is above `0` and its owner word may not fit 32 bits: then
`ownerWord?` answers `unsupported`, which the error assertion allows (`QEu`): it is the only error
a run may reach (`no_ub`, `run_ok`).

The logic shows, in every interleaving: a finished `main` returns `1` (`main_result`), **mutual
exclusion** (`excl`), and that no UB and no join fault is reached (`no_ub`, `run_ok`). The
hypotheses on the start's heap (`Start`: the lock word `0` with the data cell, the two tokens) hold
of a concrete heap, four `i32` global blocks (`h₀`, `start_h₀`), so the instantiation is not
vacuous (`main_result_h₀`, `excl_h₀`); the runs at the end execute the program from `h₀` under
several schedules, the lock contended, a thread blocked and woken.

**What relates this program to the thread step.** `mutexLockH` and `mutexUnlockH` are the
library's lock and unlock (`FVM.SyncObjects.Mutex.lock`, `unlock`) at the instructions `Inst.exec` runs
(`heapOps`), which on their operands are `lockCas` and `unlockXchg` (`lockCas_exec`,
`unlockXchg_exec`, `IR/Concurrency/Rmw.lean`); the decisions after them are the protocol's own
(`FVM.SyncObjects.Mutex.lockThen`, `unlockCheck`). What remains between `mutexLockH` and `tprog`'s
step is the frame `syncAcc` puts around the instruction: `withLimits` of the library call's
attributes and the effect checks of `checkInstEffect` (`nosync`, the active
functions' `memory(...)`), whose answer the equalities take empty (a non-empty one makes the
instruction `unsupported`); and the environment frame of the call (`threadCall`, `syncRet`). No
theorem covers that frame yet.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Rmw

open Lean.Order Std.WP
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  MemModel MProp
/-- The tests run as the main thread: nothing reads a thread's `Who` in these programs. -/
local instance : Who := Who.main

abbrev t32 : Ty := .int 32

/-! ## The program -/

/-- The lock word, the data cell, `main`'s token, `A`'s token: `i32` blocks 1 to 4. -/
def pL : Ptr := ⟨1, 0, []⟩
def pD : Ptr := ⟨2, 0, []⟩
def pM : Ptr := ⟨3, 0, []⟩
def pA : Ptr := ⟨4, 0, []⟩

/-- Main: `m0` spawns `A`, `m1 a` takes the lock, `m2 a` stores `10` into the data cell, `m3 a`
releases the lock, `m4 a` joins `A`, `m5 r` finishes with `A`'s result. `A`: `a0` takes the lock,
`a1` stores `20`, `a2` releases it, `a3` finishes with `1`. -/
inductive K where
  | m0
  | m1 (a : Tid)
  | m2 (a : Tid)
  | m3 (a : Tid)
  | m4 (a : Tid)
  | m5 (r : Nat)
  | a0
  | a1
  | a2
  | a3

/-- A child's language state: its memory component is not read. -/
def st₀ : St := { mem := Mem.empty }

def step : Tid → K → M (Next St Heap K Nat)
  | _, .m0 => pure (.spawn .a0 st₀ fun a => .m1 a)
  | i, .m1 a => mutexLockH i.enc pL (.m1 a) (.m2 a)
  | _, .m2 a => store32 pD 10 >>= fun _ => pure (.cont (.m3 a))
  | i, .m3 a => mutexUnlockH i.enc pL (.m4 a)
  | _, .m4 a => pure (.block (.join a fun r => .m5 r))
  | _, .m5 r => pure (.done r)
  | i, .a0 => mutexLockH i.enc pL .a0 .a1
  | _, .a1 => store32 pD 20 >>= fun _ => pure (.cont .a2)
  | i, .a2 => mutexUnlockH i.enc pL .a3
  | _, .a3 => pure (.done 1)

def prog : Prog St Heap Outcome Event K Nat Unit := { L := heapL, step }

/-! ## Resources -/

/-- The lock word holding `x`, at permission `p`. -/
def word (p : Perm) (x : BitVec 32) : LProp := pt32 p pL x

/-- The cell at `p`, holding anything (`any32`); holding the `i32` `x` (`pt32` in full). -/
local notation "anyAt" => any32
local notation "holds" => pt32 Perm.full

/-- The access guard of the lock word and of the data cell. -/
def Φ (g : Glob) : Prop := AccessOK g pL 4 4 .write ∧ AccessOK g pD 4 4 .write

def Guard : Heap → Prop := onGlob Φ

/-- The tokens: `main`'s (code `0`), `A`'s (codes above `0`). -/
def tok (n : Nat) : LProp := if n = 0 then anyAt pM else anyAt pA

theorem tok_excl (n : Nat) : ∀ r, (tok n ∗ tok n) r → False := by
  unfold tok; split <;> exact fun _ => sep_full_full any32_full any32_full

/-- **The lock**, protecting the data cell. -/
abbrev lockR : LProp := lockRes pL (anyAt pD) tok

/-- **The shared resource**: the guard and the lock. -/
abbrev S : Heap → LProp := fun h r => Guard h ∧ lockR r

/-- The only error a thread may reach: an id whose owner word does not fit 32 bits. -/
def QEu {τ : Type} : τ → HEAssn := fun _ e _ _ _ => e = ownerErr

/-! ## The specification -/

inductive Role where
  | main
  | wa

/-- `main` is the main thread (code `0`), owns its token (and `A`'s, until the spawn), and in its
critical section its half of the word at `ownerWord 0` with the data cell; `A` is another thread
(its code above `0`), owns its token, and in its critical section its half at its own owner word
with the data cell. -/
def Iv : Tid → Role → Perms Role → K → HAssn
  | i, .main, _, .m0 => fun _ _ _ r => i = .root ∧ (anyAt pM ∗ anyAt pA) r
  | i, .main, P, .m1 a => fun _ _ _ r => (i = .root ∧ P a = some .wa) ∧ anyAt pM r
  | i, .main, P, .m2 a => fun _ _ _ r =>
    (i = .root ∧ P a = some .wa) ∧ (word Perm.half (ownerWord 0) ∗ anyAt pD) r
  | i, .main, P, .m3 a => fun _ _ _ r =>
    (i = .root ∧ P a = some .wa) ∧ (word Perm.half (ownerWord 0) ∗ holds pD 10) r
  | i, .main, P, .m4 a => fun _ _ _ r => (i = .root ∧ P a = some .wa) ∧ anyAt pM r
  | _, .main, _, .m5 v => fun _ _ _ r => v = 1 ∧ (anyAt pM ∗ anyAt pA) r
  | n, .wa, _, .a0 => fun _ _ _ r => 0 < n.enc ∧ anyAt pA r
  | n, .wa, _, .a1 => fun _ _ _ r =>
    (0 < n.enc ∧ n.enc + 2 < 2 ^ 32) ∧ (word Perm.half (ownerWord n.enc) ∗ anyAt pD) r
  | n, .wa, _, .a2 => fun _ _ _ r =>
    (0 < n.enc ∧ n.enc + 2 < 2 ^ 32) ∧ (word Perm.half (ownerWord n.enc) ∗ holds pD 20) r
  | n, .wa, _, .a3 => fun _ _ _ r => 0 < n.enc ∧ anyAt pA r
  | _, _, _, _ => fun _ _ _ _ => False

def Po : Tid → Role → Nat → HAssn
  | _, .main, v => fun _ _ _ r => v = 1 ∧ (anyAt pM ∗ anyAt pA) r
  | _, .wa, v => fun _ _ _ r => v = 1 ∧ anyAt pA r

/-- `main` waits for `A` holding its permission and its token; a thread blocked on the lock has
its assertion at the retry. -/
def Wt' : Tid → Role → Perms Role → Wait Heap K Nat → HAssn
  | i, .main, P, .join t f => fun _ _ _ r =>
    (i = .root ∧ P t = some .wa ∧ ∀ v, f v = .m5 v) ∧ anyAt pM r
  | i, x, P, .cond _ c => Iv i x P c
  | _, _, _, _ => fun _ _ _ _ => False

/-! ## The threads' steps -/

abbrev StepT (i : Tid) (x : Role) (P : Perms Role) (c : K) : Prop :=
  LTriple heapL (step i c) (withS heapL S (Iv i x P c))
    (fun nx => withS heapL S (nxA heapL Iv Po Wt' i x P nx)) (QEu i) (fun _ => True)

theorem tok_pos {n : Nat} (h : 0 < n) : tok n = anyAt pA := by
  simp [tok, Nat.pos_iff_ne_zero.mp h]

/-- The steps' obligations: the assertions unfolded, the tokens and the cells' lemmas. -/
local macro "rmw_vc" : tactic =>
  `(tactic| lvcgen [Iv, Wt', Po, word, Φ, QEu] using tok_excl, tok_pos, pt32_any32)

theorem triple_m0 (i : Tid) (P : Perms Role) : StepT i .main P .m0 :=
  LTriple.retS fun _ _ _ _ ⟨hi, a₁, a₂, h12, hM, hA⟩ n _ hn _ =>
    ⟨.wa, Perms.empty, Perms.empty_sub _, a₁, a₂, h12, ⟨⟨hi, Perms.add_self _ _ _⟩, hM⟩,
      Nat.pos_of_ne_zero fun h => hn (by rw [hi]; exact Tid.enc_eq_zero.mp h), hA⟩

theorem triple_m1 (i a : Tid) (P : Perms Role) : StepT i .main P (.m1 a) := by rmw_vc
theorem triple_a0 (n : Tid) (P : Perms Role) : StepT n .wa P .a0 := by rmw_vc
theorem triple_m2 (i a : Tid) (P : Perms Role) : StepT i .main P (.m2 a) := by rmw_vc
theorem triple_a1 (n : Tid) (P : Perms Role) : StepT n .wa P .a1 := by rmw_vc
theorem triple_m3 (i a : Tid) (P : Perms Role) : StepT i .main P (.m3 a) := by rmw_vc
theorem triple_a2 (n : Tid) (P : Perms Role) : StepT n .wa P .a2 := by rmw_vc
theorem triple_m4 (i a : Tid) (P : Perms Role) : StepT i .main P (.m4 a) := by rmw_vc
theorem triple_m5 (i : Tid) (v : Nat) (P : Perms Role) : StepT i .main P (.m5 v) := by rmw_vc
theorem triple_a3 (n : Tid) (P : Perms Role) : StepT n .wa P .a3 := by rmw_vc

/-! ## The specification and its consequences -/

def spec : PSpec prog Role where
  S := S
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEu i
  D _ _ := True
  G _ _ _ := True
  triple i x P c := by
    cases x <;> cases c
    case main.m0 => exact triple_m0 i P
    case main.m1 a => exact triple_m1 i a P
    case main.m2 a => exact triple_m2 i a P
    case main.m3 a => exact triple_m3 i a P
    case main.m4 a => exact triple_m4 i a P
    case main.m5 v => exact triple_m5 i v P
    case wa.a0 => exact triple_a0 i P
    case wa.a1 => exact triple_a1 i P
    case wa.a2 => exact triple_a2 i P
    case wa.a3 => exact triple_a3 i P
    all_goals exact LTriple.of_falseS fun _ _ _ _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  wake _ x _ _ _ _ _ _ _ _ h := by cases x <;> exact h
  stable _ _ _ x _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | b | ⟨t, c⟩) <;> cases x <;> (try cases c) <;> exact h
  join _ x _ _ f xt v _ _ _ _ _ _ _ hxt ha := by
    cases x with
    | wa => exact (sep_elim_left ha fun _ h => h).elim
    | main =>
      obtain ⟨b, c, hj, ⟨⟨-, hPt, hf⟩, hb⟩, hpost⟩ := ha
      rw [joinGhost_joins, hPt] at hxt
      cases hxt
      rw [hf v]
      exact ⟨hpost.1, b, c, hj, hb, hpost.2⟩

/-- The pool's start from heap `h₀`: `main` alone, at `m0`. -/
def k₀ (h₀ : Heap) : Cfg St Heap Event K Nat := Cfg.init h₀ st₀ .m0

def g₀ : Ghost Role := Ghost.start fun _ => .main

/-- **The start's heap**: it satisfies its invariant and the guard; the lock word is `0` with the
data cell beside it, and the two tokens exist (`main` owns them). -/
def Start (h₀ : Heap) : Prop :=
  Heap.Wf h₀ ∧ Guard h₀ ∧ own ((word Perm.full 0 ∗ anyAt pD) ∗ (anyAt pM ∗ anyAt pA)) h₀

theorem start_inv (po : POrc) {h₀ : Heap} (hs : Start h₀) : PInv spec po g₀ (k₀ h₀) :=
  PInv.init spec po .main hs.1
    (own_mono (fun _ ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, ⟨hs.2.1, .inl ha⟩, rfl, hb⟩) hs.2.2)

/-- **`main` finishes with `A`'s result** in every interleaving. -/
theorem main_result (po : POrc) {h₀ : Heap} (hs : Start h₀) {l : List (Ev Event Unit)}
    {k : Cfg St Heap Event K Nat} (hr : Reach prog po (k₀ h₀) l k) {th : Thr St Heap Event K Nat}
    {v : Nat} (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) :
    v = 1 := by
  obtain ⟨x, hx, hown⟩ := adequacy_done spec (start_inv po hs) hr hth hd hj
  obtain rfl : x = .main := hx (by simp [k₀, Cfg.init])
  exact own_elim hown fun _ h => h.1

/-- The critical sections: `main`'s store and release, `A`'s. -/
def crit : Status Heap K Nat → Prop
  | .run (.m2 _) | .run (.m3 _) | .run .a1 | .run .a2 => True
  | _ => False

theorem crit_run {st : Status Heap K Nat} (hc : crit st) : ∀ r, st ≠ .done r := by
  rintro r rfl; exact hc

/-- A thread in its critical section owns the data cell in full. -/
theorem crit_owns {st : Status Heap K Nat} (hc : crit st) (j : Tid) (x : Role) (P : Perms Role)
    (o : Orc) (s : St) (hi : List Event) :
    ∀ a, stA Iv Po Wt' j x P st o s hi a → Full (a.cells (loc32 pD)) := by
  intro a h
  rcases st with c | _ | _ <;> (try cases c) <;> cases x <;> simp only [crit] at hc <;>
    simp only [stA, Iv] at h
  all_goals first | exact full_sep_r any32_full h.2 | exact full_sep_r cell32_full h.2

/-- **Mutual exclusion**: in every interleaving, no two threads are in their critical sections at
once; each would own the data cell in full. -/
theorem excl (po : POrc) {h₀ : Heap} (hs : Start h₀) {l : List (Ev Event Unit)}
    {k : Cfg St Heap Event K Nat} (hr : Reach prog po (k₀ h₀) l k) {i j : Tid} (hij : j ≠ i)
    {th u : Thr St Heap Event K Nat} (hi : k.get i = some th) (hj : k.get j = some u)
    (hc : crit th.status) (hc' : crit u.status) : False :=
  adequacy_excl spec (start_inv po hs) hr crit (loc32 pD) (fun _ => crit_run)
    (fun _ hc => crit_owns hc) hij hi hj hc hc'

/-- **No UB and no join fault** in any interleaving: the only thread error reached is the
unsupported owner word of a thread id that does not fit 32 bits. -/
theorem no_ub (po : POrc) {h₀ : Heap} (hs : Start h₀) {l l' : List (Ev Event Unit)}
    {k k' : Cfg St Heap Event K Nat} (hr : Reach prog po (k₀ h₀) l k) {i : Tid} {f : Fault Outcome}
    (he : MoveFault prog po k i l' f k') :
    f = .err (.unsupported "a mutex taken by a thread whose id does not fit 32 bits") := by
  obtain ⟨e, rfl, _, _, _, _, _, _, -, -, -, -, h⟩ := fault_err spec (start_inv po hs) hr he
  exact congrArg Fault.err h

/-- The scheduler-driven run ends in no other fault, at every pool oracle. -/
theorem run_ok (po : POrc) {h₀ : Heap} (hs : Start h₀) {l : List (Ev Event Unit)}
    {k' : Cfg St Heap Event K Nat} {i : Tid} {f : Fault Outcome}
    (h : run prog po (k₀ h₀) = .ret l (.error (i, f), k')) :
    f = .err (.unsupported "a mutex taken by a thread whose id does not fit 32 bits") := by
  obtain ⟨e, rfl, _, _, _, _, _, _, _, -, -, -, -, h⟩ := run_fault_err spec (start_inv po hs) h
  exact congrArg Fault.err h

/-! ## The runs: the lock blocks and wakes -/

/-- A heap for the runs: the null block, the four `i32` blocks, the lock word `0`. -/
def h₀ : Heap := heap32 4 [(1, 0)]

theorem own_h₀ : own ((word Perm.full 0 ∗ anyAt pD) ∗ (anyAt pM ∗ anyAt pA)) h₀ := by
  refine own_mono (fun r hr => ?_) (own_heap32 4 [(1, 0)])
  simp only [List.range', sepAll, sep_emp] at hr
  sep_frame using cell32_any32, cell32_congr fun _ hl => init32_head hl

/-- **The start's hypotheses hold of `h₀`**: the instantiation is not vacuous. -/
theorem start_h₀ : Start h₀ :=
  ⟨heap32_wf (by decide) (by decide), ⟨heap32_access (by decide) (by decide),
    heap32_access (by decide) (by decide)⟩, own_h₀⟩

/-- From `h₀`, in every interleaving, a finished `main` returns `1`, and no two threads are in
their critical sections at once. -/
theorem main_result_h₀ (po : POrc) {l : List (Ev Event Unit)} {k : Cfg St Heap Event K Nat}
    (hr : Reach prog po (k₀ h₀) l k) {th : Thr St Heap Event K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) : v = 1 :=
  main_result po start_h₀ hr hth hd hj

theorem excl_h₀ (po : POrc) {l : List (Ev Event Unit)} {k : Cfg St Heap Event K Nat}
    (hr : Reach prog po (k₀ h₀) l k) {i j : Tid} (hij : j ≠ i) {th u : Thr St Heap Event K Nat}
    (hi : k.get i = some th) (hj : k.get j = some u) (hc : crit th.status)
    (hc' : crit u.status) : False :=
  excl po start_h₀ hr hij hi hj hc hc'

/-- `main`'s result and the data cell's bytes when the run stops within `n` pool steps under
schedule `sch`. -/
def mainOut (n : Nat) (sch : Nat → Nat) : Option Nat :=
  match runN prog ⟨fun _ => Orc.zero, sch⟩ n (0, k₀ h₀) with
  | .ret _ (.inr (.ok (), k)) => (k.get .root).bind fun th => match th.status with
    | .done v => some v
    | _ => none
  | _ => none

-- main first (`A` blocks on the held lock, then wakes), `A` first, alternation, pseudo-random
#guard mainOut 60 (fun _ => 0) = some 1
#guard mainOut 60 (fun _ => 1) = some 1
#guard mainOut 60 (fun n => n) = some 1
#guard (List.range 16).all fun s => mainOut 80 (fun n => (n * 7 + s * 13) / 3 % 5) = some 1

end LLVM2Lean.Tests.IR.Concurrency.Rmw
