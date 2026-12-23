import LLVM2Lean.IR.Concurrency.MutexSpec
import LLVM2Lean.IR.Concurrency.LogicRace
import LLVM2Lean.IR.Concurrency.Bind.StepShape
import FVM.Libraries.Concurrency.PoolLogic.VCGen
import FVM.Core.Choice.Partial
import FVM.Core.Effects.Rets

/-!
# `N` threads increment a counter under the mutex

The pool's program logic (docs: threads and GPU launches, "The pool logic on LLVM threads"), on the
LLVM instance over the heap (`heapL`), written against the libraries only: the kit
(`PoolLogic/Kit.lean`), the simpler front end (`PoolLogic/Simple.lean`, `SSpec`), the heap's `i32`
cells (`IR/Concurrency/HeapKit.lean`) and the mutex's specification
(`IR/Concurrency/MutexSpec.lean`). For any `N ≥ 1` (with `N + 3 < 2³²`), `main` spawns worker `0`;
worker `k` spawns worker `k + 1` (if any), takes the lock, increments the counter at `pC`, marks its
cell `tC k` with `1`, releases the lock, joins its child; `main` joins worker `0`, takes the lock,
reads the counter, releases the lock and returns what it read. In every interleaving a finished
`main` returns `N` (`main_result`), for every `N`; the runs at the end execute the program for
`N = 2, 3, 4` under several schedules. No fault is reachable (`no_fault`): every lock code is at
most `N`, so its owner word fits 32 bits, and the error assertion allows no error.

**The lock codes.** The lock is `pthread_mutex_lock`'s compare-exchange (`mutexLockH`) with the
owner word of a code: `main` uses `0` (its id's), worker `k` uses `k + 1`, its index, not its id's
code. A relock is excluded by the holder's token (`MutexSpec.lean`), a cell of its own: with the
codes of the ids, the token would have to be found from a code the pool chooses at the spawn,
which this logic, with no ghost state, cannot express; with the indices, worker `k`'s token is
the cell `uC k` (`tok`).

**Counting without ghost state.** Each worker owns half of its mark cell `tC k`, the counter's
resource (`Rp`, protected by the lock) the other half of every mark, with the list `S` of the
workers whose mark is `1` and the counter at `S.length`. A worker in its critical section reads
the counter; its own half (poison) and the lock's half agree, so it is not in `S`; it writes the
counter plus one and its mark `1`, and adds itself to `S`. A worker hands its token and its half
mark (now `1`) to its joiner, with its child's; so `main`, after its join, owns every worker's
half mark at `1`, and in its critical section the lock's halves agree: every worker is in `S`,
which has no duplicates, so the counter is `N`.

**Race freedom over LLVM's byte labels.** The program over the heap logs no accesses, so the
same steps log them step by step (`progL`, `Prog.withLog`,
`FVM/Libraries/Memory/Binding/LogSteps.lean`), as LLVM labels them, byte by byte (`accN`: the lock's
compare-exchange `casAccs`, an acquiring update of the word's four bytes when the step goes on and
an acquiring read when it blocks; the release's exchange `xchgAccs`; the counter's plain load and
stores, the mark's plain store), and the proof carries over (`specL`, `PSpec.withLog`). Its proof
keeps the guard discipline (`guardedN`): the atomic cells are the lock word and the tokens (`shN`),
which no step accesses, and every other cell is guarded by the lock word's first byte (`gdN`). What
each assertion holds of the other cells is fixed (`ivW`, `iv_pm`): the counter in full with the
lock's resource, half of each mark with each of its holders; so only a step that takes the lock
gains any (`pm_step`), by the acquiring update of its compare-exchange, and only a release gives any
back, by the releasing exchange, the last access of its step. The atomic accesses are the lock
word's bytes, of one extent (`atomInN`), and no step creates a cell an earlier access touched
(`noReuseN`: every access is at a cell that the shared resource's guard keeps in existence). So
every graph of a logged run's byte events whose updates read the last write before them has no data
race and no apart race, under RC11 with LangRef's release sequence and under SC (`race_free_graph`),
and plain DRF-SC holds for the label functions whose SC graphs the logged runs realize (`drf_scA`,
and `drf_sc` for graphs with no atomic bytes of different extents at one cell; `Realizes` stays
the instance's obligation, docs: limits, "Unproved links for threaded programs"), on graphs whose
synchronising events are all `seq_cst` (`Graph.ScModes`): the lock's acquiring compare-exchange and
releasing exchange are not, so these statements hold vacuously on every graph with a lock or release
event. The logged runs log the expected accesses (`accsL`, `#guard`).

**The log is the steps' accesses.** Every run of a step that returns makes exactly the accesses
`accN` logs (`accs_lock`, `accs_unlock`, `accs_read`, `accs_incr`, `accs_quiet`): it is the run of
LLVM's instructions for them, in order (the compare-exchange and the exchange as `Inst.exec` runs
them, `lockCas_exec`, `unlockXchg_exec`; plain `i32` loads and stores), and `accN` is their labels
(`Inst.heapAccesses`) at the heaps around each; a lock step goes on exactly when its
compare-exchange took the lock (`lock_run`: `syncCasRes` reads `cmpxchgOk`,
`FVM.SyncObjects.Mutex.lockThen` goes on on it).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.MutexN

open Lean.Order Std.WP
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
  MemModel MProp
/-- The tests run as the main thread: nothing reads a thread's `Who` in these programs. -/
local instance : Who := Who.main

/-! ## The program -/

/-- The lock word, the counter, `main`'s token, worker `k`'s token: `i32` blocks 1, 2, 3, `4 + k`;
worker `k`'s mark: block `4 + N + k`. -/
def pL : Ptr := ptr32 1
def pC : Ptr := ptr32 2
def pM : Ptr := ptr32 3
def uC (k : Nat) : Ptr := ptr32 (4 + k)
def tC (N k : Nat) : Ptr := ptr32 (4 + N + k)

/-- `main`: `m0` spawns worker `0`, `m1 t` joins it, `m2` takes the lock, `m3` reads the counter,
`m4 x` releases the lock, `m5 x` finishes with `x`. Worker `k`: `w0 k` spawns worker `k + 1` if
`k + 1 < N`, `w1 k c` takes the lock (`c` its child), `w2 k c` increments and marks, `w3 k c`
releases the lock, `w4 k c` joins its child or finishes, `w5 k` finishes. -/
inductive K where
  | m0
  | m1 (t : Tid)
  | m2
  | m3
  | m4 (x : BitVec 32)
  | m5 (x : BitVec 32)
  | w0 (k : Nat)
  | w1 (k : Nat) (c : Option Tid)
  | w2 (k : Nat) (c : Option Tid)
  | w3 (k : Nat) (c : Option Tid)
  | w4 (k : Nat) (c : Option Tid)
  | w5 (k : Nat)

/-- A child's language state: its memory component is not read. -/
def st₀ : St := { mem := Mem.empty }

/-- The critical section's access: the counter plus one, the mark `1`. -/
def incr (N k : Nat) : M Unit :=
  load32 pC >>= fun v => syncInt 32 v >>= fun x => store32 pC (x + 1) >>= fun _ => store32 (tC N k) 1

/-- The end of worker `k`'s spawn step. -/
def spawnNext (N k : Nat) : Next St Heap K Nat :=
  if k + 1 < N then .spawn (.w0 (k + 1)) st₀ fun t => .w1 k (some t) else .cont (.w1 k none)

/-- The end of worker `k`'s join step. -/
def joinNext (k : Nat) : Option Tid → Next St Heap K Nat
  | some t => .block (.join t fun _ => .w5 k)
  | none => .done 0

def step (N : Nat) : Tid → K → M (Next St Heap K Nat)
  | _, .m0 => pure (.spawn (.w0 0) st₀ fun t => .m1 t)
  | _, .m1 t => pure (.block (.join t fun _ => .m2))
  | _, .m2 => mutexLockH 0 pL .m2 .m3
  | _, .m3 => load32 pC >>= fun v => syncInt 32 v >>= fun x => pure (.cont (.m4 x))
  | _, .m4 x => mutexUnlockH 0 pL (.m5 x)
  | _, .m5 x => pure (.done x.toNat)
  | _, .w0 k => pure (spawnNext N k)
  | _, .w1 k c => mutexLockH (k + 1) pL (.w1 k c) (.w2 k c)
  | _, .w2 k c => incr N k >>= fun _ => pure (.cont (.w3 k c))
  | _, .w3 k c => mutexUnlockH (k + 1) pL (.w4 k c)
  | _, .w4 k c => pure (joinNext k c)
  | _, .w5 _ => pure (.done 0)

def prog (N : Nat) : Prog St Heap Outcome Event K Nat Unit := { L := heapL, step := step N }

/-! ## Resources -/

section Spec

variable (N : Nat)

/-- Worker `k`'s mark for the marked list `S`: the bytes of `1` if `k ∈ S`, poison otherwise. -/
def mark (S : List Nat) (k : Nat) : BlockId × Nat → Option Byte :=
  if k ∈ S then bytes32 (tC N k) 1 else fun _ => none

/-- Worker `k`'s part before it starts: its token and half its mark, poison. -/
def W (k : Nat) : LProp := any32 (uC k) ∗ cell32 Perm.half (tC N k) fun _ => none

/-- Worker `k`'s part once it has incremented: its token and half its mark, `1`. -/
def Dn (k : Nat) : LProp := any32 (uC k) ∗ pt32 Perm.half (tC N k) 1

/-- The parts of the workers from `k` on. -/
def segW (k : Nat) : LProp := sepAll (List.range' k (N - k)) (W N)
def segD (k : Nat) : LProp := sepAll (List.range' k (N - k)) (Dn N)

/-- The lock's half of every mark, for the marked list `S`. -/
def marks (S : List Nat) : LProp :=
  sepAll (List.range N) fun k => cell32 Perm.half (tC N k) (mark N S k)

/-- The lock's half of every mark but worker `k`'s. -/
def marksBut (S : List Nat) (k : Nat) : LProp :=
  sepAll (List.range N) (upd (fun j => cell32 Perm.half (tC N j) (mark N S j)) k emp)

/-- **The counter's resource**: the marked workers `S` (distinct, below `N`), the counter at their
number, the lock's half of every mark. -/
def Rp : LProp := fun r => ∃ S : List Nat, (S.Nodup ∧ ∀ k ∈ S, k < N) ∧
  (pt32 Perm.full pC (BitVec.ofNat 32 S.length) ∗ marks N S) r

/-- The tokens: `main`'s (code `0`), worker `k`'s (code `k + 1`). -/
def tok (c : Nat) : LProp :=
  if c = 0 then any32 pM else if c ≤ N then any32 (uC (c - 1)) else fun _ => False

/-- The access guard of the lock word, the counter, the marks. -/
def Φ (g : Glob) : Prop :=
  AccessOK g pL 4 4 .write ∧ AccessOK g pC 4 4 .write ∧ ∀ k < N, AccessOK g (tC N k) 4 4 .write

def Guard : Heap → Prop := onGlob (Φ N)

/-- **The shared resource**: the guard and the lock protecting the counter. -/
abbrev Sh : Heap → LProp := fun h r => Guard N h ∧ lockRes pL (Rp N) (tok N) r

inductive Role where
  | main
  | wk (k : Nat)

/-- Worker `k`'s child: none when `k` is the last worker; otherwise worker `k + 1`, whose
permission it holds. -/
def childOk (P : Perms Role) (k : Nat) : Option Tid → Prop
  | some t => k + 1 < N ∧ P t = some (.wk (k + 1))
  | none => N ≤ k + 1

def Iv : Tid → Role → Perms Role → K → LProp
  | _, .main, _, .m0 => fun r => 0 < N ∧ (any32 pM ∗ segW N 0) r
  | _, .main, P, .m1 t => fun r => P t = some (.wk 0) ∧ any32 pM r
  | _, .main, _, .m2 => any32 pM ∗ segD N 0
  | _, .main, _, .m3 => heldRes pL 0 (Rp N) ∗ segD N 0
  | _, .main, _, .m4 x => fun r => x = BitVec.ofNat 32 N ∧ (heldRes pL 0 (Rp N) ∗ segD N 0) r
  | _, .main, _, .m5 x => fun r => x = BitVec.ofNat 32 N ∧ (any32 pM ∗ segD N 0) r
  | _, .wk k, _, .w0 k' => fun r => k = k' ∧ k < N ∧ segW N k r
  | _, .wk k, P, .w1 k' c => fun r => (k = k' ∧ k < N ∧ childOk N P k c) ∧ W N k r
  | _, .wk k, P, .w2 k' c => fun r => (k = k' ∧ k < N ∧ childOk N P k c) ∧
    (heldRes pL (k + 1) (Rp N) ∗ cell32 Perm.half (tC N k) fun _ => none) r
  | _, .wk k, P, .w3 k' c => fun r => (k = k' ∧ k < N ∧ childOk N P k c) ∧
    (heldRes pL (k + 1) (Rp N) ∗ pt32 Perm.half (tC N k) 1) r
  | _, .wk k, P, .w4 k' c => fun r => (k = k' ∧ k < N ∧ childOk N P k c) ∧ Dn N k r
  | _, .wk k, _, .w5 k' => fun r => k = k' ∧ k < N ∧ segD N k r
  | _, _, _, _ => fun _ => False

def Po : Tid → Role → Nat → LProp
  | _, .main, v => fun r => v = N ∧ (any32 pM ∗ segD N 0) r
  | _, .wk k, _ => segD N k

/-- `main` joins worker `0`, keeping its token; worker `k` joins worker `k + 1`, keeping its part. -/
def Jn : Tid → Role → Perms Role → Tid → (Nat → K) → LProp
  | _, .main, P, t, f => joinTo P t f (.wk 0) (fun _ => .m2) (any32 pM)
  | _, .wk k, P, t, f => joinTo P t f (.wk (k + 1)) (fun _ => .w5 k) fun r => k < N ∧ Dn N k r

/-- No error: every lock code is at most `N`, so its owner word fits 32 bits (`N + 3 < 2 ^ 32`),
and the mutex's triples need no allowance for `ownerErr`. -/
def QEn {τ : Type} : τ → HEAssn := fun _ _ _ _ _ => False

end Spec

/-! ## Facts on the resources -/

theorem range'_succ {N k : Nat} (h : k < N) :
    List.range' k (N - k) = k :: List.range' (k + 1) (N - (k + 1)) := by
  rw [show N - k = (N - (k + 1)) + 1 by omega]; rfl

theorem segW_succ {N k : Nat} (h : k < N) : segW N k = (W N k ∗ segW N (k + 1)) := by
  simp only [segW, range'_succ h, sepAll]

theorem segD_succ {N k : Nat} (h : k < N) : segD N k = (Dn N k ∗ segD N (k + 1)) := by
  simp only [segD, range'_succ h, sepAll]

theorem segD_end {N k : Nat} (h : N ≤ k) : segD N k = emp := by
  simp only [segD, show N - k = 0 by omega]; rfl

theorem tok_zero (N : Nat) : tok N 0 = any32 pM := rfl

theorem tok_succ {N k : Nat} (h : k < N) : tok N (k + 1) = any32 (uC k) := by
  simp [tok, show k + 1 ≤ N by omega]

theorem tok_excl (N c : Nat) : ∀ r, (tok N c ∗ tok N c) r → False := by
  unfold tok
  split
  · exact fun _ => sep_full_full any32_full any32_full
  · split
    · exact fun _ => sep_full_full any32_full any32_full
    · exact fun _ h => sep_elim_left h fun _ h => h

/-- The bytes of an `i32` are not poison. -/
theorem bytes32_some (p : Ptr) (x : BitVec 32) : bytes32 p x (loc32 p) ≠ none := by
  simp [bytes32, length_encode]

/-- The marks with worker `k` picked out. -/
theorem marks_pick {N k : Nat} (hk : k < N) (S : List Nat) :
    marks N S = (cell32 Perm.half (tC N k) (mark N S k) ∗ marksBut N S k) :=
  sepAll_pick _ (List.mem_range.2 hk) List.nodup_range

/-- **`main`'s marks against the lock's**: every worker below `N` is marked. -/
theorem all_marked {N : Nat} {S : List Nat} {A B : LProp} {r : LRes}
    (h : ((segD N 0 ∗ A) ∗ (marks N S ∗ B)) r) : ∀ k < N, k ∈ S := by
  intro k hk
  have hD : segD N 0 = (Dn N k ∗ sepAll (List.range N) (upd (Dn N) k emp)) := by
    rw [segD, Nat.sub_zero, ← List.range_eq_range']
    exact sepAll_pick _ (List.mem_range.2 hk) List.nodup_range
  rw [hD, marks_pick hk] at h
  have e := hasCell_agree
    (hasCell_sep_l (fun _ h => hasCell_sep_l (fun _ h => hasCell_sep_l
      (fun _ h => hasCell_sep_r (cell32_has (loc32_mem (tC N k))) h) h) h) h)
    (hasCell_sep_r (fun _ h => hasCell_sep_l (fun _ h => hasCell_sep_l
      (cell32_has (loc32_mem (tC N k))) h) h) h)
  by_cases hS : k ∈ S
  · exact hS
  · simp only [mark, hS, ↓reduceIte] at e
    exact (bytes32_some _ _ e).elim

/-- A list of distinct numbers below `N` containing every number below `N` has length `N`. -/
theorem length_of_all {N : Nat} {S : List Nat} (hnd : S.Nodup) (hlt : ∀ k ∈ S, k < N)
    (hall : ∀ k < N, k ∈ S) : S.length = N := by
  have h1 := List.Nodup.length_le_of_subset hnd fun k hk => List.mem_range.2 (hlt k hk)
  have h2 := List.Nodup.length_le_of_subset List.nodup_range fun k hk => hall k (List.mem_range.1 hk)
  simp only [List.length_range] at h1 h2
  omega

theorem segW_end {N k : Nat} (h : N ≤ k) : segW N k = emp := by
  simp only [segW, show N - k = 0 by omega]; rfl


/-- Marking `k` changes no other mark. -/
theorem marksBut_cons {N k : Nat} (S : List Nat) : marksBut N (k :: S) k = marksBut N S k := by
  unfold marksBut
  congr 1; funext j
  by_cases h : j = k
  · subst h; simp [upd]
  · simp [upd, h, mark, List.mem_cons]

theorem mark_self {N k : Nat} {S : List Nat} : mark N (k :: S) k = bytes32 (tC N k) 1 := by
  simp [mark]

theorem mark_not {N k : Nat} {S : List Nat} (h : k ∉ S) : mark N S k = fun _ => none := by
  simp [mark, h]

/-- **A worker's own half mark, poison, against the lock's**: it is not marked yet. -/
theorem not_marked {N k : Nat} {S : List Nat} {A B : LProp} {r : LRes}
    (h : ((cell32 Perm.half (tC N k) (mark N S k) ∗ A) ∗
      (cell32 Perm.half (tC N k) (fun _ => none) ∗ B)) r) : k ∉ S := by
  intro hS
  have e := hasCell_agree (hasCell_sep_l (fun _ h => hasCell_sep_l (cell32_has (loc32_mem _)) h) h)
    (hasCell_sep_r (fun _ h => hasCell_sep_l (cell32_has (loc32_mem _)) h) h)
  simp only [mark, hS, ↓reduceIte] at e
  exact bytes32_some _ _ e

theorem ofNat_succ (n : Nat) : BitVec.ofNat 32 n + 1 = BitVec.ofNat 32 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

/-! ## The threads' steps -/

abbrev StepT (N : Nat) (i : Tid) (x : Role) (P : Perms Role) (c : K) : Prop :=
  LTriple heapL (step N i c) (withS heapL (Sh N) (MProp.lift (Iv N i x P c)))
    (fun nx => withS heapL (Sh N) (nxS heapL (Iv N) (Po N) (Jn N) i x P nx)) (QEn i)
    (fun _ => True)

section Steps

variable {N : Nat}

/-- The steps' obligations: the assertions unfolded, the tokens' lemmas. -/
local macro "mn_vc" : tactic =>
  `(tactic| lvcgen [Iv, Po, Jn, joinTo, W, Dn, Φ, QEn] using tok_excl, tok_succ, pt32_any32)

theorem triple_m0 (i : Tid) (P : Perms Role) : StepT N i .main P .m0 :=
  LTriple.retS fun _ _ _ _ ⟨hN, h⟩ => nxA_spawn (Role.wk 0) fun _ _ _ =>
    sep_mono_l (fun _ h => ⟨Perms.add_self _ _ _, h⟩) (sep_mono (fun _ h => ⟨rfl, hN, h⟩) _ h)

theorem triple_m1 (i t : Tid) (P : Perms Role) : StepT N i .main P (.m1 t) := by mn_vc

theorem triple_m2 (i : Tid) (P : Perms Role) : StepT N i .main P .m2 := by mn_vc

/-- **`main` reads the counter**: its marks, all `1`, against the lock's say every worker is
marked, so the counter is `N`. -/
theorem triple_m3 (i : Tid) (P : Perms Role) : StepT N i .main P .m3 := by
  refine (LTriple.exists (P := fun S _ s _ r => (S.Nodup ∧ ∀ k ∈ S, k < N) ∧
    (onGlob (Φ N) (heapL.get s) ∧ (pt32 Perm.full pC (BitVec.ofNat 32 S.length) ∗
      (marks N S ∗ (lockRes pL (Rp N) (tok N) ∗ (pt32 Perm.half pL (ownerWord 0) ∗ segD N 0)))) r))
    fun S => LTriple.pure_pre fun ⟨hnd, hlt⟩ => ?body).pre fun _ _ _ r hr => ?conv
  case body =>
    refine LTriple.bind (triple_load32 (Φ := Φ N) (fun _ h => h.2.1.toRead) _ _ _) fun v =>
      LTriple.pure_pre fun hv => ?_
    subst hv
    simp only [syncInt_i32, pure_bind]
    refine LTriple.ret fun _ _ _ r ⟨hg, hr⟩ => withS_guard.2 ⟨hg, ?_⟩
    have hall := all_marked (N := N) (S := S) (A := pt32 Perm.half pL (ownerWord 0))
      (B := pt32 Perm.full pC (BitVec.ofNat 32 S.length) ∗ lockRes pL (Rp N) (tok N))
      (by sep_frame hr)
    have hR : ∀ r, (pt32 Perm.full pC (BitVec.ofNat 32 S.length) ∗ marks N S) r → Rp N r :=
      fun _ h => ⟨S, ⟨hnd, hlt⟩, h⟩
    have h' : (Rp N ∗ (lockRes pL (Rp N) (tok N) ∗ (pt32 Perm.half pL (ownerWord 0) ∗ segD N 0))) r :=
      sep_mono_l hR (by sep_frame hr)
    rw [length_of_all hnd hlt hall]
    exact SepTactic.sep_pure.2 ⟨rfl, (by sep_frame h' : (lockRes pL (Rp N) (tok N) ∗
      ((pt32 Perm.half pL (ownerWord 0) ∗ Rp N) ∗ segD N 0)) r)⟩
  case conv =>
    obtain ⟨hg, hr⟩ := withS_guard.1 hr
    have hr' : (lockRes pL (Rp N) (tok N) ∗ ((pt32 Perm.half pL (ownerWord 0) ∗ Rp N) ∗
      segD N 0)) r := hr
    obtain ⟨S, hS⟩ := sep_exists_l.1 (by sep_frame hr' :
      (Rp N ∗ (lockRes pL (Rp N) (tok N) ∗ (pt32 Perm.half pL (ownerWord 0) ∗ segD N 0))) r)
    obtain ⟨hφ, hS⟩ := SepTactic.pure_sep.1 hS
    exact ⟨S, hφ, hg, by sep_frame hS⟩

theorem triple_m4 (i : Tid) (x : BitVec 32) (P : Perms Role) : StepT N i .main P (.m4 x) := by
  mn_vc

theorem triple_m5 (hN : N + 3 < 2 ^ 32) (i : Tid) (x : BitVec 32) (P : Perms Role) :
    StepT N i .main P (.m5 x) :=
  LTriple.retS fun _ _ _ _ ⟨hx, h⟩ =>
    ⟨by subst hx; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], h⟩

theorem triple_w0 (i : Tid) (k k' : Nat) (P : Perms Role) : StepT N i (.wk k) P (.w0 k') := by
  refine LTriple.retS fun _ _ _ r ⟨e, hk, h⟩ => ?_
  subst e
  rw [segW_succ hk] at h
  unfold spawnNext
  split
  · exact nxA_spawn (Role.wk (k + 1)) fun _ _ _ =>
      sep_mono_l (fun _ h => ⟨⟨rfl, hk, by assumption, Perms.add_self _ _ _⟩, h⟩)
        (sep_mono (fun _ h => ⟨rfl, by assumption, h⟩) _ h)
  · rw [segW_end (N := N) (k := k + 1) (by omega), sep_emp] at h
    exact ⟨⟨rfl, hk, show N ≤ k + 1 by omega⟩, h⟩

/-- **Worker `k` takes the lock** with the code `k + 1`, whose owner word fits 32 bits (`hN`). -/
theorem triple_w1 (hN : N + 3 < 2 ^ 32) (i : Tid) (k k' : Nat) (c : Option Tid) (P : Perms Role) :
    StepT N i (.wk k) P (.w1 k' c) := by mn_vc

/-- **The increment**, by worker `k` holding the lock: the counter from `|S|` to `|S| + 1`, its
mark `1`, itself added to the marked list. -/
theorem triple_w2 (i : Tid) (k k' : Nat) (c : Option Tid) (P : Perms Role) :
    StepT N i (.wk k) P (.w2 k' c) :=
  LTriple.pure_preS fun ⟨e, hk, hc⟩ => by
    subst e
    refine (LTriple.exists (P := fun S _ s _ r => ((S.Nodup ∧ ∀ j ∈ S, j < N) ∧ k ∉ S) ∧
      (onGlob (Φ N) (heapL.get s) ∧ (pt32 Perm.full pC (BitVec.ofNat 32 S.length) ∗
        (cell32 Perm.half (tC N k) (fun _ => none) ∗ (cell32 Perm.half (tC N k) (fun _ => none) ∗
          (marksBut N S k ∗ (lockRes pL (Rp N) (tok N) ∗ pt32 Perm.half pL (ownerWord (k + 1))))))) r))
      fun S => LTriple.pure_pre fun ⟨⟨hnd, hlt⟩, hkS⟩ => ?body).pre fun _ _ _ r hr => ?conv
    case body =>
      -- the counter: read, then written plus one
      refine LTriple.bind (LTriple.bind (triple_load32 (Φ := Φ N) (fun _ h => h.2.1.toRead) _ _ _)
        fun v => LTriple.pure_pre fun hv => ?_) fun _ => LTriple.ret fun _ _ _ r h => h
      subst hv
      simp only [syncInt_i32, pure_bind]
      refine LTriple.bind ((triple_store32 (Φ := Φ N) (fun _ h => h.2.1) _ _).pre
        fun _ _ _ r ⟨hg, hr⟩ => ⟨hg, sep_mono_l pt32_any32 hr⟩) fun _ => ?_
      -- the mark: the two halves, poison, make it whole; written `1`; split again
      have hst := triple_store32 (Φ := Φ N) (QE := QEn i) (D := fun _ => True)
        (fun _ h => h.2.2 k hk) 1 (pt32 Perm.full pC (BitVec.ofNat 32 S.length + 1) ∗
          (marksBut N S k ∗ (lockRes pL (Rp N) (tok N) ∗ pt32 Perm.half pL (ownerWord (k + 1)))))
      refine LTriple.conseq hst ?pre ?post fun _ _ _ _ h => h
      case pre =>
        rintro _ _ _ r ⟨hg, hr⟩
        refine ⟨hg, ?_⟩
        have h' : ((cell32 Perm.half (tC N k) (fun _ => none) ∗
            cell32 Perm.half (tC N k) (fun _ => none)) ∗
            (pt32 Perm.full pC (BitVec.ofNat 32 S.length + 1) ∗ (marksBut N S k ∗
              (lockRes pL (Rp N) (tok N) ∗ pt32 Perm.half pL (ownerWord (k + 1)))))) r :=
          by sep_frame hr
        rw [cell32_halves] at h'
        exact sep_mono_l (fun _ h => ⟨_, h⟩) h'
      case post =>
        rintro _ _ _ _ r ⟨hg, hr⟩
        refine withS_guard.2 ⟨hg, SepTactic.sep_pure.2 ⟨⟨rfl, hk, hc⟩, ?_⟩⟩
        rw [← pt32_halves] at hr
        have hR : ∀ r', (pt32 Perm.full pC (BitVec.ofNat 32 (S.length + 1)) ∗
            (pt32 Perm.half (tC N k) 1 ∗ marksBut N S k)) r' → Rp N r' := fun r' h =>
          ⟨k :: S, ⟨List.nodup_cons.2 ⟨hkS, hnd⟩, fun j hj => by
            rcases List.mem_cons.1 hj with rfl | hj
            · exact hk
            · exact hlt j hj⟩, by
            rw [marks_pick hk, mark_self, marksBut_cons]; exact h⟩
        have h' : ((pt32 Perm.full pC (BitVec.ofNat 32 (S.length + 1)) ∗
            (pt32 Perm.half (tC N k) 1 ∗ marksBut N S k)) ∗ (lockRes pL (Rp N) (tok N) ∗
              (pt32 Perm.half pL (ownerWord (k + 1)) ∗ pt32 Perm.half (tC N k) 1))) r := by
          rw [← ofNat_succ]; exact by sep_frame hr
        exact (by sep_frame h' using hR : (lockRes pL (Rp N) (tok N) ∗
          ((pt32 Perm.half pL (ownerWord (k + 1)) ∗ Rp N) ∗ pt32 Perm.half (tC N k) 1)) r)
    case conv =>
      obtain ⟨hg, hr⟩ := withS_guard.1 hr
      have hr' : (lockRes pL (Rp N) (tok N) ∗ ((pt32 Perm.half pL (ownerWord (k + 1)) ∗ Rp N) ∗
        cell32 Perm.half (tC N k) fun _ => none)) r := hr
      obtain ⟨S, hS⟩ := sep_exists_l.1 (by sep_frame hr' :
        (Rp N ∗ (lockRes pL (Rp N) (tok N) ∗ (pt32 Perm.half pL (ownerWord (k + 1)) ∗
          cell32 Perm.half (tC N k) fun _ => none))) r)
      obtain ⟨hφ, hS⟩ := SepTactic.pure_sep.1 hS
      rw [marks_pick hk] at hS
      have hkS : k ∉ S := not_marked (N := N) (A := marksBut N S k ∗
        pt32 Perm.full pC (BitVec.ofNat 32 S.length))
        (B := lockRes pL (Rp N) (tok N) ∗ pt32 Perm.half pL (ownerWord (k + 1)))
        (by sep_frame hS)
      rw [mark_not hkS] at hS
      exact ⟨S, ⟨hφ, hkS⟩, hg, by sep_frame hS⟩

/-- **Worker `k` releases the lock** with the code `k + 1`. -/
theorem triple_w3 (hN : N + 3 < 2 ^ 32) (i : Tid) (k k' : Nat) (c : Option Tid) (P : Perms Role) :
    StepT N i (.wk k) P (.w3 k' c) := by mn_vc

theorem triple_w4 (i : Tid) (k k' : Nat) (c : Option Tid) (P : Perms Role) :
    StepT N i (.wk k) P (.w4 k' c) :=
  LTriple.retS fun _ _ _ _ ⟨⟨e, hk, hc⟩, h⟩ => by
    subst e
    cases c with
    | some t => exact ⟨⟨_, hc.2⟩, ⟨hc.2, fun _ => rfl⟩, hk, h⟩
    | none =>
      show segD N k _
      rw [segD_succ hk, segD_end hc, sep_emp]; exact h

theorem triple_w5 (i : Tid) (k k' : Nat) (P : Perms Role) : StepT N i (.wk k) P (.w5 k') := by
  mn_vc

end Steps

/-! ## The specification and its consequences -/

def spec (N : Nat) (hN : N + 3 < 2 ^ 32) : SSpec (prog N) Role where
  S := Sh N
  Inv := Iv N
  Post := Po N
  Jn := Jn N
  QE := QEn
  triple i x P c := by
    cases x <;> cases c
    case main.m0 => exact triple_m0 i P
    case main.m1 t => exact triple_m1 i t P
    case main.m2 => exact triple_m2 i P
    case main.m3 => exact triple_m3 i P
    case main.m4 x => exact triple_m4 i x P
    case main.m5 x => exact triple_m5 hN i x P
    case wk.w0 k k' => exact triple_w0 i k k' P
    case wk.w1 k k' c => exact triple_w1 hN i k k' c P
    case wk.w2 k k' c => exact triple_w2 i k k' c P
    case wk.w3 k k' c => exact triple_w3 hN i k k' c P
    case wk.w4 k k' c => exact triple_w4 i k k' c P
    case wk.w5 k k' => exact triple_w5 i k k' P
    all_goals exact LTriple.of_falseS fun _ _ _ _ h => h
  join i x P t f xt v a hxt h := by
    cases x with
    | main => exact joinTo_join hxt h fun _ h => h
    | wk k =>
      refine joinTo_join hxt h fun _ h => ?_
      have hk : k < N := sep_elim_left h fun _ h => h.1
      exact ⟨rfl, hk, by rw [segD_succ hk]; exact sep_mono_l (fun _ h => h.2) h⟩

/-! ## The start -/

/-- The start heap: the lock word and the counter `0`, the tokens and the marks poison. -/
def h₀ (N : Nat) : Heap := heap32 (2 * N + 3) [(1, 0), (2, 0)]

/-- The pool's start: `main` alone, at `m0`. -/
def k₀ (N : Nat) : Cfg St Heap Event K Nat := Cfg.init (h₀ N) st₀ .m0

def g₀ : Ghost Role := Ghost.start fun _ => .main

theorem h₀_guard {N : Nat} : Guard N (h₀ N) :=
  ⟨heap32_access (b := 1) (by decide) (show 1 ≤ 2 * N + 3 by omega),
    heap32_access (b := 2) (by decide) (show 2 ≤ 2 * N + 3 by omega),
    fun k hk => heap32_access (b := 4 + N + k) (show 0 < 4 + N + k by omega)
      (show 4 + N + k ≤ 2 * N + 3 by omega)⟩

/-- The blocks of the tokens and of the marks hold poison. -/
theorem init_poison {b : Nat} (hb : 3 ≤ b) :
    ∀ l, cells32 (ptr32 b) l → (init32 [(1, (0 : BitVec 32)), (2, 0)])[l]? = none :=
  fun l hl => by
    have h1 : @Eq Nat l.1 b := hl.1
    rw [init32_ne (b := 1) fun e => by have h2 : @Eq Nat l.1 1 := e; omega,
      init32_ne (b := 2) fun e => by have h2 : @Eq Nat l.1 2 := e; omega, init32_nil]

theorem mark_nil {N k : Nat} : mark N [] k = fun _ => none := by simp [mark]

/-- **The start heap's view**: the lock free with the counter `0` and the lock's half of every
mark, poison; `main`'s token, and every worker's token and half mark. -/
theorem own_start {N : Nat} :
    own (lockRes pL (Rp N) (tok N) ∗ (any32 pM ∗ segW N 0)) (h₀ N) := by
  refine own_mono (fun r hr => ?_) (own_heap32 (2 * N + 3) [(1, 0), (2, 0)])
  rw [show 2 * N + 3 = 3 + (N + N) by omega, ← List.range'_append_1 (s := 1) (m := 3) (n := N + N),
    ← List.range'_append_1 (s := 1 + 3) (m := N) (n := N), sepAll_append, sepAll_append,
    List.range'_eq_map_range (s := 1 + 3), List.range'_eq_map_range (s := 1 + 3 + N), sepAll_map,
    sepAll_map] at hr
  simp only [List.range', sepAll, sep_emp] at hr
  have hL : ∀ r, cell32 Perm.full (ptr32 1) (fun l => (init32 [(1, (0 : BitVec 32)), (2, 0)])[l]?) r →
      pt32 Perm.full pL 0 r := cell32_congr fun _ hl => init32_head hl
  have hC : ∀ r, cell32 Perm.full (ptr32 2) (fun l => (init32 [(1, (0 : BitVec 32)), (2, 0)])[l]?) r →
      pt32 Perm.full pC (BitVec.ofNat 32 ([] : List Nat).length) r :=
    cell32_congr fun l hl => by
      rw [init32_ne (b := 1) (by rw [hl.1]; decide)]; exact init32_head hl
  have hT : ∀ r, sepAll (List.range N) (fun k => cell32 Perm.full (ptr32 (4 + k))
      fun l => (init32 [(1, (0 : BitVec 32)), (2, 0)])[l]?) r →
      sepAll (List.range N) (fun k => any32 (uC k)) r :=
    sepAll_mono fun _ _ _ h => ⟨_, h⟩
  have hM : ∀ r, sepAll (List.range N) (fun k => cell32 Perm.full (ptr32 (4 + N + k))
      fun l => (init32 [(1, (0 : BitVec 32)), (2, 0)])[l]?) r →
      (marks N [] ∗ sepAll (List.range N) fun k => cell32 Perm.half (tC N k) fun _ => none) r := by
    intro r h
    show (sepAll (List.range N) (fun k => cell32 Perm.half (tC N k) (mark N [] k)) ∗ _) r
    rw [← sepAll_sep]
    refine sepAll_mono (fun k _ r h => ?_) r h
    rw [mark_nil, cell32_halves]
    exact cell32_congr (init_poison (by omega)) r h
  have h' : (pt32 Perm.full pL 0 ∗ pt32 Perm.full pC (BitVec.ofNat 32 ([] : List Nat).length) ∗
      any32 pM ∗ sepAll (List.range N) (fun k => any32 (uC k)) ∗ marks N [] ∗
        sepAll (List.range N) fun k => cell32 Perm.half (tC N k) fun _ => none) r := by
    sep_frame using hL, hC, cell32_any32, hT, hM
  have hLR : ∀ r, (pt32 Perm.full pL 0 ∗
      pt32 Perm.full pC (BitVec.ofNat 32 ([] : List Nat).length) ∗ marks N []) r →
      lockRes pL (Rp N) (tok N) r :=
    fun _ h => lockRes_free _ (sep_mono (fun _ h => ⟨[], ⟨List.nodup_nil, nofun⟩, h⟩) _ h)
  have hW : segW N 0 = (sepAll (List.range N) (fun k => any32 (uC k)) ∗
      sepAll (List.range N) fun k => cell32 Perm.half (tC N k) fun _ => none) := by
    rw [segW, Nat.sub_zero, ← List.range_eq_range', ← sepAll_sep]; rfl
  rw [hW]
  sep_frame h' using hLR

theorem start_inv (N : Nat) (hN : N + 3 < 2 ^ 32) (h1 : 0 < N) (po : POrc) :
    PInv (spec N hN).toPSpec po g₀ (k₀ N) :=
  (spec N hN).init po .main (heap32_wf (by omega) (by simp <;> omega))
    (own_mono (fun _ h => SepTactic.pure_sep.2 ⟨h₀_guard, SepTactic.sep_pure.2 ⟨h1, h⟩⟩) own_start)

/-- **A finished `main` returns `N`**, in every interleaving, for every `N`. -/
theorem main_result (N : Nat) (hN : N + 3 < 2 ^ 32) (h1 : 0 < N) (po : POrc)
    {l : List (Ev Event Unit)} {k : Cfg St Heap Event K Nat} (hr : Reach (prog N) po (k₀ N) l k)
    {th : Thr St Heap Event K Nat} {v : Nat} (hth : k.get .root = some th)
    (hd : th.status = .done v) (hj : th.joined = false) : v = N := by
  obtain ⟨x, hx, hown⟩ := (spec N hN).adequacy_done (start_inv N hN h1 po) hr hth hd hj
  obtain rfl : x = .main := hx (by simp [k₀, Cfg.init])
  exact own_elim hown fun _ h => h.1

/-- **No fault is reachable** in any interleaving: no UB, no join fault, and no owner word that
does not fit 32 bits, since the error assertion allows no error (`QEn`). -/
theorem no_fault (N : Nat) (hN : N + 3 < 2 ^ 32) (h1 : 0 < N) (po : POrc)
    {l l' : List (Ev Event Unit)} {k k' : Cfg St Heap Event K Nat}
    (hr : Reach (prog N) po (k₀ N) l k) {i : Tid} {f : Fault Outcome}
    (he : MoveFault (prog N) po k i l' f k') : False := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, h⟩ := fault_err _ (start_inv N hN h1 po) hr he
  exact h

/-! ## The runs -/

/-- `main`'s result when the run stops within `n` pool steps under schedule `sch`. -/
def mainOut (N n : Nat) (sch : Nat → Nat) : Option Nat :=
  match runN (prog N) ⟨fun _ => Orc.zero, sch⟩ n (0, k₀ N) with
  | .ret _ (.inr (.ok (), k)) => (k.get .root).bind fun th => match th.status with
    | .done v => some v
    | _ => none
  | _ => none

-- two, three and four workers: in order, last first, alternation, pseudo-random
#guard mainOut 2 200 (fun _ => 0) = some 2
#guard mainOut 3 200 (fun _ => 1) = some 3
#guard mainOut 4 300 (fun n => n) = some 4
#guard (List.range 8).all fun s => mainOut 3 300 (fun n => (n * 7 + s * 13) / 3 % 5) = some 3

/-! ## The byte accesses, logged step by step -/

/-- Whether a step goes on: at the end of a lock step, whether its compare-exchange took the lock
(`mutexLockH` goes on exactly then, and blocks otherwise). -/
def wentOn : Except Outcome (Next St Heap K Nat) → Bool
  | .ok (.cont _) => true
  | _ => false

/-- **The byte accesses of each step**, as LLVM labels them (`IR/Concurrency/LogicRace.lean`):
taking the lock, the compare-exchange of the lock word (an acquiring update when the step goes on,
an acquiring read when it blocks); releasing it, the exchange (a releasing update); `main`'s read
of the counter, a plain load; a worker's increment, a plain load of the counter, then plain stores
of the counter and of its mark. The other steps access no memory. -/
def accN (N : Nat) (_ : Tid) (c : K) (h : Heap) (r : Except Outcome (Next St Heap K Nat))
    (h' : Heap) : List ByteAcc :=
  match c with
  | .m2 | .w1 _ _ => casAccs pL (wentOn r) h h'
  | .m3 => loadAccs pC h
  | .m4 _ | .w3 _ _ => xchgAccs pL h h'
  | .w2 k _ => loadAccs pC h ++ (storeAccs pC h' ++ storeAccs (tC N k) h')
  | _ => []

/-- **The program logging its byte accesses step by step** (`Prog.withLog`). -/
abbrev progL (N : Nat) :
    Prog (St × List ByteAcc) (WithLog Heap ByteAcc) Outcome Event K Nat ByteAcc :=
  (prog N).withLog (accN N)

/-- Its specification: the counter's, the log not read (`PSpec.withLog`). -/
abbrev specL (N : Nat) (hN : N + 3 < 2 ^ 32) : PSpec (progL N) Role :=
  (spec N hN).toPSpec.withLog (accN N)

/-- The start, with empty logs. -/
def k₀L (N : Nat) : Cfg (St × List ByteAcc) (WithLog Heap ByteAcc) Event K Nat :=
  Cfg.init ⟨h₀ N, []⟩ (st₀, []) .m0

theorem start_invL (N : Nat) (hN : N + 3 < 2 ^ 32) (h1 : 0 < N) (po : POrc) :
    PInv (specL N hN) po g₀ (k₀L N) :=
  PInv.withLog_init (spec N hN).toPSpec (accN N) po (s₀ := st₀) (c₀ := K.m0) .main
    (heap32_wf (by omega) (by simp <;> omega))
    (own_mono (fun _ h => SepTactic.pure_sep.2 ⟨h₀_guard, SepTactic.sep_pure.2 ⟨h1, h⟩⟩) own_start :
      own ((spec N hN).S (h₀ N) ∗ (spec N hN).Inv .root .main Perms.empty .m0) (h₀ N))

/-! ## The atomic accesses: the lock word, in one extent -/

/-- The one extent of the atomic accesses: the lock word, an `i32`. -/
def exN (_ : ByteLoc) : AccLoc := .of pL (.int 32)

/-- A plain access is not atomic. -/
theorem not_atomic_na {w : ByteAcc} (hm : w.mode.md = .na) (ha : w.isAtomic = true) : False := by
  have h' : Concurrency.ModeClass.atomic w.mode.md = true := ha
  rw [hm] at h'
  exact absurd h' (by decide)

/-- **Every atomic access a step logs is a byte of the lock word's `i32`.** -/
theorem accN_atomic {N : Nat} {i : Tid} {c : K} {h h' : Heap}
    {r : Except Outcome (Next St Heap K Nat)} {w : ByteAcc} (hw : w ∈ accN N i c h r h')
    (hat : w.isAtomic = true) : w.mode.OfExt (.of pL (.int 32)) := by
  cases c <;> dsimp only [accN] at hw
  case m2 | w1 =>
    obtain ⟨j, -, -, hm, -⟩ := mem_casAccs hw
    unfold ByteMode.OfExt; rw [hm]
  case m4 | w3 =>
    obtain ⟨j, -, -, hm, -⟩ := mem_xchgAccs hw
    unfold ByteMode.OfExt; rw [hm]
  case m3 =>
    obtain ⟨j, -, -, hm, -⟩ := mem_loadAccs hw
    exact (not_atomic_na hm hat).elim
  case w2 k c =>
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨j, -, -, hm, -⟩ := mem_loadAccs hw
      exact (not_atomic_na hm hat).elim
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨j, -, -, hm, -⟩ := mem_storeAccs hw
      exact (not_atomic_na hm hat).elim
    · obtain ⟨j, -, -, hm, -⟩ := mem_storeAccs hw
      exact (not_atomic_na hm hat).elim
  all_goals exact (List.not_mem_nil hw).elim

/-- **The atomic accesses of each byte have one extent**: every one is a byte of the lock word's
`i32` (`PSpec.AtomIn` with `ByteMode.OfExt`). -/
theorem atomInN (N : Nat) (hN : N + 3 < 2 ^ 32) :
    (specL N hN).AtomIn fun y (m : ByteMode) => m.OfExt (exN y) := by
  intro i x P c o s h as a _ l res s' hrun w hw y _ hat
  obtain ⟨res₀, -, -, he⟩ := Prog.withLog_step hrun
  rw [he] at hw
  exact accN_atomic hw hat

/-! ## Race freedom and DRF-SC over byte labels -/

/-- The cells accessed only atomically: the lock word's block, and the blocks of the tokens
(`main`'s, the workers'), which no step accesses. -/
def shN (N : Nat) (y : ByteLoc) : Prop :=
  @Eq Nat y.1 1 ∨ @Eq Nat y.1 3 ∨ (@LE.le Nat _ 4 y.1 ∧ @LT.lt Nat _ y.1 (4 + N))

/-- Every cell's guard: the lock word's first byte. -/
def gdN (_ : ByteLoc) : ByteLoc := (AccLoc.of pL (.int 32)).byte 0

/-- **The counter's graphs have no race, apart races included**, given the guard discipline and
no reuse (`race_free_bytes`). -/
theorem race_free_graph_of (N : Nat) (hN : N + 3 < 2 ^ 32) (h1 : 0 < N)
    (hG : (specL N hN).Guarded (shN N) gdN) (hNR : ∀ po, NoReuse (progL N) po (k₀L N)) {O : Type}
    (po : POrc) {Lf : List (Ev Event ByteAcc)}
    {kf : Cfg (St × List ByteAcc) (WithLog Heap ByteAcc) Event K Nat}
    (hr : Reach (progL N) po (k₀L N) Lf kf) (obs : Event → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph ByteMode ByteLoc Byte O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) (hrf : RfLast obs Lf G) :
    G.NoApartAtomics ∧
      (¬ G.Racy ((RC11.hb RC11.rs20).den G) ∧ G.ApartFree ((RC11.hb RC11.rs20).den G)) ∧
      (¬ G.Racy ((SC.cat : Cat ByteMode ByteLoc Byte O).hb.den G) ∧
        G.ApartFree ((SC.cat : Cat ByteMode ByteLoc Byte O).hb.den G)) :=
  race_free_bytes (specL N hN) hG (atomInN N hN) (start_invL N hN h1 po) (hNR po) hr obs hn hthr
    hrf rs20_chain

/-! ## What the assertions hold outside the atomic cells

The guard discipline compares what a thread, and the shared resource, hold of a cell before and
after a step (`pm`). Outside the atomic cells (`shN`: the lock word, the tokens) every assertion of
the counter holds exactly a fixed amount of each cell: the counter in full with the lock's
resource (`wRp`), half of a worker's mark with each of its holders (`wMark`). -/

section Weights

variable {N : Nat}

/-- Half of worker `j`'s mark, at `y`. -/
def wMark (N j : Nat) (y : ByteLoc) : Rat := if cells32 (tC N j) y then 1 / 2 else 0

/-- The counter in full, at `y`. -/
def wC (y : ByteLoc) : Rat := if cells32 pC y then 1 else 0

/-- Half of the marks of the workers from `k` on. -/
def wSeg (N k : Nat) (y : ByteLoc) : Rat := ((List.range' k (N - k)).map fun j => wMark N j y).sum

/-- The lock's half of every mark. -/
def wMarks (N : Nat) (y : ByteLoc) : Rat := ((List.range N).map fun j => wMark N j y).sum

/-- The counter's resource: the counter and the lock's half of every mark. -/
def wRp (N : Nat) (y : ByteLoc) : Rat := wC y + wMarks N y

theorem wMark_nonneg (j : Nat) (y : ByteLoc) : 0 ≤ wMark N j y := by
  unfold wMark; split <;> grind

theorem wRp_nonneg (y : ByteLoc) : 0 ≤ wRp N y := by
  have h1 : 0 ≤ wC y := by unfold wC; split <;> grind
  have h2 : 0 ≤ wMarks N y := sum_nonneg fun j _ => wMark_nonneg j y
  unfold wRp; grind

theorem wSeg_succ {k : Nat} (hk : k < N) (y : ByteLoc) :
    wSeg N k y = wMark N k y + wSeg N (k + 1) y := by
  simp only [wSeg, range'_succ hk, List.map_cons, List.sum_cons]

theorem wSeg_end {k : Nat} (hk : N ≤ k) (y : ByteLoc) : wSeg N k y = 0 := by
  simp only [wSeg, show N - k = 0 by omega, List.range'_zero, List.map_nil, List.sum_nil]

/-- **A cell held at permission `q`**: `q` of each of its cells, nothing of the others. -/
theorem pm_cell32 {q : Perm} {p : Ptr} {f : BlockId × Nat → Option Byte} {b : LRes}
    (h : cell32 q p f b) (y : ByteLoc) : pm b y = if cells32 p y then q.val else 0 := by
  obtain ⟨h1, h2, -, -⟩ := h
  by_cases hy : cells32 p y
  · rw [ite_eq_left hy]; simp only [pm, h1 y hy]
  · rw [ite_eq_right hy]; simp only [pm, h2 y hy]

theorem pm_sep {A B : LProp} {r : LRes} (h : (A ∗ B) r) {y : ByteLoc} {u v : Rat}
    (hA : ∀ a, A a → pm a y = u) (hB : ∀ b, B b → pm b y = v) : pm r y = u + v := by
  obtain ⟨a, b, hj, ha, hb⟩ := h
  rw [pm_join hj, hA a ha, hB b hb]

theorem pm_sepAll {α : Type} {A : α → LProp} {y : ByteLoc} {f : α → Rat} :
    ∀ {ts : List α} {r : LRes}, sepAll ts A r → (∀ j ∈ ts, ∀ a, A j a → pm a y = f j) →
      pm r y = (ts.map f).sum
  | [], r, h, _ => by rw [show r = Res.emp from h]; rfl
  | t :: _, _, h, hA => by
    rw [pm_sep h (hA t (List.mem_cons_self ..))
      (fun _ hb => pm_sepAll hb fun j hj => hA j (List.mem_cons_of_mem _ hj))]
    simp

/-- The atomic cells: the lock word's, the tokens'. -/
theorem shN_of_cells {p : Ptr} (hp : p.blk = 1 ∨ p.blk = 3 ∨ (4 ≤ p.blk ∧ p.blk < 4 + N))
    {y : ByteLoc} (hy : cells32 p y) : shN N y := by
  have : y.1 = p.blk := hy.1
  unfold shN; rw [this]; exact hp

/-- **An atomic cell is held at nothing outside the atomic cells.** -/
theorem pm_cell32_sh {q : Perm} {p : Ptr} {f : BlockId × Nat → Option Byte} {b : LRes}
    (hp : p.blk = 1 ∨ p.blk = 3 ∨ (4 ≤ p.blk ∧ p.blk < 4 + N)) (h : cell32 q p f b) {y : ByteLoc}
    (hy : ¬ shN N y) : pm b y = 0 := by
  rw [pm_cell32 h y, ite_eq_right fun hc => hy (shN_of_cells hp hc)]

theorem pm_any32_sh {p : Ptr} {b : LRes}
    (hp : p.blk = 1 ∨ p.blk = 3 ∨ (4 ≤ p.blk ∧ p.blk < 4 + N)) (h : any32 p b) {y : ByteLoc}
    (hy : ¬ shN N y) : pm b y = 0 :=
  let ⟨_, h⟩ := h; pm_cell32_sh hp h hy

theorem pm_tok {c : Nat} {b : LRes} (h : tok N c b) {y : ByteLoc} (hy : ¬ shN N y) :
    pm b y = 0 := by
  unfold tok at h
  split at h
  · exact pm_any32_sh (.inr (.inl rfl)) h hy
  · split at h
    · rename_i h0 hc
      exact pm_any32_sh (p := uC (c - 1)) (.inr (.inr ⟨show 4 ≤ 4 + (c - 1) by omega,
        show 4 + (c - 1) < 4 + N by omega⟩)) h hy
    · exact h.elim

theorem pm_Rp {r : LRes} (h : Rp N r) (y : ByteLoc) : pm r y = wRp N y := by
  obtain ⟨S, -, h⟩ := h
  exact pm_sep h (fun _ h => pm_cell32 h y) fun _ h => pm_sepAll h fun j _ _ h => pm_cell32 h y

theorem pm_heldRes {n : Nat} {r : LRes} (h : heldRes pL n (Rp N) r) {y : ByteLoc}
    (hy : ¬ shN N y) : pm r y = wRp N y := by
  rw [pm_sep h (fun _ h => pm_cell32_sh (.inl rfl) h hy) fun _ h => pm_Rp h y]
  grind

/-- **The shared resource holds the counter's resource, or nothing**, outside the atomic cells. -/
theorem pm_lockRes {r : LRes} (h : lockRes pL (Rp N) (tok N) r) {y : ByteLoc} (hy : ¬ shN N y) :
    pm r y = wRp N y ∨ pm r y = 0 := by
  rcases h with h | ⟨n, -, h⟩
  · left
    rw [pm_sep h (fun _ h => pm_cell32_sh (.inl rfl) h hy) fun _ h => pm_Rp h y]
    grind
  · right
    rw [pm_sep h (fun _ h => pm_cell32_sh (.inl rfl) h hy) fun _ h => pm_tok h hy]
    grind

theorem pm_W {k : Nat} (hk : k < N) {r : LRes} (h : W N k r) {y : ByteLoc} (hy : ¬ shN N y) :
    pm r y = wMark N k y := by
  rw [pm_sep h (fun _ h => pm_any32_sh (p := uC k)
    (.inr (.inr ⟨show 4 ≤ 4 + k by omega, show 4 + k < 4 + N by omega⟩)) h hy)
    fun _ h => pm_cell32 h y]
  rw [Rat.zero_add]; rfl

theorem pm_Dn {k : Nat} (hk : k < N) {r : LRes} (h : Dn N k r) {y : ByteLoc} (hy : ¬ shN N y) :
    pm r y = wMark N k y := by
  rw [pm_sep h (fun _ h => pm_any32_sh (p := uC k)
    (.inr (.inr ⟨show 4 ≤ 4 + k by omega, show 4 + k < 4 + N by omega⟩)) h hy)
    fun _ h => pm_cell32 h y]
  rw [Rat.zero_add]; rfl

theorem pm_segW {k : Nat} {r : LRes} (h : segW N k r) {y : ByteLoc} (hy : ¬ shN N y) :
    pm r y = wSeg N k y :=
  pm_sepAll h fun j hj _ h => pm_W (by simp [List.mem_range'] at hj; omega) h hy

theorem pm_segD {k : Nat} {r : LRes} (h : segD N k r) {y : ByteLoc} (hy : ¬ shN N y) :
    pm r y = wSeg N k y :=
  pm_sepAll h fun j hj _ h => pm_Dn (by simp [List.mem_range'] at hj; omega) h hy

/-- What a thread holds outside the atomic cells, at each control. -/
def ivW (N : Nat) : K → ByteLoc → Rat
  | .m0, y | .m2, y | .m5 _, y => wSeg N 0 y
  | .m1 _, _ => 0
  | .m3, y | .m4 _, y => wRp N y + wSeg N 0 y
  | .w0 k, y | .w5 k, y => wSeg N k y
  | .w1 k _, y | .w4 k _, y => wMark N k y
  | .w2 k _, y | .w3 k _, y => wRp N y + wMark N k y

/-- **A thread's assertion holds `ivW` of each cell outside the atomic cells.** -/
theorem iv_pm {i : Tid} {x : Role} {P : Perms Role} {c : K} {a : LRes} (hI : Iv N i x P c a)
    {y : ByteLoc} (hy : ¬ shN N y) : pm a y = ivW N c y := by
  have hM : ∀ b, any32 pM b → pm b y = 0 := fun _ h => pm_any32_sh (.inr (.inl rfl)) h hy
  cases x <;> cases c
  case main.m0 => rw [pm_sep hI.2 hM fun _ h => pm_segW h hy]; rw [Rat.zero_add]; rfl
  case main.m1 => rw [hM a hI.2]; rfl
  case main.m2 => rw [pm_sep hI hM fun _ h => pm_segD h hy]; rw [Rat.zero_add]; rfl
  case main.m3 =>
    rw [pm_sep hI (fun _ h => pm_heldRes h hy) fun _ h => pm_segD h hy]; rfl
  case main.m4 =>
    rw [pm_sep hI.2 (fun _ h => pm_heldRes h hy) fun _ h => pm_segD h hy]; rfl
  case main.m5 => rw [pm_sep hI.2 hM fun _ h => pm_segD h hy]; rw [Rat.zero_add]; rfl
  case wk.w0 k k' => obtain ⟨rfl, -, h⟩ := hI; exact pm_segW h hy
  case wk.w1 k k' c => obtain ⟨⟨rfl, hk, -⟩, h⟩ := hI; exact pm_W hk h hy
  case wk.w2 k k' c =>
    obtain ⟨⟨rfl, -, -⟩, h⟩ := hI
    rw [pm_sep h (fun _ h => pm_heldRes h hy) fun _ h => pm_cell32 h y]; rfl
  case wk.w3 k k' c =>
    obtain ⟨⟨rfl, -, -⟩, h⟩ := hI
    rw [pm_sep h (fun _ h => pm_heldRes h hy) fun _ h => pm_cell32 h y]; rfl
  case wk.w4 k k' c => obtain ⟨⟨rfl, hk, -⟩, h⟩ := hI; exact pm_Dn hk h hy
  case wk.w5 k k' => obtain ⟨rfl, -, h⟩ := hI; exact pm_segD h hy
  all_goals exact hI.elim

/-- `iv_pm` for the assertion read at a state. -/
theorem iv_pmL {i : Tid} {x : Role} {P : Perms Role} {c : K} {o : Orc} {s : St} {h : List Event}
    {a : LRes} (hI : MProp.lift (Iv N i x P c) o s h a) {y : ByteLoc} (hy : ¬ shN N y) :
    pm a y = ivW N c y :=
  iv_pm hI hy

/-- What a finished thread holds outside the atomic cells. -/
def poW (N : Nat) : Role → ByteLoc → Rat
  | .main, y => wSeg N 0 y
  | .wk k, y => wSeg N k y

theorem po_pm {i : Tid} {x : Role} {v : Nat} {a : LRes} (h : Po N i x v a) {y : ByteLoc}
    (hy : ¬ shN N y) : pm a y = poW N x y := by
  cases x with
  | main =>
    rw [pm_sep h.2 (fun _ h => pm_any32_sh (.inr (.inl rfl)) h hy) fun _ h => pm_segD h hy]
    rw [Rat.zero_add]; rfl
  | wk k => exact pm_segD h hy

/-- What a thread blocked on a join holds outside the atomic cells. -/
def jnW (N : Nat) : Role → ByteLoc → Rat
  | .main, _ => 0
  | .wk k, y => wMark N k y

theorem jn_pm {i : Tid} {x : Role} {P : Perms Role} {t : Tid} {f : Nat → K} {a : LRes}
    (h : Jn N i x P t f a) {y : ByteLoc} (hy : ¬ shN N y) : pm a y = jnW N x y := by
  cases x with
  | main => exact pm_any32_sh (.inr (.inl rfl)) h.2 hy
  | wk k => exact pm_Dn h.2.1 h.2.2 hy

end Weights

/-! ## What each step may end in -/

/-- **What a step may end in**: every finished run of `x` that returns, returns a value
satisfying `Φ`. -/
def Ends {α : Type} (Φ : α → Prop) (x : M α) : Prop :=
  ∀ o s l v s', x.run o s = .ret l (.ok v, s') → Φ v

theorem Ends.pure {α : Type} {Φ : α → Prop} {v : α} (h : Φ v) : Ends Φ (pure v : M α) := by
  intro o s l v' s' hr
  rw [SemM.run_pure] at hr
  cases hr
  exact h

theorem Ends.throw {α : Type} {Φ : α → Prop} (e : Outcome) : Ends Φ (throw e : M α) := by
  intro o s l v s' hr
  rw [SemM.run_throw] at hr
  cases hr

theorem Ends.bind {α β : Type} {Φ : β → Prop} {x : M α} {f : α → M β}
    (hf : ∀ a, Ends Φ (f a)) : Ends Φ (x >>= f) := by
  intro o s l v s' hr
  rw [SemM.run_bind] at hr
  revert hr
  cases x.run o s with
  | ret l₀ p =>
    obtain ⟨r, s₀⟩ := p
    cases r with
    | ok a =>
      show T.prepend l₀ ((f a).run o s₀) = _ → _
      cases hf' : (f a).run o s₀ with
      | ret l₁ p₁ =>
        obtain ⟨r₁, s₁⟩ := p₁
        intro hr
        simp only [T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl, rfl⟩ := hr
        exact hf a o s₀ l₁ v s₁ hf'
      | div t => intro hr; simp at hr
    | error e => intro hr; simp at hr
  | div t => intro hr; simp at hr

/-- **The lock step goes on, or blocks on a condition and retries**: its errors aside. -/
theorem lock_ends (i : Nat) (q : Ptr) (retry next : K) :
    Ends (fun nx => nx = .cont next ∨ ∃ p, nx = .block (.cond p retry))
      (mutexLockH (R := Nat) i q retry next) := by
  rw [mutexLockH_eq]
  refine Ends.bind fun _ => Ends.bind fun _ => Ends.bind fun p => ?_
  obtain ⟨old, ok⟩ := p
  simp only [FVM.SyncObjects.Mutex.lockThen_posixDefault (A := heapOps i) (q := q) rfl]
  split
  · exact Ends.pure (.inl rfl)
  · split
    · exact Ends.throw _
    · split
      · exact Ends.throw _
      · exact Ends.pure (.inr ⟨_, rfl⟩)

/-- The unlock step goes on. -/
theorem unlock_ends (i : Nat) (q : Ptr) (next : K) :
    Ends (· = .cont next) (mutexUnlockH (R := Nat) i q next) := by
  rw [mutexUnlockH_eq]
  repeat (first | exact Ends.pure rfl | refine Ends.bind fun _ => ?_)

/-- What each control's step may end in. -/
def NxOK (N : Nat) : K → Next St Heap K Nat → Prop
  | .m0, nx => nx = .spawn (.w0 0) st₀ fun t => .m1 t
  | .m1 t, nx => nx = .block (.join t fun _ => .m2)
  | .m2, nx => nx = .cont .m3 ∨ ∃ p, nx = .block (.cond p .m2)
  | .m3, nx => ∃ x, nx = .cont (.m4 x)
  | .m4 x, nx => nx = .cont (.m5 x)
  | .m5 x, nx => nx = .done x.toNat
  | .w0 k, nx => nx = spawnNext N k
  | .w1 k c, nx => nx = .cont (.w2 k c) ∨ ∃ p, nx = .block (.cond p (.w1 k c))
  | .w2 k c, nx => nx = .cont (.w3 k c)
  | .w3 k c, nx => nx = .cont (.w4 k c)
  | .w4 k c, nx => nx = joinNext k c
  | .w5 _, nx => nx = .done 0

theorem step_ends (N : Nat) (i : Tid) (c : K) : Ends (NxOK N c) (step N i c) := by
  cases c with
  | m2 => exact lock_ends 0 pL .m2 .m3
  | w1 k c => exact lock_ends (k + 1) pL (.w1 k c) (.w2 k c)
  | m4 x => exact unlock_ends 0 pL (.m5 x)
  | w3 k c => exact unlock_ends (k + 1) pL (.w4 k c)
  | m3 => exact Ends.bind fun _ => Ends.bind fun _ => Ends.pure ⟨_, rfl⟩
  | w2 k c => exact Ends.bind fun _ => Ends.pure rfl
  | _ => exact Ends.pure rfl

/-! ## The guard discipline -/

/-- The steps that take the lock. -/
def isLock : K → Bool
  | .m2 | .w1 _ _ => true
  | _ => false

/-- The steps that release it. -/
def isUnlock : K → Bool
  | .m4 _ | .w3 _ _ => true
  | _ => false

/-- The assertion after a step's end, of the counter's specification. -/
abbrev nxN (N : Nat) (i : Tid) (x : Role) (P : Perms Role) (nx : Next St Heap K Nat) : HAssn :=
  nxA heapL (fun i x P c => MProp.lift (Iv N i x P c)) (fun i x r => MProp.lift (Po N i x r))
    (simpleWt (Iv N) (Jn N)) i x P nx

/-- **What a thread holds after a step against before**, outside the atomic cells: no less but
after a release of the lock, no more but after a step that takes it. -/
theorem pm_step {N : Nat} {i : Tid} {x : Role} {P : Perms Role} {c : K} {a a' : LRes}
    (hI : Iv N i x P c a) {nx : Next St Heap K Nat} (hok : NxOK N c nx) {o : Orc} {s : St}
    {h : List Event} (hA : nxN N i x P nx o s h a') {n : Tid} (hn : n ≠ i) (hPn : P n = none)
    {y : ByteLoc} (hy : ¬ shN N y) :
    (pm a y ≤ pm a' y ∨ isUnlock c = true) ∧
      (pm a' y ≤ pm a y ∨ (isLock c = true ∧ wentOn (.ok nx) = true)) := by
  have hpre := iv_pm hI hy
  have hR := wRp_nonneg (N := N) y
  cases c with
  | m0 =>
    subst hok
    obtain ⟨x', Q, -, b, b', hj, hb, hb'⟩ := hA n o hn hPn
    have e : pm a' y = pm a y := by
      rw [pm_join hj, iv_pmL hb hy, iv_pmL hb' hy, hpre]; simp only [ivW]; rw [Rat.zero_add]
    exact ⟨.inl (by grind), .inl (by grind)⟩
  | m1 t =>
    subst hok
    cases x with
    | wk k => exact hI.elim
    | main =>
      obtain ⟨-, hJ⟩ := hA
      have e : pm a' y = pm a y := by
        rw [jn_pm (show Jn N i .main P t (fun _ => .m2) a' from hJ) hy, hpre]; rfl
      exact ⟨.inl (by grind), .inl (by grind)⟩
  | m2 =>
    rcases hok with rfl | ⟨p, rfl⟩
    · have h1 := iv_pm (show Iv N i x P .m3 a' from hA) hy
      refine ⟨.inl ?_, .inr ⟨rfl, rfl⟩⟩
      rw [h1, hpre]; simp only [ivW]; grind
    · have h1 := iv_pm (show Iv N i x P .m2 a' from hA) hy
      have e : pm a' y = pm a y := by rw [h1, hpre]
      exact ⟨.inl (by grind), .inl (by grind)⟩
  | m3 =>
    obtain ⟨v, rfl⟩ := hok
    have h1 := iv_pm (show Iv N i x P (.m4 v) a' from hA) hy
    have e : pm a' y = pm a y := by rw [h1, hpre]; rfl
    exact ⟨.inl (by grind), .inl (by grind)⟩
  | m4 v =>
    subst hok
    have h1 := iv_pm (show Iv N i x P (.m5 v) a' from hA) hy
    refine ⟨.inr rfl, .inl ?_⟩
    rw [h1, hpre]; simp only [ivW]; grind
  | m5 v =>
    subst hok
    cases x with
    | wk k => exact hI.elim
    | main =>
      have h1 := po_pm (show Po N i .main v.toNat a' from hA) hy
      have e : pm a' y = pm a y := by rw [h1, hpre]; rfl
      exact ⟨.inl (by grind), .inl (by grind)⟩
  | w0 k =>
    subst hok
    cases x with
    | main => exact hI.elim
    | wk k' =>
      obtain ⟨e₀, hk, -⟩ := hI
      subst e₀
      unfold spawnNext at hA
      split at hA
      · obtain ⟨x', Q, -, b, b', hj, hb, hb'⟩ := hA n o hn hPn
        have e : pm a' y = pm a y := by
          rw [pm_join hj, iv_pmL hb hy, iv_pmL hb' hy, hpre]; simp only [ivW]; rw [wSeg_succ hk]
        exact ⟨.inl (by grind), .inl (by grind)⟩
      · rename_i hk1
        have h1 := iv_pm (show Iv N i (.wk k') P (.w1 k' none) a' from hA) hy
        have e : pm a' y = pm a y := by
          rw [h1, hpre]; simp only [ivW]
          rw [wSeg_succ hk, wSeg_end (show N ≤ k' + 1 by omega), Rat.add_zero]
        exact ⟨.inl (by grind), .inl (by grind)⟩
  | w1 k c =>
    rcases hok with rfl | ⟨p, rfl⟩
    · have h1 := iv_pm (show Iv N i x P (.w2 k c) a' from hA) hy
      refine ⟨.inl ?_, .inr ⟨rfl, rfl⟩⟩
      rw [h1, hpre]; simp only [ivW]; grind
    · have h1 := iv_pm (show Iv N i x P (.w1 k c) a' from hA) hy
      have e : pm a' y = pm a y := by rw [h1, hpre]
      exact ⟨.inl (by grind), .inl (by grind)⟩
  | w2 k c =>
    subst hok
    have h1 := iv_pm (show Iv N i x P (.w3 k c) a' from hA) hy
    have e : pm a' y = pm a y := by rw [h1, hpre]; rfl
    exact ⟨.inl (by grind), .inl (by grind)⟩
  | w3 k c =>
    subst hok
    have h1 := iv_pm (show Iv N i x P (.w4 k c) a' from hA) hy
    refine ⟨.inr rfl, .inl ?_⟩
    rw [h1, hpre]; simp only [ivW]; grind
  | w4 k c =>
    subst hok
    cases x with
    | main => exact hI.elim
    | wk k' =>
      obtain ⟨⟨e₀, hk, hc⟩, -⟩ := hI
      subst e₀
      cases c with
      | some t =>
        obtain ⟨-, hJ⟩ := hA
        have e : pm a' y = pm a y := by
          rw [jn_pm (show Jn N i (.wk k') P t (fun _ => .w5 k') a' from hJ) hy, hpre]; rfl
        exact ⟨.inl (by grind), .inl (by grind)⟩
      | none =>
        have h1 := po_pm (show Po N i (.wk k') 0 a' from hA) hy
        have e : pm a' y = pm a y := by
          rw [h1, hpre]; simp only [poW, ivW]
          rw [wSeg_succ hk, wSeg_end (show N ≤ k' + 1 from hc), Rat.add_zero]
        exact ⟨.inl (by grind), .inl (by grind)⟩
  | w5 k =>
    subst hok
    cases x with
    | main => exact hI.elim
    | wk k' =>
      obtain ⟨e₀, -, -⟩ := hI
      subst e₀
      have h1 := po_pm (show Po N i (.wk k') 0 a' from hA) hy
      have e : pm a' y = pm a y := by rw [h1, hpre]; rfl
      exact ⟨.inl (by grind), .inl (by grind)⟩

/-- The cells of an `i32`'s bytes. -/
theorem cells_byte {q : Ptr} {j : Nat} (hj : j < (AccLoc.of q (.int 32)).size) :
    cells32 q ((AccLoc.of q (.int 32)).byte j) :=
  AccLoc.has_byte _ hj

theorem sh_pL {N : Nat} {y : ByteLoc} (hy : cells32 pL y) : shN N y := .inl hy.1

theorem not_sh_pC {N : Nat} {y : ByteLoc} (hy : cells32 pC y) : ¬ shN N y := by
  have : @Eq Nat y.1 2 := hy.1
  unfold shN; omega

theorem not_sh_tC {N k : Nat} {y : ByteLoc} (hy : cells32 (tC N k) y) : ¬ shN N y := by
  have : @Eq Nat y.1 (4 + N + k) := hy.1
  unfold shN; omega

theorem wC_pC {y : ByteLoc} (hy : cells32 pC y) : wC y = 1 := ite_eq_left hy

theorem wSeg_nonneg {N k : Nat} (y : ByteLoc) : 0 ≤ wSeg N k y :=
  sum_nonneg fun j _ => wMark_nonneg j y

theorem wMarks_nonneg {N : Nat} (y : ByteLoc) : 0 ≤ wMarks N y :=
  sum_nonneg fun j _ => wMark_nonneg j y

theorem wC_nonneg (y : ByteLoc) : 0 ≤ wC y := by unfold wC; split <;> grind

theorem atomic_acq {w : ByteAcc} (hm : w.mode.md = .atom .acquire .system) :
    w.isAtomic = true := by
  have : Concurrency.ModeClass.atomic w.mode.md = true := by rw [hm]; decide
  exact this

theorem atomic_rel {w : ByteAcc} (hm : w.mode.md = .atom .release .system) :
    w.isAtomic = true := by
  have : Concurrency.ModeClass.atomic w.mode.md = true := by rw [hm]; decide
  exact this

/-- A resource holding a cell allows an access to it; in full, a write. -/
theorem allows_of {a : LRes} {w : ByteAcc} {y : ByteLoc} (hc : w.cell? = some y)
    (h1 : 0 < pm a y) (hw : w.isWrite = true → 1 ≤ pm a y) : Allows a w := by
  intro y' hy'
  rw [hc] at hy'
  cases hy'
  refine ⟨pm_pos_iff.1 h1, fun hW => pm_eq_one_iff.1 ?_⟩
  have := pm_le_one a y
  have := hw hW
  grind

/-- **Every access a step logs**: atomic at the atomic cells, allowed by the thread's part at the
others (the counter and the marks, held by the lock's holder, a mark in full with the worker's own
half). -/
theorem acc_ok {N : Nat} {i : Tid} {x : Role} {P : Perms Role} {c : K} {a : LRes}
    (hI : Iv N i x P c a) {h h' : Heap} {r : Except Outcome (Next St Heap K Nat)} {w : ByteAcc}
    (hw : w ∈ accN N i c h r h') {y : ByteLoc} (hy : w.cell? = some y) :
    (shN N y → w.isAtomic = true) ∧ (¬ shN N y → Allows a w) := by
  have hpm := fun (hn : ¬ shN N y) => iv_pm hI hn
  have hpL : ∀ {j}, j < (AccLoc.of pL (.int 32)).size →
      w.cell? = some ((AccLoc.of pL (.int 32)).byte j) → shN N y := fun hj hc => by
    rw [hc] at hy; cases hy; exact sh_pL (cells_byte hj)
  cases c <;> dsimp only [accN] at hw
  case m2 | w1 =>
    obtain ⟨j, hj, hc, hm, -⟩ := mem_casAccs hw
    exact ⟨fun _ => atomic_acq (by rw [hm]), fun hn => (hn (hpL hj hc)).elim⟩
  case m4 | w3 =>
    obtain ⟨j, hj, hc, hm, -⟩ := mem_xchgAccs hw
    exact ⟨fun _ => atomic_rel (by rw [hm]), fun hn => (hn (hpL hj hc)).elim⟩
  case m3 =>
    obtain ⟨j, hj, hc, -, hW⟩ := mem_loadAccs hw
    rw [hc] at hy; cases hy
    have hyC := cells_byte hj
    refine ⟨fun hs => (not_sh_pC hyC hs).elim, fun hn => allows_of hc ?_ (by simp [hW])⟩
    rw [hpm hn]; simp only [ivW, wRp, wC_pC hyC]
    have := wMarks_nonneg (N := N) ((AccLoc.of pC (.int 32)).byte j)
    have := wSeg_nonneg (N := N) (k := 0) ((AccLoc.of pC (.int 32)).byte j)
    grind
  case w2 k c =>
    cases x with
    | main => exact hI.elim
    | wk k' =>
      obtain ⟨⟨e₀, hk, -⟩, -⟩ := hI
      subst e₀
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨j, hj, hc, -, hW⟩ := mem_loadAccs hw
        rw [hc] at hy; cases hy
        have hyC := cells_byte hj
        refine ⟨fun hs => (not_sh_pC hyC hs).elim, fun hn => allows_of hc ?_ (by simp [hW])⟩
        rw [hpm hn]; simp only [ivW, wRp, wC_pC hyC]
        have := wMarks_nonneg (N := N) ((AccLoc.of pC (.int 32)).byte j)
        have := wMark_nonneg (N := N) k' ((AccLoc.of pC (.int 32)).byte j)
        grind
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨j, hj, hc, -, -⟩ := mem_storeAccs hw
        rw [hc] at hy; cases hy
        have hyC := cells_byte hj
        have := wMarks_nonneg (N := N) ((AccLoc.of pC (.int 32)).byte j)
        have := wMark_nonneg (N := N) k' ((AccLoc.of pC (.int 32)).byte j)
        refine ⟨fun hs => (not_sh_pC hyC hs).elim, fun hn => allows_of hc ?_ fun _ => ?_⟩ <;>
          rw [hpm hn] <;> simp only [ivW, wRp, wC_pC hyC] <;> grind
      · obtain ⟨j, hj, hc, -, -⟩ := mem_storeAccs hw
        rw [hc] at hy; cases hy
        have hyT := cells_byte hj
        have hm : wMark N k' ((AccLoc.of (tC N k') (.int 32)).byte j) = 1 / 2 := ite_eq_left hyT
        have hm2 : wMark N k' ((AccLoc.of (tC N k') (.int 32)).byte j) +
            wMark N k' ((AccLoc.of (tC N k') (.int 32)).byte j) = 1 := by
          rw [hm]; exact Perm.half_add_half.symm
        have hms : wMark N k' ((AccLoc.of (tC N k') (.int 32)).byte j) ≤
            wMarks N ((AccLoc.of (tC N k') (.int 32)).byte j) :=
          le_sum (List.mem_range.2 hk) fun j _ => wMark_nonneg j _
        have := wC_nonneg ((AccLoc.of (tC N k') (.int 32)).byte j)
        clear hm
        refine ⟨fun hs => (not_sh_tC hyT hs).elim, fun hn => allows_of hc ?_ fun _ => ?_⟩ <;>
          rw [hpm hn] <;> simp only [ivW, wRp] <;> grind
  all_goals exact (List.not_mem_nil hw).elim

/-- The lock word's first byte, the guard, is in block `1`. -/
theorem gd_blk {w : ByteAcc} {y : ByteLoc} {q : Ptr} {j : Nat} (hc : w.cell? = some (gdN y))
    (hq : w.cell? = some ((AccLoc.of q (.int 32)).byte j)) : q.blk = 1 :=
  (congrArg Prod.fst (Option.some.inj (hc.symm.trans hq))).symm

/-- **Every write to the guard is an update**: the guard is a byte of the lock word, which only
the lock's compare-exchange, as an update when it writes, and exchange write. -/
theorem upd_ok {N : Nat} {i : Tid} {x : Role} {P : Perms Role} {c : K} {a : LRes}
    (hI : Iv N i x P c a) {h h' : Heap} {r : Except Outcome (Next St Heap K Nat)} {w : ByteAcc}
    (hw : w ∈ accN N i c h r h') {y : ByteLoc} (hc : w.cell? = some (gdN y))
    (hW : w.isWrite = true) : w.isUpdate = true := by
  cases c <;> dsimp only [accN] at hw
  case m2 | w1 => obtain ⟨j, -, -, -, hu⟩ := mem_casAccs hw; exact hu hW
  case m4 | w3 => obtain ⟨j, -, -, -, hu⟩ := mem_xchgAccs hw; exact hu
  case m3 =>
    obtain ⟨j, -, hq, -, -⟩ := mem_loadAccs hw
    exact absurd (gd_blk hc hq) (by decide)
  case w2 k c =>
    cases x with
    | main => exact hI.elim
    | wk k' =>
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨j, -, hq, -, -⟩ := mem_loadAccs hw
        exact absurd (gd_blk hc hq) (by decide)
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨j, -, hq, -, -⟩ := mem_storeAccs hw
        exact absurd (gd_blk hc hq) (by decide)
      · obtain ⟨j, -, hq, -, -⟩ := mem_storeAccs hw
        have : 4 + N + k = 1 := gd_blk hc hq
        omega
  all_goals exact (List.not_mem_nil hw).elim

/-- **The counter keeps the guard discipline** over its logged byte accesses: the lock word and
the tokens are the atomic cells, the lock word's first byte guards the counter and the marks.
The counter's resource is taken by the acquiring update of the compare-exchange that takes the
lock and deposited by the releasing exchange, the last access of its step; no other step moves
any of it (`pm_step`). -/
theorem guardedN (N : Nat) (hN : N + 3 < 2 ^ 32) : (specL N hN).Guarded (shN N) gdN where
  acc i x P c o s h as a hpre l res s' hrun w hw y hy := by
    obtain ⟨res₀, -, -, he⟩ := Prog.withLog_step hrun
    rw [he] at hw
    obtain ⟨-, -, -, hI, -⟩ := PrePart.of_withLog hpre
    exact acc_ok hI hw hy
  gsh _ _ := .inl rfl
  upd i x P c o s h as a hpre l res s' hrun w hw y _ hc hW := by
    obtain ⟨res₀, -, -, he⟩ := Prog.withLog_step hrun
    rw [he] at hw
    obtain ⟨-, -, -, hI, -⟩ := PrePart.of_withLog hpre
    exact upd_ok hI hw hc hW
  take i x P c o s h as a hpre l nx s' hrun as' a' _ hA' y hy _ _ hlt := by
    obtain ⟨res₀, hx, hr, he⟩ := Prog.withLog_step hrun
    cases res₀ with
    | error e => cases hr
    | ok nx₀ =>
      cases hr
      rw [he]
      obtain ⟨-, -, -, hI, n, hn, hPn⟩ := PrePart.of_withLog hpre
      obtain ⟨s'₁, l'⟩ := s'
      have hA := (nxA_withLog_iff (L := heapL) (Inv := (spec N hN).toPSpec.Inv)
        (Post := (spec N hN).toPSpec.Post) (Wt := (spec N hN).toPSpec.Wt) nx₀).1 hA'
      obtain ⟨-, h2⟩ := pm_step hI (step_ends N i c o s.1 l nx₀ s'₁ hx) hA hn hPn hy
      rcases h2 with h2 | ⟨hl, hwo⟩
      · exact absurd hlt (by grind)
      · have hmem : Access.update (gdN y) ((bytes32At pL (heapL.get s.1)).getD 0 .poison)
            ((bytes32At pL (heapL.get s'₁)).getD 0 .poison)
            ({ md := .atom .acquire .system, grp := 0, acc := .of pL (.int 32), idx := 0 } : ByteMode) ∈
              accN N i c (heapL.get s.1) (.ok nx₀) (heapL.get s'₁) := by
          cases c <;> simp only [isLock, Bool.false_eq_true] at hl
          all_goals
            show _ ∈ casAccs pL (wentOn (.ok nx₀)) _ _
            rw [hwo]
            exact casAccs_upd
        exact ⟨_, hmem, _, _, _, rfl, by decide⟩
  dep i x P c o s h as a hpre l nx s' hrun as' a' _ hA' y hy _ hle hlt := by
    obtain ⟨res₀, hx, hr, he⟩ := Prog.withLog_step hrun
    cases res₀ with
    | error e => cases hr
    | ok nx₀ =>
      cases hr
      rw [he]
      obtain ⟨-, -, -, hI, n, hn, hPn⟩ := PrePart.of_withLog hpre
      obtain ⟨s'₁, l'⟩ := s'
      have hA := (nxA_withLog_iff (L := heapL) (Inv := (spec N hN).toPSpec.Inv)
        (Post := (spec N hN).toPSpec.Post) (Wt := (spec N hN).toPSpec.Wt) nx₀).1 hA'
      obtain ⟨h1, -⟩ := pm_step hI (step_ends N i c o s.1 l nx₀ s'₁ hx) hA hn hPn hy
      rcases h1 with h1 | hu
      · exact absurd hlt (by grind)
      · have hmem : Access.update (gdN y) ((bytes32At pL (heapL.get s.1)).getD 0 .poison)
            ((bytes32At pL (heapL.get s'₁)).getD 0 .poison)
            ({ md := .atom .release .system, grp := 0, acc := .of pL (.int 32), idx := 0 } : ByteMode) ∈
              accN N i c (heapL.get s.1) (.ok nx₀) (heapL.get s'₁) := by
          cases c <;> simp only [isUnlock, Bool.false_eq_true] at hu
          all_goals exact xchgAccs_upd
        obtain ⟨A, B, hAB⟩ := List.append_of_mem hmem
        refine ⟨A, _, B, hAB, ⟨_, _, _, rfl, by decide⟩, fun b hb hby => hy ?_⟩
        have hb' : b ∈ accN N i c (heapL.get s.1) (.ok nx₀) (heapL.get s'₁) := by
          rw [hAB]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
        cases c <;> simp only [isUnlock, Bool.false_eq_true] at hu
        all_goals
          dsimp only [accN] at hb'
          obtain ⟨j, hj, hq, -, -⟩ := mem_xchgAccs hb'
          rw [hq] at hby
          cases hby
          exact sh_pL (cells_byte hj)

/-! ## No reuse -/

/-- The cells the steps access: the lock word's, the counter's and the marks'. -/
def fixN (N : Nat) (y : ByteLoc) : Prop :=
  cells32 pL y ∨ cells32 pC y ∨ ∃ k < N, cells32 (tC N k) y

/-- **Every access a step logs is at one of those cells.** -/
theorem accN_fix {N : Nat} {i : Tid} {x : Role} {P : Perms Role} {c : K} {a : LRes}
    (hI : Iv N i x P c a) {h h' : Heap} {r : Except Outcome (Next St Heap K Nat)} {w : ByteAcc}
    (hw : w ∈ accN N i c h r h') {y : ByteLoc} (hy : w.cell? = some y) : fixN N y := by
  cases c <;> dsimp only [accN] at hw
  case m2 | w1 =>
    obtain ⟨j, hj, hc, -, -⟩ := mem_casAccs hw
    rw [hc] at hy; cases hy; exact .inl (cells_byte hj)
  case m4 | w3 =>
    obtain ⟨j, hj, hc, -, -⟩ := mem_xchgAccs hw
    rw [hc] at hy; cases hy; exact .inl (cells_byte hj)
  case m3 =>
    obtain ⟨j, hj, hc, -, -⟩ := mem_loadAccs hw
    rw [hc] at hy; cases hy; exact .inr (.inl (cells_byte hj))
  case w2 k c =>
    cases x with
    | main => exact hI.elim
    | wk k' =>
      obtain ⟨⟨e₀, hk, -⟩, -⟩ := hI
      subst e₀
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨j, hj, hc, -, -⟩ := mem_loadAccs hw
        rw [hc] at hy; cases hy; exact .inr (.inl (cells_byte hj))
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨j, hj, hc, -, -⟩ := mem_storeAccs hw
        rw [hc] at hy; cases hy; exact .inr (.inl (cells_byte hj))
      · obtain ⟨j, hj, hc, -, -⟩ := mem_storeAccs hw
        rw [hc] at hy; cases hy; exact .inr (.inr ⟨k', hk, cells_byte hj⟩)
  all_goals exact (List.not_mem_nil hw).elim

/-- **A cell the access guard admits exists.** -/
theorem cell_of_access {h : Heap} {q : Ptr} {acc : Mem.Access}
    (hA : AccessOK ((glob h).toGlob {}) q 4 4 acc) {y : ByteLoc} (hy : cells32 q y) :
    (hcellOf h y).isSome := by
  obtain ⟨-, k, hk, -, -, hsz, -⟩ := hA
  have hk' : (h.blocks.map normLive)[q.blk]? = some k := hk
  rw [Array.getElem?_map] at hk'
  cases hb : h.blocks[q.blk]? with
  | none => rw [hb] at hk'; cases hk'
  | some k₀ =>
    rw [hb] at hk'
    simp at hk'
    subst hk'
    show (cellOf (h.toMem {}) y).isSome = true
    rw [cellOf_isSome]
    refine ⟨k₀, ?_, ?_⟩
    · show h.blocks[y.1]? = some k₀
      rw [hy.1]; exact hb
    · have h1 : y.2 < q.off.toNat + 4 := hy.2.2
      have h2 : q.off.toNat + 4 ≤ k₀.size := hsz
      omega

/-- **The cells the steps access exist** wherever the shared resource's guard holds. -/
theorem fix_exists {N : Nat} {h : Heap} (hG : Guard N h) {y : ByteLoc} (hy : fixN N y) :
    (hcellOf h y).isSome := by
  obtain ⟨hL, hC, hT⟩ := hG
  rcases hy with hy | hy | ⟨k, hk, hy⟩
  · exact cell_of_access hL hy
  · exact cell_of_access hC hy
  · exact cell_of_access (hT k hk) hy

/-- **No step creates a cell an earlier access touched**: every access is at a cell the guard of
the shared resource, which every reachable configuration holds, makes exist. -/
theorem noReuseN (N : Nat) (hN : N + 3 < 2 ^ 32) (h1 : 0 < N) (po : POrc) :
    NoReuse (progL N) po (k₀L N) := by
  intro L k i l' k' hr _ y hy _ x w hw hwy
  have h₀ := start_invL N hN h1 po
  have hfix := Reach.mem_access (specL N hN) (Φ := fun w => ∀ y, w.cell? = some y → fixN N y)
    (fun i x P c o s h as a hpre l res s' hrun w hw => by
      obtain ⟨res₀, -, -, he⟩ := Prog.withLog_step hrun
      rw [he] at hw
      obtain ⟨-, -, -, hI, -⟩ := PrePart.of_withLog hpre
      exact fun y hy => accN_fix hI hw hy) h₀ hr x w hw y hwy
  obtain ⟨g, hk, -⟩ := adequacy (specL N hN) h₀ hr
  have hG : Guard N k.mem.mem := own_elim hk.2.2.2.1 fun _ ⟨_, _, _, hS, _⟩ => hS.1
  have hex := fix_exists hG hfix
  rw [show hcellOf k.mem.mem y = none from hy] at hex
  cases hex

/-! ## Race freedom and DRF-SC for LLVM's mutex -/

/-- **The counter's graphs have no race, apart races included** (`race_free_bytes`): for every
run of the logged program, every graph with the run's byte events whose updates read the last
write before them has no two atomic bytes of different extents at one cell, and no data race nor
apart race under RC11's happens-before (LangRef's release sequence, `RC11.rs20`) and SC's. -/
theorem race_free_graph (N : Nat) (hN : N + 3 < 2 ^ 32) (h1 : 0 < N) {O : Type} (po : POrc)
    {Lf : List (Ev Event ByteAcc)}
    {kf : Cfg (St × List ByteAcc) (WithLog Heap ByteAcc) Event K Nat}
    (hr : Reach (progL N) po (k₀L N) Lf kf) (obs : Event → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph ByteMode ByteLoc Byte O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) (hrf : RfLast obs Lf G) :
    G.NoApartAtomics ∧
      (¬ G.Racy ((RC11.hb RC11.rs20).den G) ∧ G.ApartFree ((RC11.hb RC11.rs20).den G)) ∧
      (¬ G.Racy ((SC.cat : Cat ByteMode ByteLoc Byte O).hb.den G) ∧
        G.ApartFree ((SC.cat : Cat ByteMode ByteLoc Byte O).hb.den G)) :=
  race_free_graph_of N hN h1 (guardedN N hN) (noReuseN N hN h1) po hr obs hn hthr hrf

/-- **Plain DRF-SC for the counter, races of either kind counted** (`drf_sc_bytesA`): for label
functions whose SC graphs its logged runs realize (`Realizes`, the instance's obligation), an
RC11-consistent graph of them whose synchronising bytes are `seq_cst` has no data race and no
apart race, and is SC-consistent. The lock's compare-exchange (acquire) and exchange (release) are
not `seq_cst`: the statement holds vacuously on a graph with either. -/
theorem drf_scA (N : Nat) (hN : N + 3 < 2 ^ 32) (h1 : 0 < N) {O : Type} (obs : Event → Option O)
    (Pg : GraphProg ByteMode ByteLoc Byte O) {src : Sourceless}
    (hreal : ∀ H : Graph ByteMode ByteLoc Byte O, Pg.runs H.lab → H.Wf →
      (SC.cat : Cat ByteMode ByteLoc Byte O).cons src H → Realizes (progL N) (k₀L N) obs H)
    {G : Graph ByteMode ByteLoc Byte O} (hP : Pg.runs G.lab) (hW : G.Wf)
    (hc : (RC11.cat RC11.rs20).cons src G) (hsync : G.ScModes) :
    G.RaceFreeA RC11.rs20 ∧ (SC.cat : Cat ByteMode ByteLoc Byte O).cons src G :=
  drf_sc_bytesA (specL N hN) (guardedN N hN) (atomInN N hN)
    (fun po => ⟨_, start_invL N hN h1 po⟩) (noReuseN N hN h1) obs rs20_ok rs20_chain Pg hreal hP
    hW hc hsync

/-- **Plain DRF-SC for the counter** (`drf_sc_bytes`), for graphs whose synchronising bytes are
`seq_cst` and with no atomic bytes of different extents at one cell (`Graph.ScSync`): for label
functions whose SC graphs its logged runs realize, an RC11-consistent graph of them has no data
race and no apart race, and is SC-consistent. The lock's compare-exchange (acquire) and exchange
(release) are not `seq_cst`: the statement holds vacuously on a graph with either. -/
theorem drf_sc (N : Nat) (hN : N + 3 < 2 ^ 32) (h1 : 0 < N) {O : Type} (obs : Event → Option O)
    (Pg : GraphProg ByteMode ByteLoc Byte O) {src : Sourceless}
    (hreal : ∀ H : Graph ByteMode ByteLoc Byte O, Pg.runs H.lab → H.Wf →
      (SC.cat : Cat ByteMode ByteLoc Byte O).cons src H → Realizes (progL N) (k₀L N) obs H)
    {G : Graph ByteMode ByteLoc Byte O} (hP : Pg.runs G.lab) (hW : G.Wf)
    (hc : (RC11.cat RC11.rs20).cons src G) (hsync : G.ScSync) :
    G.RaceFree RC11.rs20 ∧ G.ApartFree ((RC11.hb RC11.rs20).den G) ∧
      (SC.cat : Cat ByteMode ByteLoc Byte O).cons src G :=
  drf_sc_bytes (specL N hN) (guardedN N hN) (atomInN N hN)
    (fun po => ⟨_, start_invL N hN h1 po⟩) (noReuseN N hN h1) obs rs20_ok rs20_chain Pg hreal hP
    hW hc hsync

/-! ## Each step makes exactly the accesses `accN` logs

The program over the heap logs nothing, so what a step accesses is read off its runs: every run of
a step that returns is the run of LLVM's instructions for its accesses, in order, with nothing else
changing the state, and `accN` logs those instructions' labels (`Inst.heapAccesses`,
`IR/Concurrency/LogicRace.lean`) at the heaps around each, with its result. A lock step runs the
compare-exchange `Inst.exec` runs for `syncCasI` (`lockCas_exec`) and goes on exactly when it took
the lock: the success flag `syncCasRes` reads is `cmpxchgOk` of the result (`syncCasRes_same`)
and `FVM.SyncObjects.Mutex.lockThen` goes on exactly on it (`lockThen_same`), which is what makes its
label an update.
A release runs the exchange of `syncRmwI .xchg` (`unlockXchg_exec`); `main`'s read, a plain `i32`
load; a worker's increment, the load and two plain `i32` stores, the mark's in another block, so
the counter's bytes after the step are those its store wrote (`storeAccs_frame`). The other steps
change nothing and log nothing. The runs that end in an error are left out: none is reachable
(`no_fault`), and `accN` logs a read for one. -/

/-- The plain `i32` load `Inst.exec` runs for `load32` (`IR/Concurrency/HeapKit.lean`). -/
abbrev ldI : Inst := .load (.int 32) (.loc 0) 4 false

/-- The plain `i32` store `Inst.exec` runs for `store32`. -/
abbrev stI : Inst := .store (.int 32) (.loc 1) (.loc 0) 4 false

/-- **A plain `i32` store's run changes the memory as `Mem.store` does.** -/
theorem store32_run {p : Ptr} {x : BitVec 32} {o : Orc} {s s' : St} {l : List Event} {u : Unit}
    (h : (store32 p x).run o s = .ret l (.ok u, s')) :
    ∃ m', s.mem.store (.int 32) (.val p) (syncI32 x) 4 = .ok m' ∧ s'.mem = m' := by
  unfold store32 memWrite at h
  obtain ⟨l₁, m, s₁, l₂, h1, h2⟩ := run_bind_ok_inv h
  have hg : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s) := rfl
  rw [hg] at h1
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨-, hm, hs₁⟩ := h1
  rw [← hm, ← hs₁] at h2
  obtain ⟨l₃, m', s₃, l₄, h3, h4⟩ := run_bind_ok_inv h2
  try dsimp only at h3
  cases hf : s.mem.store (.int 32) (.val p) (syncI32 x) 4 with
  | error e => rw [hf, liftExcept_error, SemM.run_throw] at h3; cases h3
  | ok m'' =>
    rw [hf, liftExcept_ok, SemM.run_pure] at h3
    simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h3
    obtain ⟨-, hm', hs₃⟩ := h3
    rw [← hm', ← hs₃] at h4
    change (setMem m'' : M Unit).run o s = _ at h4
    have e4 : (setMem m'' : M Unit).run o s = .ret [] (.ok (), s.setMem m'') := rfl
    rw [e4] at h4
    cases h4
    exact ⟨m'', rfl, rfl⟩

/-- **A plain `i32` store leaves the `i32` bytes of another block as they were.** -/
theorem storeAccs_frame {p q : Ptr} {x : BitVec 32} {o : Orc} {s s' : St} {l : List Event}
    {u : Unit} (h : (store32 p x).run o s = .ret l (.ok u, s')) (hb : p.blk ≠ q.blk) :
    storeAccs q (heapL.get s') = storeAccs q (heapL.get s) := by
  obtain ⟨m', hst, hs'⟩ := store32_run h
  obtain ⟨q', -, hq, -, -, -, rfl⟩ := Mem.store_eq_ok hst
  cases hq
  have e : bytes32At q (heapL.get s') = bytes32At q (heapL.get s) := by
    show s'.mem.readBytes q.blk q.off.toNat (Ty.int 32).storeSize =
      s.mem.readBytes q.blk q.off.toNat (Ty.int 32).storeSize
    rw [hs']
    exact Mem.readBytes_writeBytes_disjoint _ _ (Or.inl hb)
  unfold storeAccs
  rw [e]

/-- **A lock step's run is its compare-exchange's, and goes on exactly when it took the lock**:
`mutexLockH` ends where `lockCas` ends, from where it started, with a result whose success flag
(`cmpxchgOk`) is whether the step went on. -/
theorem lock_run {n : Nat} {retry next : K} {o : Orc} {s s' : St} {l : List Event}
    {nx : Next St Heap K Nat}
    (h : (mutexLockH (R := Nat) n pL retry next).run o s = .ret l (.ok nx, s')) :
    ∃ l₁ v, (lockCas pL (ownerWord n)).run o s = .ret l₁ (.ok v, s') ∧
      wentOn (.ok nx) = cmpxchgOk v := by
  rw [mutexLockH_eq] at h
  obtain ⟨l₁, w, s₁, l₂, h1, h2⟩ := run_bind_ok_inv h
  obtain ⟨hw, hs₁⟩ := ownerWord?_same (H := Mem) n o s l₁ w s₁ h1
  rw [hw, hs₁] at h2
  obtain ⟨l₃, v, s₃, l₄, h3, h4⟩ := run_bind_ok_inv h2
  obtain ⟨l₅, p, s₅, l₆, h5, h6⟩ := run_bind_ok_inv h4
  obtain ⟨hp, hs₅⟩ := syncCasRes_same (H := Mem) v o s₃ l₅ p s₅ h5
  rw [hs₅] at h6
  obtain ⟨old, ok⟩ := p
  have hok : ok = cmpxchgOk v := hp
  obtain ⟨hnx, hs'⟩ :=
    lockThen_same (H := Mem) (R := Nat) (ownerWord n) pL old ok next retry rfl o s₃ l₆ nx s' h6
  refine ⟨l₃, v, by rw [hs']; exact h3, ?_⟩
  by_cases hc : ∃ c, nx = .cont c
  · obtain ⟨c, rfl⟩ := hc
    exact (hnx.1 ⟨c, rfl⟩).symm.trans hok
  · have hf : ok = false := by
      cases ok
      · rfl
      · exact absurd (hnx.2 rfl) hc
    have hw' : wentOn (.ok nx) = false := by
      cases nx with
      | cont c => exact absurd ⟨c, rfl⟩ hc
      | _ => rfl
    rw [hw', ← hf]
    exact hok

/-- **A release step's run is its exchange's**: `mutexUnlockH` ends where `unlockXchg` ends, from
where it started. -/
theorem unlock_run {n : Nat} {next : K} {o : Orc} {s s' : St} {l : List Event}
    {nx : Next St Heap K Nat}
    (h : (mutexUnlockH (R := Nat) n pL next).run o s = .ret l (.ok nx, s')) :
    ∃ l₁ v, (unlockXchg pL).run o s = .ret l₁ (.ok v, s') := by
  rw [mutexUnlockH_eq] at h
  obtain ⟨l₁, w, s₁, l₂, h1, h2⟩ := run_bind_ok_inv h
  obtain ⟨-, hs₁⟩ := ownerWord?_same (H := Mem) n o s l₁ w s₁ h1
  rw [hs₁] at h2
  obtain ⟨l₃, v, s₃, l₄, h3, h4⟩ := run_bind_ok_inv h2
  obtain ⟨l₅, x, s₅, l₆, h5, h6⟩ := run_bind_ok_inv h4
  obtain ⟨-, hs₅⟩ := syncInt_same (H := Mem) 32 v o s₃ l₅ x s₅ h5
  obtain ⟨l₇, u, s₇, l₈, h7, h8⟩ := run_bind_ok_inv h6
  obtain ⟨-, hs₇⟩ := unlockCheck_same (H := Mem) w x o s₅ l₇ u s₇ h7
  obtain ⟨-, hs₈⟩ :=
    RetsSame.pure (P := fun _ : Next St Heap K Nat => True) trivial o s₇ l₈ nx s' h8
  refine ⟨l₃, v, ?_⟩
  rw [hs₈, hs₇, hs₅]
  exact h3

/-- **A lock step makes exactly the access `accN` logs**: its run is the compare-exchange
`Inst.exec` runs for `syncCasI` (`lockCas_exec`), with the thread's owner word, and goes on exactly
when the compare-exchange took the lock, so `accN`'s accesses are the instruction's label at the
heaps before and after the step with its result (`casAccs_eq`). -/
theorem accs_lock {N : Nat} {i : Tid} {c : K} (hc : isLock c = true) {o : Orc} {s s' : St}
    {l : List Event} {nx : Next St Heap K Nat} (h : (step N i c).run o s = .ret l (.ok nx, s')) :
    ∃ n l₁ v, (Inst.exec #[.ptr (.val pL), syncI32 0, syncI32 (ownerWord n)]
        (syncCasI (.int 32) .acquire .acquire) []).run o s = .ret l₁ (.ok v, s') ∧
      wentOn (.ok nx) = cmpxchgOk v ∧
      accN N i c (heapL.get s) (.ok nx) (heapL.get s') =
        (syncCasI (.int 32) .acquire .acquire).heapAccesses pL (heapL.get s) (heapL.get s') v := by
  cases c with
  | m2 =>
    obtain ⟨l₁, v, h1, hw⟩ := lock_run (n := 0) (retry := .m2) (next := .m3) h
    refine ⟨0, l₁, v, by rw [lockCas_exec]; exact h1, hw, ?_⟩
    show casAccs pL (wentOn (.ok nx)) _ _ = _
    rw [hw]
    exact casAccs_eq _ _ _ _
  | w1 k c =>
    obtain ⟨l₁, v, h1, hw⟩ := lock_run (n := k + 1) (retry := .w1 k c) (next := .w2 k c) h
    refine ⟨k + 1, l₁, v, by rw [lockCas_exec]; exact h1, hw, ?_⟩
    show casAccs pL (wentOn (.ok nx)) _ _ = _
    rw [hw]
    exact casAccs_eq _ _ _ _
  | _ => cases hc

/-- **A release step makes exactly the access `accN` logs**: its run is the exchange `Inst.exec`
runs for `syncRmwI .xchg` (`unlockXchg_exec`), whose label at the heaps before and after the step
`accN` logs (`xchgAccs_eq`). -/
theorem accs_unlock {N : Nat} {i : Tid} {c : K} (hc : isUnlock c = true) {o : Orc} {s s' : St}
    {l : List Event} {nx : Next St Heap K Nat} (h : (step N i c).run o s = .ret l (.ok nx, s')) :
    ∃ l₁ v, (Inst.exec #[.ptr (.val pL), syncI32 0] (syncRmwI .xchg (.int 32) .release) []).run
        o s = .ret l₁ (.ok v, s') ∧
      accN N i c (heapL.get s) (.ok nx) (heapL.get s') =
        (syncRmwI .xchg (.int 32) .release).heapAccesses pL (heapL.get s) (heapL.get s') v := by
  cases c with
  | m4 x =>
    obtain ⟨l₁, v, h1⟩ := unlock_run (n := 0) (next := .m5 x) h
    exact ⟨l₁, v, by rw [unlockXchg_exec]; exact h1, xchgAccs_eq _ _ _ _⟩
  | w3 k c =>
    obtain ⟨l₁, v, h1⟩ := unlock_run (n := k + 1) (next := .w4 k c) h
    exact ⟨l₁, v, by rw [unlockXchg_exec]; exact h1, xchgAccs_eq _ _ _ _⟩
  | _ => cases hc

/-- **`main`'s read makes exactly the access `accN` logs**: its run is a plain `i32` load's, whose
label `accN` logs (`loadAccs_eq`). -/
theorem accs_read {N : Nat} {i : Tid} {o : Orc} {s s' : St} {l : List Event}
    {nx : Next St Heap K Nat} (h : (step N i .m3).run o s = .ret l (.ok nx, s')) :
    ∃ l₁ v, (load32 pC).run o s = .ret l₁ (.ok v, s') ∧
      accN N i .m3 (heapL.get s) (.ok nx) (heapL.get s') =
        ldI.heapAccesses pC (heapL.get s) (heapL.get s') v := by
  obtain ⟨l₁, v, s₁, l₂, h1, h2⟩ := run_bind_ok_inv (x := load32 pC) h
  obtain ⟨l₃, x, s₃, l₄, h3, h4⟩ := run_bind_ok_inv h2
  obtain ⟨-, hs₃⟩ := syncInt_same (H := Mem) 32 v o s₁ l₃ x s₃ h3
  obtain ⟨-, hs'⟩ :=
    RetsSame.pure (P := fun _ : Next St Heap K Nat => True) trivial o s₃ l₄ nx s' h4
  exact ⟨l₁, v, by rw [hs', hs₃]; exact h1, loadAccs_eq pC _ _ v (.loc 0) 4 false⟩

/-- **A worker's increment makes exactly the accesses `accN` logs**: its run is a plain `i32` load
of the counter, then plain `i32` stores of the counter and of the mark, in turn, and `accN` logs
their labels at the heaps around each (`loadAccs_eq`, `storeAccs_eq`): the mark is in another block
than the counter, so the counter's bytes after the step are the ones its store wrote
(`storeAccs_frame`). -/
theorem accs_incr {N k : Nat} {c : Option Tid} {i : Tid} {o : Orc} {s s' : St} {l : List Event}
    {nx : Next St Heap K Nat} (h : (step N i (.w2 k c)).run o s = .ret l (.ok nx, s')) :
    ∃ l₁ v s₁ x l₂ s₂ l₃, (load32 pC).run o s = .ret l₁ (.ok v, s₁) ∧
      (store32 pC x).run o s₁ = .ret l₂ (.ok (), s₂) ∧
      (store32 (tC N k) 1).run o s₂ = .ret l₃ (.ok (), s') ∧
      accN N i (.w2 k c) (heapL.get s) (.ok nx) (heapL.get s') =
        ldI.heapAccesses pC (heapL.get s) (heapL.get s₁) v ++
          (stI.heapAccesses pC (heapL.get s₁) (heapL.get s₂) .unit ++
            stI.heapAccesses (tC N k) (heapL.get s₂) (heapL.get s') .unit) := by
  obtain ⟨l₀, u, s₃, l₄, h0, h4⟩ := run_bind_ok_inv (x := incr N k) h
  obtain ⟨-, hs₃⟩ :=
    RetsSame.pure (P := fun _ : Next St Heap K Nat => True) trivial o s₃ l₄ nx s' h4
  rw [← hs₃] at h0
  obtain ⟨l₁, v, s₁, l₅, h1, h5⟩ := run_bind_ok_inv h0
  obtain ⟨l₆, x, s₆, l₇, h6, h7⟩ := run_bind_ok_inv h5
  obtain ⟨-, hs₆⟩ := syncInt_same (H := Mem) 32 v o s₁ l₆ x s₆ h6
  rw [hs₆] at h7
  obtain ⟨l₂, u₂, s₂, l₃, h2, h3⟩ := run_bind_ok_inv h7
  refine ⟨l₁, v, s₁, x + 1, l₂, s₂, l₃, h1, h2, h3, ?_⟩
  show loadAccs pC (heapL.get s) ++ (storeAccs pC (heapL.get s') ++
    storeAccs (tC N k) (heapL.get s')) = _
  rw [storeAccs_frame (q := pC) h3 (show 4 + N + k ≠ 2 by omega),
    loadAccs_eq pC _ (heapL.get s₁) v (.loc 0) 4 false,
    storeAccs_eq pC (heapL.get s₁) _ .unit (.loc 1) (.loc 0) 4 false,
    storeAccs_eq (tC N k) (heapL.get s₂) _ .unit (.loc 1) (.loc 0) 4 false]

/-- The steps that access no memory: spawns, joins, ends. -/
def isQuiet : K → Bool
  | .m0 | .m1 _ | .m5 _ | .w0 _ | .w4 _ _ | .w5 _ => true
  | _ => false

/-- **The other steps change nothing and log nothing.** -/
theorem accs_quiet {N : Nat} {i : Tid} {c : K} (hc : isQuiet c = true) {o : Orc} {s s' : St}
    {l : List Event} {nx : Next St Heap K Nat} (h : (step N i c).run o s = .ret l (.ok nx, s')) :
    s' = s ∧ accN N i c (heapL.get s) (.ok nx) (heapL.get s') = [] := by
  cases c <;> (try cases hc) <;>
    exact ⟨(RetsSame.pure (P := fun _ : Next St Heap K Nat => True) trivial o s l nx s' h).2, rfl⟩

/-! ## The logged runs -/

/-- The byte accesses of the logged run that stops within `n` pool steps under schedule `sch`. -/
def accsL (N n : Nat) (sch : Nat → Nat) : Option (List ByteAcc) :=
  match runN (progL N) ⟨fun _ => Orc.zero, sch⟩ n (0, k₀L N) with
  | .ret l _ => some (l.filterMap fun e => match e.2 with
    | .mem w => some w
    | _ => none)
  | _ => none

/-- The numbers of updates, plain reads and plain writes among accesses. -/
def counts (as : List ByteAcc) : Nat × Nat × Nat :=
  ((as.filter (·.isUpdate)).length,
    (as.filter fun w => !w.isWrite && !w.isAtomic).length,
    (as.filter fun w => w.isWrite && !w.isUpdate).length)

-- two workers: each of the three threads takes and gives the lock once (`8` byte updates), reads
-- the counter (`4` plain reads); each worker writes the counter and its mark (`8` plain writes)
#guard (accsL 2 300 (fun _ => 0)).map counts = some (24, 12, 16)
#guard (List.range 6).all fun s =>
  (accsL 2 400 (fun n => (n * 7 + s * 13) / 3 % 5)).map counts = some (24, 12, 16)

#print axioms race_free_graph
#print axioms drf_scA
#print axioms drf_sc

end LLVM2Lean.Tests.IR.Concurrency.MutexN
