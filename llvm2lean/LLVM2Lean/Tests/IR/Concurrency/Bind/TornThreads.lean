import LLVM2Lean.Tests.IR.Concurrency.Bind.CohDefault

/-!
# Two threads' atomic stores at one count of their own, and a torn read (`Bind/Guess.lean`, `grpOf`)

No tearing among joint sources (`Graph.NoTearJ`, `llvmSCNT'`) compares the accesses of the writes
an atomic read's bytes read from (`Lab.aacc`: the write's group, its thread and its access's first
event), so two threads' writes are two accesses whatever groups they name. The guessing heap's
groups pair the thread's code with its count (`grpOf`, injective, `grpOf_inj`), so two threads'
accesses have different groups even when each is at the same count of its own thread's requests;
no tearing no longer needs them to.

**The run** (`tornM`, `tornRun`): `main` spawns `@t2`, then stores `1` to the `i16` `@x`
(`monotonic`); `@t2` runs two fences, then stores `514` (bytes `2`, `2`); `main` then loads `@x`,
its first byte from its own store, its second from `@t2`'s (`pickTorn`): `513`, a value neither
store wrote. `main`'s store writes in its twelfth request (count `11`: the setup's markers, `@x`'s
initialisation, its `alloca`'s marker, the thread id's record check and write and its own record
check come first) and `@t2`'s in its fourth (count `3`, after its record check), so with groups that
ignored the thread and counted `@t2`'s from `8` they would share a group.
The run's log (`tornOf grpOf`):
* is accepted by SC on bytes in order (`torn_cons`): each byte reads a write of it, and no
  `po ∪ rf ∪ co ∪ fr` cycle runs through the two bytes;
* is rejected without tearing among joint sources (`torn_not`): the read's two bytes read from two
  write accesses;
* is rejected by it with such groups too (`tornOf byCount`, `tornByCount_not`): both stores are in
  group `11`, but of two threads, so of two accesses. Groups ignoring the thread let this run in
  while no tearing compared groups alone, before FVM v0.3.0's access identity.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.TornThreads

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind.Key (bSC graphL b8 cons_of_consB)
open LLVM2Lean.Tests.IR.Concurrency.Bind.NoTear (bNT noTearB consNT_of not_cons_of)
open LLVM2Lean.Tests.IR.Concurrency.Bind.Letter (modOf mainOf sameLog fnB)
open LLVM2Lean.Tests.IR.Concurrency.Bind.CohDefault (bmAt rlxM)

/-! ## The run -/

/-- **The module**: `main` spawns `@t2`, stores `1` to `@x`, then loads it; `@t2` runs two fences
and stores `514`; every access `monotonic`, of `i16`. -/
def tornSrc : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@x = global i16 0, align 2
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @t2(ptr %arg) {
  fence seq_cst
  fence seq_cst
  store atomic i16 514, ptr @x monotonic, align 2
  ret ptr null
}
define i32 @main() {
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  store atomic i16 1, ptr @x monotonic, align 2
  %r = load atomic i16, ptr @x monotonic, align 2
  ret i32 0
}"

/-- The module. -/
def tornM : Module := modOf tornSrc

/-- The `n`-th latest write of byte `c` in the log, with its key; the initial value if none. -/
def nthW (log : GLog) (c : ByteLoc) (n : Nat) : BCh :=
  match (log.reverse.filterMap fun o => match o.wbyteAt c, o.wkeyAt c with
    | some v, some k => some (v, k)
    | _, _ => none)[n]? with
  | some (v, k) => (v, some k)
  | none => (Byte.poison, none)

/-- **The torn choices**: an atomic two-byte read takes its first byte from the second-latest write
of it and its second from the latest; everything else as `pickSC`. -/
def pickTorn : Pick
  | _, .read m _ x, _, log =>
    if ModeClass.atomic m && x.size == 2 then [nthW log (x.byte 0) 1, nthW log (x.byte 1) 0]
    else scChoices log x
  | _, .write _ _ x _, _, log => List.replicate x.size log.length
  | _, .upd _ _ _ x _, _, log => (scChoices log x, List.replicate x.size log.length)
  | _, .fence .., _, _ => ()

/-- The pool program of the module over the guessing heap with those choices. -/
abbrev progT := tprogG (H := GMem pickTorn) {} tornM

/-- Its start: `main` alone, in a module that spawns. -/
def k₀T : Cfg (StG (GMem pickTorn)) (GSh) Event (TCtlG (GMem pickTorn)) Ret :=
  gThreadsInit pickTorn (entrySetup tornM (mainOf tornM) []) true

/-- **The schedule**: `main` for nine steps (up to its store), then `@t2` (the ready threads'
second) for four (its entry, its fences and its store), then `main` (its load). -/
def poT : POrc := POrc.ofList (fun _ => ([], [])) (List.replicate 9 0 ++ List.replicate 4 1)

/-- **`@x`'s block**: the first made, two bytes at alignment `2`, at the start of the main
thread's arena. -/
def xB : BlockId :=
  BlockId.ofFixed 0 { size := 2, align := 2, addr := .ofNat 64 (arenaBase 0), kind := .global }

/-- **`main`'s `alloca`**: the seventh block made, after `@x` and the module's code blocks. -/
def tB : BlockId :=
  BlockId.ofFixed 6 { size := 8, align := 8, addr := .ofNat 64 (arenaBase 0 + 96), kind := .stack }

/-- A `seq_cst` fence's byte mode, in group `g`. -/
def fenceAt (g : Nat) : ByteMode :=
  { md := .atom .seqCst .system, grp := g, acc := { blk := 0, off := 0, size := 0 }, idx := 0 }

/-- **The run's log, its groups given by `g`** (of a thread's code and its count of requests): the
setup's markers (`@x`, then the code of `@t2`, `main`, `pthread_create` and the two labels; counts
`0` to `5` of `main`), `@x`'s initialisation (count `6`, key `6`), the entry of `main`'s window
(function `1`, count `7`), the marker of `main`'s `alloca` (count `8`), the spawn, the thread id
written into the `alloca` (its record check, count `9`; the write, count `10`, key `10`), `main`'s
store of `1` (record check `11`; write `12`, key `12`), the entry of `@t2`'s window (function `0`,
count `0`), `@t2`'s two fences (counts `1`, `2`) and store of `514` (record check `3`; write `4`,
key `17`), and `main`'s load: its record check (count `13`), then the load (count `14`), its first
byte `1` from `main`'s store, its second `2` from `@t2`'s. A store reads its block's liveness bytes before it
writes (`gWriteChk`). -/
def tornOf (g : Nat → Nat → Nat) : BLog Event :=
  let mark (n : Nat) (b : BlockId) : Ev Event BAcc :=
    ([], .mem (.fence
      ({ md := .na, grp := g 0 n, acc := { blk := b, off := 0, size := 0 }, idx := 0 }, none, none)))
  let win (t : Tid) (gr w f : Nat) : Ev Event BAcc :=
    (t, .mem (.fence ({ md := .na, grp := gr, acc := fnWinEntryLoc w f, idx := 0 }, none, none)))
  let live (t : Tid) (gr : Nat) (b : BlockId) : BLog Event :=
    (List.range 2).map fun j =>
      (t, .mem (.read (b, recBase + j) recLive
        ({ md := .na, grp := gr, acc := { blk := b, off := recBase, size := 2 }, idx := j }, none, none)))
  (mark 0 xB :: (List.range 5).map fun j => mark (j + 1) (fnB (j + 1) (decide (3 ≤ j)))) ++
    (List.range 2).map (fun i => ([], .mem (.write (xB, i) (b8 0) (bmAt .na (g 0 6) xB 2 i, none,
      some 6)))) ++
    [win [] (g 0 7) 1 1, mark 8 tB, ([], .spawn [0])] ++ live [] (g 0 9) tB ++
    (List.range 8).map (fun i =>
      ([], .mem (.write (tB, i) (b8 (if i = 0 then 2 else 0)) (bmAt .na (g 0 10) tB 8 i, none,
        some 10)))) ++ live [] (g 0 11) xB ++
    (List.range 2).map (fun i => ([], .mem (.write (xB, i) (b8 (if i = 0 then 1 else 0))
      (bmAt rlxM (g 0 12) xB 2 i, none, some 12)))) ++
    [win [0] (g (Tid.enc [0]) 0) 1 0,
     ([0], .mem (.fence (fenceAt (g (Tid.enc [0]) 1), none, none))),
     ([0], .mem (.fence (fenceAt (g (Tid.enc [0]) 2), none, none)))] ++
    live [0] (g (Tid.enc [0]) 3) xB ++
    (List.range 2).map (fun i => ([0], .mem (.write (xB, i) (b8 2)
      (bmAt rlxM (g (Tid.enc [0]) 4) xB 2 i, none, some 17)))) ++
    live [] (g 0 13) xB ++
    [([], .mem (.read (xB, 0) (b8 1) (bmAt rlxM (g 0 14) xB 2 0, some 12, none))),
     ([], .mem (.read (xB, 1) (b8 2) (bmAt rlxM (g 0 14) xB 2 1, some 17, none)))]

/-- The run's log, at the guessing heap's groups. -/
def tornRun : BLog Event := tornOf grpOf

-- The run's fourteen steps: the log above, its two stores in different groups.
#guard match runN progT poT 14 (0, k₀T) with
  | .ret l (.inl (14, _)) => sameLog l tornRun
  | _ => false
#guard grpOf 0 12 != grpOf (Tid.enc [0]) 4

/-! ## The judgements -/

/-- No tearing among joint sources gives `noTearB`. -/
theorem noTearB_of_noTearJ {G : Graph ByteMode ByteLoc Byte Empty}
    (hn : G.NoTearJ ByteMode.group ByteMode.idx) : noTearB G = true := by
  unfold noTearB
  refine List.all_eq_true.mpr fun r _ => List.all_eq_true.mpr fun r' _ => ?_
  split
  · rename_i a a' h h' h₁ h₂ h₃ h₄
    by_cases ha : a = a'
    · have hh := hn r r' a h h' h₁ (by rw [ha]; exact h₂) h₃ h₄
      simp [ha, hh]
    · simp [ha]
  · rfl

/-- A graph `noTearB` rejects tears among joint sources. -/
theorem not_noTearJ_of_noTearB {G : Graph ByteMode ByteLoc Byte Empty} (h : noTearB G = false) :
    ¬ G.NoTearJ ByteMode.group ByteMode.idx := fun hn => by
  rw [noTearB_of_noTearJ hn] at h
  cases h

/-- **SC on bytes accepts the run's log in order.** -/
theorem torn_cons : bSC.Cons tornRun := cons_of_consB (by decide +kernel)

/-- **Without tearing among joint sources the run's log is rejected**: the load's two bytes, one
access, read from `main`'s store and `@t2`'s, which are two accesses (of two threads, in different
groups). -/
theorem torn_not : ¬ bNT.Cons tornRun :=
  not_cons_of (by rw [Key.graph_eq]; exact not_noTearJ_of_noTearB (by decide +kernel))

/-- **Groups that ignore the thread**: `main`'s count, and `@t2`'s from `8`. -/
def byCount (t n : Nat) : Nat := if t = 0 then n else n + 8

/-- **With groups that ignore the thread, it is rejected too**: both stores are in group `11`, but
of `main` and `@t2`, so the load's two bytes read from two write accesses. The verdict flipped in
FVM v0.3.0, whose no tearing compares sources by access (group, thread and first event,
`Lab.aacc`) rather than by group alone: by group, the two stores were one write, and this run was
accepted. -/
theorem tornByCount_not : ¬ bNT.Cons (tornOf byCount) :=
  not_cons_of (by rw [Key.graph_eq]; exact not_noTearJ_of_noTearB (by decide +kernel))

end LLVM2Lean.Tests.IR.Concurrency.Bind.TornThreads

