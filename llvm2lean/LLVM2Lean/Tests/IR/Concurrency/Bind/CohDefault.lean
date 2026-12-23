import LLVM2Lean.Tests.IR.Concurrency.Bind.Key
import LLVM2Lean.Tests.IR.Concurrency.Bind.Letter
import LLVM2Lean.Tests.IR.Concurrency.Bind.NoTear
import FVM.Libraries.Concurrency.Model.Extension.Fit
import FVM.Libraries.Concurrency.Model.Extension.JointUpd
import FVM.Libraries.Concurrency.Model.Check
import FVM.Libraries.Memory.Binding.DRF.Program
import FVM.Libraries.Memory.Binding.DRF.Check
import LLVM2Lean.IR.Concurrency.Bind.Poison

/-!
# LLVM's default and its RC11 variant on load buffering (`IR/Concurrency/Bind/Req.lean`)

LLVM's default (`llvmDefault`) is LangRef's race rule over coherence-only (RC11 without
`acyclic (po ∪ rf)`) with `rs20`, every update atomic towards the write it reads and no tearing in
coherence, with updates that read no write seeing their predecessors beside the rule
(`LlvmUpdNoneOk`); its RC11 variant (`llvmDefaultRC11`) is the same over RC11. A race-free log is
accepted by the default when the model accepts it (`wcons_coh_of`, decided by `cgC` and
`noTearCL`) and it meets `LlvmUpdNoneOk`, which holds when no update that reads no write has a
coherence predecessor (`updFirstL`; `default_of_raceFree`). Logs of the guessing heap,
written out as the heap logs them (byte accesses with their source and coherence keys):

* **Load buffering** (`lbL`): `main` spawns `[0]` and `[1]`; `[0]` loads `@x` then stores `1` to
  `@y`, `[1]` loads `@y` then stores `1` to `@x`, all `monotonic` `i8`, and each load reads the
  other thread's later store. Nothing synchronises, the accesses are atomic and of one extent, so
  no read races and the rule is the model (`llvmPoison_wcons_iff`). The default accepts it
  (`lb_default`): coherence-only has no `po ∪ rf` axiom. The RC11 variant rejects it
  (`lb_not_rc11`): `R x →po W y →rf R y →po W x →rf R x` is a `po ∪ rf` cycle.
* **Thin air reaching an index** (`taL`): the same shape with `42`, the run of
  ```
  ; [0]                                        ; [1]
  %r1 = load atomic i8, ptr @x monotonic       %r2 = load atomic i8, ptr @y monotonic
  store atomic i8 %r1, ptr @y monotonic        store atomic i8 %r2, ptr @x monotonic
  %p = getelementptr inbounds [4 x i8], ptr @a, i64 0, i8 %r1
  store i8 1, ptr %p                           ; UB unless 0 <= %r1 < 4
  ```
  in which both loads read `42`, a value no thread computes from anything but itself, up to the
  store through `%p`, with two threads spawned by an empty `main`. The default accepts it
  (`ta_default`); the RC11 variant rejects it (`ta_not_rc11`).
* **The thin-air module, reported** (`taM`, `ta_reportsTU`): the program above at `i8`, `@t2`
  spawned by `main`, run over the guessing heap with choices that name the stores' keys, the
  later one's included (`pickTA`; the heap issues them unchecked, `Bind/Guess.lean`, `issue`),
  under a schedule that runs `@t2`'s load and store, then `main`'s, then `main`'s store through
  `%p`, poison, which is UB. The run's log has no race, the default accepts it (`taRun_default`), so LLVM's safety
  judgement at the default reports the UB (`ta_reportsTU`, the run's evaluation checked by
  `#guard`); the RC11 variant rejects that log (`taRun_not_rc11`).
* **The agreement's hypothesis fails on them** (`lb_disagree`): a log with an acyclic accepted
  revaluation is judged alike by both (`llvmDefault_wcons_iff_rc11`); these logs have no racing
  read, so their only revaluation is their own graph, which is cyclic.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.CohDefault

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind.Key (graphL graph_eq' cgC cg_of_cgC b8)
open LLVM2Lean.Tests.IR.Concurrency.Bind.NoTear (coLog noTearCL noTearC_of_noTearCL)
open FVM.Concurrency.Check (not_cons_of_check)
open FVM.Memory.Binding.DRF (raceFreeA_of_check)
open LLVM2Lean.Tests.IR.Concurrency.Bind.Letter (modOf mainOf sameLog fnB markEv fnWinEv)

/-- LLVM's default with no observation. -/
abbrev bD := llvmDefault (O := Empty) (fun _ : Event => none)

/-- Its RC11 variant. -/
abbrev bDR := llvmDefaultRC11 (O := Empty) (fun _ : Event => none)

/-- `monotonic` at the system scope. -/
abbrev rlxM : AccMode := .atom .monotonic .system

/-- `@x`, `@y`: one byte each, in blocks `1` and `2`. -/
def xL : AccLoc := { blk := 1, off := 0, size := 1 }
def yL : AccLoc := { blk := 2, off := 0, size := 1 }

/-- **The load-buffering log with value `v`**: the spawns, then `[0]`'s load of `@x` (group `0`,
reading `v` from key `1`) and store of `v` to `@y` (group `1`, key `1`), then `[1]`'s load of `@y`
(group `2`, reading `v` from key `1`) and store of `v` to `@x` (group `3`, key `1`). -/
def lbOf (v : BitVec 8) : BLog Event :=
  let rx : BReq (List Byte) := .read rlxM 0 xL
  let wy : BReq Unit := .write rlxM 1 yL [b8 v]
  let ry : BReq (List Byte) := .read rlxM 2 yL
  let wx : BReq Unit := .write rlxM 3 xL [b8 v]
  let c : List BCh := [(b8 v, some 1)]
  [([], .spawn [0]), ([], .spawn [1])] ++ tagAccs [0] (rx.accs c) ++ tagAccs [0] (wy.accs [1]) ++
    tagAccs [1] (ry.accs c) ++ tagAccs [1] (wx.accs [1])

/-- Load buffering with `1`. -/
def lbL : BLog Event := lbOf 1

/-- The thin-air run with `42`, up to the store through `%p`. -/
def taL : BLog Event := lbOf 42

/-- **The default's model accepts a log** whose graph coherence-only with every source joint
accepts (`cgC`), and which does not tear in coherence (`noTearCL`). -/
theorem wcons_coh_of {L : BLog Event}
    (hc : cgC (Coh.catJ ByteMode.group ByteMode.idx RC11.rs20 .any) L = true)
    (hn : noTearCL L = true) :
    (llvmBinding (llvmDefaultModel (O := Empty)) (llvmRaceRule RC11.rs20) (fun _ : Event => none)).WCons L := by
  have h := cg_of_cgC (race := (llvmRaceRule RC11.rs20)) hc
  have ht := noTearC_of_noTearCL hn
  rw [← graph_eq' (llvmDefaultModel (O := Empty)) (llvmRaceRule RC11.rs20) L] at ht
  exact ⟨h.1, ⟨h.2.1, ht⟩, h.2.2⟩

/-- **No update that reads no write has a coherence predecessor**, decided on a log's graph:
then `LlvmUpdNoneOk` asks nothing (`Graph.UpdNoneOk.of_first`). -/
def updFirstL (L : BLog Event) : Bool :=
  (coLog L).all fun wu =>
    !((((graphL L).lab wu.2).any Lab.isU) && decide ((graphL L).rf wu.2 = none))

theorem updNoneOk_of_updFirstL {L : BLog Event} (h : updFirstL L = true) :
    LlvmUpdNoneOk (O := Empty) (graphL L) :=
  Graph.UpdNoneOk.of_first fun u hu hn w hco => by
    have := List.all_eq_true.mp h (w, u) hco
    obtain ⟨l, hl, hU⟩ := hu
    simp [hl, hU, hn] at this

/-- **The default accepts a race-free log** whose graph coherence-only with every source joint
accepts, which does not tear in coherence, and which meets `LlvmUpdNoneOk`: the rule is the model
there (`llvmPoison_wcons_iff`), and the condition beside it holds (`llvmDefault_wcons`). -/
theorem default_of_raceFree {L : BLog Event} (hf : (graphL L).RaceFreeA RC11.rs20)
    (hc : cgC (Coh.catJ ByteMode.group ByteMode.idx RC11.rs20 .any) L = true)
    (hn : noTearCL L = true) (hu : LlvmUpdNoneOk (O := Empty) (graphL L)) : bD.WCons L := by
  have e : bD.graph L = graphL L := graph_eq' _ _ _
  refine llvmDefault_wcons.mpr ⟨(llvmPoison_wcons_iff (sm := llvmDefaultModel) (rs := RC11.rs20)
    (race := (llvmRaceRule RC11.rs20)) (llvmModel_readsEvents (ix := llvmDefaultIx) LlvmTear.ntc_ne) ?_ ?_).mpr
    (wcons_coh_of hc hn), e ▸ hu⟩
  · rw [graph_eq']; exact hf.raceFree
  · rw [graph_eq']; exact hf.apartFree

/-- **A log the default accepts meets `LlvmUpdNoneOk`**, and the rule over its model accepts it. -/
theorem rule_of_default {L : BLog Event} (h : bD.WCons L) :
    (llvmPoison (llvmDefaultModel (O := Empty)) RC11.rs20 (fun _ : Event => none)).WCons L ∧
      LlvmUpdNoneOk (O := Empty) (graphL L) := by
  have e : bD.graph L = graphL L := graph_eq' _ _ _
  exact ⟨(llvmDefault_wcons.mp h).1, e ▸ (llvmDefault_wcons.mp h).2⟩

/-- **The RC11 variant's model rejects a log** whose graph RC11 with every source joint
rejects. -/
theorem not_wcons_rc11_of {L : BLog Event}
    (h : ¬ (RC11.catJ ByteMode.group ByteMode.idx RC11.rs20 .any).cons .anyValue (graphL L)) :
    ¬ (llvmBinding (llvmDefaultRC11Model (O := Empty)) (llvmRaceRule RC11.rs20) (fun _ : Event => none)).WCons
      L := fun hc => by
  have := hc.2.1.1.1
  rw [graph_eq'] at this
  exact h this

/-! ## Load buffering -/

/-- **The load-buffering log has no race of either kind**: its accesses are atomic and of one
extent. -/
theorem lb_raceFree : (graphL lbL).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **The default accepts load buffering**: race-free, so the rule is the model
(`llvmPoison_wcons_iff`), which accepts its graph. -/
theorem lb_default : bD.WCons lbL :=
  default_of_raceFree lb_raceFree (by decide +kernel) (by decide +kernel)
    (updNoneOk_of_updFirstL (by decide +kernel))

/-- **The RC11 variant rejects it**: the rule is its model there too, which rejects the
`po ∪ rf` cycle. -/
theorem lb_not_rc11 : ¬ bDR.WCons lbL := fun h => by
  refine not_wcons_rc11_of
    (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel))
    ((llvmPoison_wcons_iff (sm := llvmDefaultRC11Model) (rs := RC11.rs20) (race := (llvmRaceRule RC11.rs20))
      (llvmModel_readsEvents (ix := llvmDefaultRC11Ix) LlvmTear.ntc_ne) ?_ ?_).mp
        (byteRuleW_wcons.mp h).1)
  · rw [graph_eq']; exact lb_raceFree.raceFree
  · rw [graph_eq']; exact lb_raceFree.apartFree

/-- **So the two disagree on it, and it has no acyclic accepted revaluation**
(`llvmDefault_wcons_iff_rc11` would make them agree). -/
theorem lb_disagree : ¬ LlvmAcyclicReval (O := Empty) (fun _ : Event => none) lbL := fun h =>
  lb_not_rc11 ((llvmDefault_wcons_iff_rc11 h).mp lb_default)

/-! ## Thin air reaching an index -/

/-- **The thin-air log has no race of either kind.** -/
theorem ta_raceFree : (graphL taL).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **The default accepts the run in which both loads read `42`**: `[0]`'s index is `42`, so its
store through `@a[42]` is out of bounds, UB the default reaches. -/
theorem ta_default : bD.WCons taL :=
  default_of_raceFree ta_raceFree (by decide +kernel) (by decide +kernel)
    (updNoneOk_of_updFirstL (by decide +kernel))

/-- **The RC11 variant rejects it**, so it does not reach the out-of-bounds store this way. -/
theorem ta_not_rc11 : ¬ bDR.WCons taL := fun h => by
  refine not_wcons_rc11_of
    (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel))
    ((llvmPoison_wcons_iff (sm := llvmDefaultRC11Model) (rs := RC11.rs20) (race := (llvmRaceRule RC11.rs20))
      (llvmModel_readsEvents (ix := llvmDefaultRC11Ix) LlvmTear.ntc_ne) ?_ ?_).mp
        (byteRuleW_wcons.mp h).1)
  · rw [graph_eq']; exact ta_raceFree.raceFree
  · rw [graph_eq']; exact ta_raceFree.apartFree

/-! ## The thin-air module, reported -/

/-- **WLB's thin-air program** at `i8`: `main` spawns `@t2`, then loads `@x`, stores what it read
to `@y` and to `@a[%r1]`; `@t2` loads `@y` and stores what it read to `@x`; all `monotonic` but
the last store, plain, out of bounds unless `%r1 < 4`. -/
def taSrc : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@x = global i8 0, align 1
@y = global i8 0, align 1
@a = global [4 x i8] zeroinitializer, align 1
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @t2(ptr %arg) {
  %r2 = load atomic i8, ptr @y monotonic, align 1
  store atomic i8 %r2, ptr @x monotonic, align 1
  ret ptr null
}
define i32 @main() {
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r1 = load atomic i8, ptr @x monotonic, align 1
  store atomic i8 %r1, ptr @y monotonic, align 1
  %i = zext i8 %r1 to i64
  %p = getelementptr inbounds [4 x i8], ptr @a, i64 0, i64 %i
  store i8 1, ptr %p, align 1
  ret i32 0
}"

/-- The thin-air module. -/
def taM : Module := modOf taSrc

/-- **The thin-air choices**: an atomic load reads `42` from the write at key `100`, and an atomic
store takes key `100`; everything else as `pickSC` (plain stores keyed by the log's length). The
guessing heap issues them without checking them against the log (`issue`), so the run below
reaches a log in which each load reads the other thread's later store. -/
def pickTA : Pick
  | _, .read m _ x, _, sh =>
    if ModeClass.atomic m then (List.range x.size).map fun _ => (b8 42, some 100)
    else scChoices sh x
  | _, .write m _ x _, _, sh =>
    if ModeClass.atomic m then List.replicate x.size 100 else List.replicate x.size sh.length
  | _, .upd _ _ _ x _, _, sh => (scChoices sh x, List.replicate x.size sh.length)
  | _, .fence .., _, _ => ()

/-- The pool program of the thin-air module over the guessing heap with those choices. -/
abbrev progTA := tprogG (H := GMem pickTA) {} taM

/-- Its start: `main` alone, in a module that spawns. -/
def k₀TA : Cfg (StG (GMem pickTA)) (GSh) Event (TCtlG (GMem pickTA)) Ret :=
  gThreadsInit pickTA (entrySetup taM (mainOf taM) []) true

/-- **The schedule**: `main` for six steps (up to the spawn), then `@t2` (the ready threads'
second) for three (its load and store), then `main` again (the thread id, its load and store, the
store through `%p`). -/
def poTA : POrc := POrc.ofList (fun _ => ([], [])) (List.replicate 6 0 ++ List.replicate 3 1)

/-- Byte `i` of an access of `sz` bytes at block `b`, mode `md`, in group `g`. -/
def bmAt (md : AccMode) (g b sz i : Nat) : ByteMode :=
  { md := md, grp := g, acc := { blk := b, off := 0, size := sz }, idx := i }

/-- The block of `@x`, the first made, at the start of the main thread's arena. A block id
encodes its fixed fields (`BlockId.ofFixed`). -/
def xB : BlockId :=
  BlockId.ofFixed 0 { size := 1, align := 1, addr := .ofNat 64 (arenaBase 0), kind := .global }

/-- The block of `@y`, the second made. -/
def yB : BlockId :=
  BlockId.ofFixed 1 { size := 1, align := 1, addr := .ofNat 64 (arenaBase 0 + 16), kind := .global }

/-- The block of `@a`, the third made. -/
def aB : BlockId :=
  BlockId.ofFixed 2 { size := 4, align := 1, addr := .ofNat 64 (arenaBase 0 + 32), kind := .global }

/-- `main`'s `alloca`: the ninth block made, after the globals and the five code blocks. -/
def tB : BlockId :=
  BlockId.ofFixed 8 { size := 8, align := 8, addr := .ofNat 64 (arenaBase 0 + 128), kind := .stack }

/-- **A record check's reads** (`gLiveCheck`): block `b`'s lifetime and end bytes, read by thread
`t` in group `g`, both live from their initial values. -/
def liveRd (t : Tid) (g : Nat) (b : BlockId) : BLog Event :=
  (List.range 2).map fun j =>
    (t, .mem (.read (b, recBase + j) recLive
      ({ md := .na, grp := g, acc := { blk := b, off := recBase, size := 2 }, idx := j }, none, none)))

/-- **The run's log before the faulting store**: the setup's markers (the globals `@x`, `@y`, `@a`,
blocks `xB`, `yB`, `aB`, then the code of `@t2`, `main`, `pthread_create` and the two labels), the
globals' initialisation, the entry of `main`'s window (its first, function `1`) at its frame's
push, the marker of `main`'s `alloca` (block `tB`), the spawn, the entry of `@t2`'s window (function
`0`), `@t2`'s record check of `@y` and its load (reading `42` at key `100`, `main`'s later store),
its record check of `@x` and its store to it (key `100`), the thread id written into the `alloca`
after its record check (key `19`, the log's length), `main`'s record check of `@x` and its load
(reading `42` at key `100`), its record check of `@y` and its store to it (key `100`). A group pairs
its thread's code with the thread's count of requests (`grpOf`): `@t2`'s counts are `0` to `4`,
`main`'s go on from `13`. -/
def taRun : BLog Event :=
  [markEv 0 xB, markEv 1 yB, markEv 2 aB] ++
    (List.range 5).map (fun j => markEv (j + 3) (fnB (j + 3) (decide (3 ≤ j)))) ++
  [([], .mem (.write (xB, 0) (b8 0) (bmAt .na (grpOf 0 8) xB 1 0, none, some 8))),
   ([], .mem (.write (yB, 0) (b8 0) (bmAt .na (grpOf 0 9) yB 1 0, none, some 9)))] ++
    (List.range 4).map (fun i =>
      ([], .mem (.write (aB, i) (b8 0) (bmAt .na (grpOf 0 10) aB 4 i, none, some 10)))) ++
    [fnWinEv [] (grpOf 0 11) 1 1, markEv 12 tB, ([], .spawn [0]),
      fnWinEv [0] (grpOf (Tid.enc [0]) 0) 1 0] ++
    liveRd [0] (grpOf (Tid.enc [0]) 1) yB ++
    [([0], .mem (.read (yB, 0) (b8 42)
      (bmAt rlxM (grpOf (Tid.enc [0]) 2) yB 1 0, some 100, none)))] ++
    liveRd [0] (grpOf (Tid.enc [0]) 3) xB ++
    [([0], .mem (.write (xB, 0) (b8 42) (bmAt rlxM (grpOf (Tid.enc [0]) 4) xB 1 0, none,
       some 100)))] ++
    liveRd [] (grpOf 0 13) tB ++
    (List.range 8).map (fun i =>
      ([], .mem (.write (tB, i) (b8 (if i = 0 then 2 else 0)) (bmAt .na (grpOf 0 14) tB 8 i, none,
        some 19)))) ++
    liveRd [] (grpOf 0 15) xB ++
    [([], .mem (.read (xB, 0) (b8 42) (bmAt rlxM (grpOf 0 16) xB 1 0, some 100, none)))] ++
    liveRd [] (grpOf 0 17) yB ++
    [([], .mem (.write (yB, 0) (b8 42) (bmAt rlxM (grpOf 0 18) yB 1 0, none, some 100)))]

/-- The store's UB: `%p` is poison, `getelementptr inbounds` out of `@a`'s bounds. -/
def taWhy : String := "memory access through a poison pointer"

-- The run's fifteen steps, then `main`'s faulting move, which logs nothing.
#guard match runN progTA poTA 15 (0, k₀TA) with
  | .ret l (.inl (15, k)) =>
    sameLog l taRun && (match move progTA poTA k .root with
      | some (.ret l' (.error (.err (.ub w)), _)) => l'.isEmpty && w == taWhy
      | _ => false)
  | _ => false

section Checks
open LLVM2Lean.Tests.IR.Concurrency.Bind.Key (bSC)
open FVM.Memory.Binding (rfList coList)
open FVM.Concurrency.Check (mkG wfB okB consB coOf)
open FVM.Memory.Binding.DRF (racyAChk)

/-! The run's graph's checks, one decision each (the proofs below combine them). -/

/-- The threads of `taRun`'s graph (`graphL`'s). -/
abbrev taThr := (poolLabels bSC.plab (bSC.mlog taRun) (numThr (bSC.mlog taRun))).thr
/-- The reads-from list of `taRun`'s graph. -/
abbrev taRf :=
  rfList bSC.plab (PoolEv.src bSC.rsrc) (PoolEv.key bSC.wkey) (bSC.mlog taRun)
    (numThr (bSC.mlog taRun))
/-- The coherence list of `taRun`'s graph. -/
abbrev taCo := coList bSC.plab (PoolEv.key bSC.wkey) (bSC.mlog taRun) (numThr (bSC.mlog taRun))

theorem taRun_wfB : wfB taThr taRf taCo = true := by decide +kernel

theorem taRun_racy : racyAChk taThr taRf taCo RC11.rs20 = (true, false) := by decide +kernel

theorem taRun_rcOk : okB (mkG taThr taRf taCo) (mkG taThr taRf taCo) (coOf taCo)
    (mkG taThr taRf taCo).events (RC11.catJ ByteMode.group ByteMode.idx RC11.rs20 .any) = true := by
  decide +kernel

theorem taRun_rcCons : consB (mkG taThr taRf taCo) (mkG taThr taRf taCo) (coOf taCo)
    (mkG taThr taRf taCo).events .anyValue (RC11.catJ ByteMode.group ByteMode.idx RC11.rs20 .any) =
      false := by
  decide +kernel

end Checks

/-- **The run's log has no race of either kind**: the globals and the thread id are written
before the spawn or touched by `main` alone, and the rest is atomic, of one extent. -/
theorem taRun_raceFree : (graphL taRun).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check taRun_wfB taRun_racy

/-- Coherence-only with every source joint accepts the run's graph, decided. -/
theorem taRun_cgC : cgC (Coh.catJ ByteMode.group ByteMode.idx RC11.rs20 .any) taRun = true := by
  decide +kernel

/-- The run's log does not tear in coherence, decided. -/
theorem taRun_noTear : noTearCL taRun = true := by decide +kernel

/-- No update of the run's log that reads no write has a coherence predecessor, decided. -/
theorem taRun_updFirst : updFirstL taRun = true := by decide +kernel

/-- **The default accepts the run's log**: race-free, so the rule is the model, which accepts the
`po ∪ rf` cycle through the two loads. -/
theorem taRun_default : bD.WCons taRun :=
  default_of_raceFree taRun_raceFree taRun_cgC taRun_noTear (updNoneOk_of_updFirstL taRun_updFirst)

/-- **The RC11 variant rejects it.** -/
theorem taRun_not_rc11 : ¬ bDR.WCons taRun := fun h => by
  refine not_wcons_rc11_of (not_cons_of_check taRun_wfB taRun_rcOk taRun_rcCons)
    ((llvmPoison_wcons_iff (sm := llvmDefaultRC11Model) (rs := RC11.rs20) (race := (llvmRaceRule RC11.rs20))
      (llvmModel_readsEvents (ix := llvmDefaultRC11Ix) LlvmTear.ntc_ne) ?_ ?_).mp
        (byteRuleW_wcons.mp h).1)
  · rw [graph_eq']; exact taRun_raceFree.raceFree
  · rw [graph_eq']; exact taRun_raceFree.apartFree

/-- **LLVM's safety judgement at the default reports the out-of-bounds store**
(`ReportsJ (Judge.ubAlways notWrite notAccess p po)`, `Module.SafeThreadsDefault`'s): the run, then
`main`'s faulting
move, which logs nothing, with the run's log consistent as a whole under the default. The
hypotheses are the run's evaluation, which the `#guard` above checks. -/
theorem ta_reportsTU
    {k k' : Cfg (StG (GMem pickTA)) (GSh) Event (TCtlG (GMem pickTA)) Ret}
    (h₁ : runN progTA poTA 15 (0, k₀TA) = .ret taRun (.inl (15, k)))
    (h₂ : move progTA poTA k .root = some (.ret [] (.error (.err (.ub taWhy)), k'))) :
    ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess progTA poTA) bD.wholeModel progTA poTA k₀TA := by
  have hr : Reach progTA poTA k₀TA taRun k := by
    simpa [StepResultSound] using runN_sound progTA poTA k₀TA 0 15 _ _ h₁
  refine ⟨_, .root, .err (.ub taWhy), rfl,
    ⟨_, .reach (.fault rfl hr.toLetterFirst.toKeep.ubAlways_of_keep (fun _ h => by cases h) h₂ (.inl rfl)),
      List.mem_singleton_self _⟩, ?_⟩
  show bD.WCons (taRun ++ [])
  rw [List.append_nil]
  exact taRun_default

end LLVM2Lean.Tests.IR.Concurrency.Bind.CohDefault
