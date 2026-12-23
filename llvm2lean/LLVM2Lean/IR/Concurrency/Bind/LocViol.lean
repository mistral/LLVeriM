import LLVM2Lean.IR.Concurrency.Bind.XThread

/-!
# GlobalOpt's localization across threads, judged on the graph

(docs: threads and GPU launches, "A global read across overlapping activations")

LangRef reads `norecurse` as "the function never occurs inside a cycle in the dynamic call graph"
(`LangRef c46feed:2520-2523`): two activations of a function at once on two threads close no cycle,
and the run is defined. LLVM 23.1.6 reads the attribute as "at most one activation at a time":
GlobalOpt turns a global whose one accessing function is `norecurse`, and whose every load follows a
store in that function, into a local of the function (`Transforms/IPO/GlobalOpt.cpp:1477-1489`,
`:1364-1427`), after inlining at `-O2` (`Passes/PassBuilderPipelines.cpp:1340-1341`), with
`norecurse` inferred (`Transforms/IPO/FunctionAttrs.cpp:2052-2071`, `:2321-2348`, `:2442-2488`). Two
activations on two threads then each read their own copy where the program reads the other's
store. The claim answers `unsupported` where a run can tell: this module's `LocViol`, beside the
clauses across threads (`Bind/XThread.lean`), excluded by `NoLocUnsup` (`Bind/Judge.lean`).

**The windows** (`Bind/Guess.lean` logs them): every activation of a defined function logs an entry
mark naming a window id, counted per thread, and the function (`fnWinEntryLoc`), and an exit mark
naming the id (`fnWinExitLoc`). Event `e` is **in window** `w` entered at `n` (`InWin`) when it is
on `n`'s thread, after `n` and before every exit of `w` in program order.

**Armed** (`ArmedFor`): the window's first access to byte `c` is a store of its thread (`.wr`, of
any ordering: `c76`'s accesses are `seq_cst`). A
read of `c` in an armed window is an **armed read** (`Armed`): the read GlobalOpt's local would
answer with the window's own last store (`OwnLast`). Updates neither arm nor are armed reads:
GlobalOpt does not localize a global with an `atomicrmw` or `cmpxchg` user
(`Transforms/Utils/GlobalStatus.cpp:183`), and InstCombine at 23.1.6 turns no update into a load or
a store (`Transforms/InstCombine/InstCombineAtomicRMW.cpp:104-156` rewrites only its operation or
operand).

**The violation** (`LocViol`): an armed read `r` of byte `c` in window `X` of `f`, and a store `x`
to `c` by another thread in a window of the same `f`, that `r` does not happen before and that
happens before none of `X`'s stores to `c` before `r`; or an armed atomic read whose bytes come from two
stores of its own thread (`LocMixed`, mixed sizes), which the argument below does not cover. Keyed on happens-before, not on the read's
source, so that a run that has it is one the judgement keeps whatever the model (no prefix of a
run, which the default's load buffering does not keep, is needed): the claim judges it over the
**localized runs** (`llvmWholeLoc`, `Bind/Judge.lean`), whose armed reads read their window's own
last store (`LocOwn`) and which the model accepts once those reads are left out (`llvmLocCut`,
each logged as a no-op fence, `cutAcc`).

**Kept globals** (`KeptBlk`): a global with a use on which `GlobalStatus` gives up, in code the
call graph and the control flow reach (`Module.locKept`, `IR/Syntax/LocKept.lean`), is never made
local (`Transforms/IPO/GlobalOpt.cpp:1657-1658`). The guessing heap logs its block's kept mark at
its allocation (`gKeptMark`, `keptLoc`). The judgement reads `LocViolK`, a `LocViol` whose read is
not of a kept block, and a localized run neither asks a kept block's armed read to read its own
store (`LocOwn`) nor leaves it out (`llvmLocCut`): its reads stay the memory's.

**Why it is sound** [an argument, not a theorem]: an execution of the `-O2` program, in which every
access of the localized global lies in windows of the one function holding it, gives a localized
run of the source (its armed reads the only change, left out by `llvmLocCut`). With no `LocViol` on it,
every store another thread makes to an armed read's byte happens before the window's stores or
after the read; so coherence (CoWR, CoRW, CoRR), the race rule (a racing store is such a store) and
`seq_cst` (coherence order chosen along the `psc` paths) all accept the armed reads reading their
own last store: the run is the source's. Assumed: the passes invent no store to a global on a path
where the thread made none. Excess: a store the source could not read either (a racing plain store,
read as poison), and a byte of a block that is no global's.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

variable {O : Type} (G : Graph ByteMode ByteLoc Byte O)

/-! ## Accesses and windows on a graph -/

/-- **A plain read of a content byte** (`.rd`, below the liveness bytes): the byte. -/
def rdByte (e : Eid) : Option ByteLoc :=
  match G.lab e with
  | some (.rd _ c _) => if c.2 < recBase then some c else none
  | _ => none

/-- **A store to a content byte** (`.wr`, not an update): the byte. -/
def wrByte (e : Eid) : Option ByteLoc :=
  match G.lab e with
  | some (.wr _ c _) => if c.2 < recBase then some c else none
  | _ => none

/-- **Event `e` is in window `w` entered at `n`**: on `n`'s thread, after `n` in program order, and
before every exit of `w` there (window ids are distinct on a thread, `GThread.nwin`). -/
def InWin (n : Eid) (w : Nat) (e : Eid) : Prop :=
  e.tid = n.tid ∧ n.idx < e.idx ∧
    ∀ x ∈ G.events, x.tid = n.tid → fnWinExitOf G x = some w → e.idx < x.idx

/-- **Window `w` entered at `n` is armed for byte `c`**: its first access to `c` is a store
(`.wr`) of its thread. -/
def ArmedFor (n : Eid) (w : Nat) (c : ByteLoc) : Prop :=
  ∃ e ∈ G.events, InWin G n w e ∧ wrByte G e = some c ∧
    ∀ e' ∈ G.events, InWin G n w e' → e'.idx < e.idx → (contentAcc G e').map (·.1) ≠ some c

/-- **Read `r` is armed in the window entered at `n`**: a plain read of a byte the window is armed
for, in the window. -/
def ArmedIn (n r : Eid) : Prop :=
  match fnWinEntryOf G n, rdByte G r with
  | some (w, _), some c => InWin G n w r ∧ ArmedFor G n w c
  | _, _ => False

/-- **Read `r` is armed**: in some window of a defined function armed for its byte. -/
def Armed (r : Eid) : Prop := ∃ n ∈ G.events, ArmedIn G n r

/-- **`wx` is the last store of `r`'s thread to `r`'s byte before `r`** (a `.wr` or an update). -/
def OwnLast (r wx : Eid) : Prop :=
  match rdByte G r with
  | some c => wx.tid = r.tid ∧ wx.idx < r.idx ∧ contentAcc G wx = some (c, true) ∧
      ∀ e ∈ G.events, e.tid = r.tid → wx.idx < e.idx → e.idx < r.idx → contentAcc G e ≠ some (c, true)
  | none => False

/-! ## The violation -/

/-- **Read `r`, armed in window `X` entered at `n`, and store `x`, in a window of the same function
entered at `n'` on another thread**, to `r`'s byte: `r` does not happen before `x`, and `x` happens
before none of `X`'s stores to the byte before `r`. -/
def LocPair (hb : Rel) (n n' r x : Eid) : Prop :=
  match fnWinEntryOf G n, fnWinEntryOf G n', rdByte G r with
  | some (w, f), some (w', f'), some c =>
    f' = f ∧ n'.tid ≠ n.tid ∧ InWin G n w r ∧ ArmedFor G n w c ∧ InWin G n' w' x ∧
      wrByte G x = some c ∧ ¬ hb r x ∧
      ∀ e ∈ G.events, InWin G n w e → e.idx < r.idx → contentAcc G e = some (c, true) → ¬ hb x e
  | _, _, _ => False

/-- **Event `e` is an atomic read** (`.rd` at a mode other than `.na`). -/
def atomicRd (e : Eid) : Prop :=
  match G.lab e with
  | some (.rd m _ _) => m.md ≠ .na
  | _ => False

/-- **Two bytes `r`, `r'` of one armed atomic read whose own last stores are two stores**
(`wx`, `wx'` in different groups): GlobalOpt's local answers each byte from its own store, which the
model's untorn atomic reads (`BTear.ntc`) may not accept of the global. -/
def MixedPair (r r' wx wx' : Eid) : Prop :=
  r.tid = r'.tid ∧ grpOfEv G r = grpOfEv G r' ∧ atomicRd G r ∧ Armed G r ∧ Armed G r' ∧
    OwnLast G r wx ∧ OwnLast G r' wx' ∧ grpOfEv G wx ≠ grpOfEv G wx'

/-- **An armed atomic read takes its bytes from two stores of its own thread** (`MixedPair`):
refused with the rest, since the argument below does not cover it. -/
def LocMixed : Prop :=
  ∃ r ∈ G.events, ∃ r' ∈ G.events, ∃ wx ∈ G.events, ∃ wx' ∈ G.events, MixedPair G r r' wx wx'

/-- **GlobalOpt's localization can tell on graph `G` under `hb`**: an armed read and another
thread's store to its byte in a window of the same function, neither ordered before the window's
stores nor after the read (`LocPair`); or an armed atomic read whose bytes come from two stores of
its own thread (`LocMixed`). -/
def LocViol (hb : Rel) : Prop :=
  (∃ n ∈ G.events, ∃ n' ∈ G.events, ∃ r ∈ G.events, ∃ x ∈ G.events, LocPair G hb n n' r x) ∨
    LocMixed G

/-- **Block `b` is kept**: the graph has its kept mark (`keptOf`, logged by `gKeptMark`), the block
of a global the module keeps (`Module.locKept`): GlobalOpt gives up on it
(`GlobalStatus::analyzeGlobal`) and never makes it local. -/
def KeptBlk (b : BlockId) : Prop := ∃ e ∈ G.events, keptOf G e = some b

/-- **Read `r`'s byte is in a kept block** (`KeptBlk`). -/
def KeptRd (r : Eid) : Prop :=
  match rdByte G r with
  | some c => KeptBlk G c.1
  | none => False

/-- **GlobalOpt's localization can tell on graph `G` under `hb`, of a global it may localize**:
`LocViol`, its read's byte in a block that is not kept (`KeptRd`). The judgement reads this form
(`llvmLocViol`, `Bind/Judge.lean`); it implies `LocViol` (`LocViolK.toLocViol`), so a proof of
`¬ LocViol` gives `¬ LocViolK`. -/
def LocViolK (hb : Rel) : Prop :=
  (∃ n ∈ G.events, ∃ n' ∈ G.events, ∃ r ∈ G.events, ∃ x ∈ G.events,
      LocPair G hb n n' r x ∧ ¬ KeptRd G r) ∨
    ∃ r ∈ G.events, ∃ r' ∈ G.events, ∃ wx ∈ G.events, ∃ wx' ∈ G.events,
      MixedPair G r r' wx wx' ∧ ¬ KeptRd G r

/-- **`LocViolK` implies `LocViol`**: the kept reads only drop violations. -/
theorem LocViolK.toLocViol {hb : Rel} (h : LocViolK G hb) : LocViol G hb := by
  rcases h with ⟨n, hn, n', hn', r, hr, x, hx, hp, -⟩ | ⟨r, hr, r', hr', wx, hwx, wx', hwx', hp, -⟩
  · exact .inl ⟨n, hn, n', hn', r, hr, x, hx, hp⟩
  · exact .inr ⟨r, hr, r', hr', wx, hwx, wx', hwx', hp⟩

/-- **The localized reading**: every armed read of a block that is not kept (`KeptRd`) reads the last
store of its thread to its byte, as GlobalOpt's local answers it. A kept global is not made local,
so its reads stay the memory's. -/
def LocOwn : Prop :=
  ∀ r ∈ G.events, Armed G r → ¬ KeptRd G r → ∃ wx ∈ G.events, OwnLast G r wx ∧ G.rf r = some wx

/-! ## The graph with the armed reads left out -/

/-- **The location of an armed read left out**: offset `11`, which no decoder reads. -/
def cutLoc : AccLoc := { blk := 0, off := 11, size := 0 }

/-- `Armed` is decidable. -/
instance decArmed (r : Eid) : Decidable (Armed G r) := by
  unfold Armed ArmedIn ArmedFor InWin
  have : ∀ n, Decidable (match fnWinEntryOf G n, rdByte G r with
      | some (w, _), some c => (r.tid = n.tid ∧ n.idx < r.idx ∧
          ∀ x ∈ G.events, x.tid = n.tid → fnWinExitOf G x = some w → r.idx < x.idx) ∧
        ∃ e ∈ G.events, (e.tid = n.tid ∧ n.idx < e.idx ∧
            ∀ x ∈ G.events, x.tid = n.tid → fnWinExitOf G x = some w → e.idx < x.idx) ∧
          wrByte G e = some c ∧
          ∀ e' ∈ G.events, (e'.tid = n.tid ∧ n.idx < e'.idx ∧
              ∀ x ∈ G.events, x.tid = n.tid → fnWinExitOf G x = some w → e'.idx < x.idx) →
            e'.idx < e.idx → (contentAcc G e').map (·.1) ≠ some c
      | _, _ => False) := fun n => by split <;> infer_instance
  infer_instance

/-- **`LocViol` is decidable** when `hb` is. -/
def decLocViol {hb : Rel} (hhb : ∀ a c, Decidable (hb a c)) : Decidable (LocViol G hb) := by
  have hw : ∀ n w e, Decidable (InWin G n w e) := fun _ _ _ => by unfold InWin; infer_instance
  have ha : ∀ n w c, Decidable (ArmedFor G n w c) := fun _ _ _ => by
    unfold ArmedFor; infer_instance
  have : ∀ n n' r x, Decidable (LocPair G hb n n' r x) := fun n n' r x => by
    unfold LocPair; split <;> infer_instance
  have hO : ∀ r wx, Decidable (OwnLast G r wx) := fun _ _ => by unfold OwnLast; split <;> infer_instance
  have hA : ∀ e, Decidable (atomicRd G e) := fun _ => by unfold atomicRd; split <;> infer_instance
  have : ∀ r r' wx wx', Decidable (MixedPair G r r' wx wx') := fun _ _ _ _ => by
    unfold MixedPair; infer_instance
  unfold LocViol LocMixed; infer_instance

/-- `KeptRd` is decidable. -/
instance decKeptRd (r : Eid) : Decidable (KeptRd G r) := by
  unfold KeptRd KeptBlk; split <;> infer_instance

/-- **`LocViolK` is decidable** when `hb` is. -/
def decLocViolK {hb : Rel} (hhb : ∀ a c, Decidable (hb a c)) : Decidable (LocViolK G hb) := by
  have hw : ∀ n w e, Decidable (InWin G n w e) := fun _ _ _ => by unfold InWin; infer_instance
  have ha : ∀ n w c, Decidable (ArmedFor G n w c) := fun _ _ _ => by
    unfold ArmedFor; infer_instance
  have : ∀ n n' r x, Decidable (LocPair G hb n n' r x) := fun n n' r x => by
    unfold LocPair; split <;> infer_instance
  have hO : ∀ r wx, Decidable (OwnLast G r wx) := fun _ _ => by unfold OwnLast; split <;> infer_instance
  have hA : ∀ e, Decidable (atomicRd G e) := fun _ => by unfold atomicRd; split <;> infer_instance
  have : ∀ r r' wx wx', Decidable (MixedPair G r r' wx wx') := fun _ _ _ _ => by
    unfold MixedPair; infer_instance
  unfold LocViolK; infer_instance

/-- **A logged access left out**: a read becomes a no-op `.na` fence at `cutLoc`, which orders
nothing and never races, as the marks are; its source and key dropped. -/
def cutAcc : BAcc → BAcc
  | .read _ _ a => .fence ({ a.1 with md := .na, acc := cutLoc }, none, none)
  | a => a

/-! ## Windows that never overlap -/

/-- **Two windows of the same defined function on two threads never overlap under `hb`**: the exit
of one happens before the entry of the other. -/
def WinsApart (hb : Rel) : Prop :=
  ∀ n ∈ G.events, ∀ n' ∈ G.events,
    match fnWinEntryOf G n, fnWinEntryOf G n' with
    | some (w, f), some (w', f') => f = f' → n.tid ≠ n'.tid →
        (∃ x ∈ G.events, x.tid = n.tid ∧ fnWinExitOf G x = some w ∧ hb x n') ∨
          ∃ x ∈ G.events, x.tid = n'.tid ∧ fnWinExitOf G x = some w' ∧ hb x n
    | _, _ => True

theorem rdByte_contentAcc {r : Eid} {c : ByteLoc} (h : rdByte G r = some c) :
    contentAcc G r = some (c, false) := by
  unfold rdByte at h; unfold contentAcc
  split at h
  · rename_i heq; rw [heq]; split at h <;> simp_all
  · cases h

theorem wrByte_contentAcc {e : Eid} {c : ByteLoc} (h : wrByte G e = some c) :
    contentAcc G e = some (c, true) := by
  unfold wrByte at h; unfold contentAcc
  split at h
  · rename_i heq; rw [heq]; split at h <;> simp_all
  · cases h

/-- **A graph whose windows of one function never overlap across threads, and with no armed atomic
read of mixed own stores (`LocMixed`), has no `LocViol`**, under a happens-before that contains
program order and is transitive: the store of the other window happens after the read, or before
the store that armed the read's window. A function whose
activations are never on two threads at once (one spawn of each start routine that reaches it,
none from the main thread) has none. -/
theorem not_locViol_of_winsApart {hb : Rel}
    (hpo : ∀ a ∈ G.events, ∀ c ∈ G.events, a.tid = c.tid → a.idx < c.idx → hb a c)
    (htr : ∀ a b c, hb a b → hb b c → hb a c) (hap : WinsApart G hb) (hmix : ¬ LocMixed G) :
    ¬ LocViol G hb := by
  rintro (⟨n, hn, n', hn', r, hr, x, hx, h⟩ | hm)
  case inr => exact hmix hm
  have ha := hap n hn n' hn'
  unfold LocPair at h
  rcases hw : fnWinEntryOf G n with _ | ⟨w, f⟩ <;> rcases hw' : fnWinEntryOf G n' with _ | ⟨w', f'⟩ <;>
    rcases hc : rdByte G r with _ | c <;> simp only [hw, hw', hc] at h ha
  obtain ⟨rfl, hne, hrX, ⟨e, he, heX, hec, hfa⟩, hxY, -, hrx, hfirst⟩ := h
  have hrc := rdByte_contentAcc G hc
  have hwe := wrByte_contentAcc G hec
  rcases ha rfl (Ne.symm hne) with ⟨y, hy, hyt, hyw, hyn'⟩ | ⟨y, hy, hyt, hyw, hyn⟩
  · -- `X` exits before `Y` enters: the read happens before the store.
    have h1 : hb r y := hpo r hr y hy (hrX.1.trans hyt.symm) (hrX.2.2 y hy hyt hyw)
    have h2 : hb n' x := hpo n' hn' x hx hxY.1.symm hxY.2.1
    exact hrx (htr _ _ _ (htr _ _ _ h1 hyn') h2)
  · -- `Y` exits before `X` enters: the store happens before the window's arming store.
    have h1 : hb x y := hpo x hx y hy (hxY.1.trans hyt.symm) (hxY.2.2 y hy hyt hyw)
    have h2 : hb n e := hpo n hn e he heX.1.symm heX.2.1
    have hle : e.idx < r.idx := by
      rcases Nat.lt_trichotomy e.idx r.idx with h | h | h
      · exact h
      · exfalso
        have : e = r := by
          cases e; cases r; simp only [Eid.mk.injEq]
          exact ⟨heX.1.trans hrX.1.symm, h⟩
        subst this
        rw [hrc] at hwe; simp at hwe
      · exact absurd (hfa r hr hrX h) (by simp [hrc])
    exact hfirst e he heX hle hwe (htr _ _ _ (htr _ _ _ h1 hyn) h2)

end LLVM2Lean.IR
