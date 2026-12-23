import FVM.Libraries.OS.Answer

/-!
# The start state the process begins with

The OS state starts empty (`StG.os := .init {}`), and the start, the descriptors the process starts
with and its ids, is the environment's answer to the question `Ask.start`, drawn at the first OS
entry and installed once (`FVM.OS.State.start`, `Sys.ensureStarted`). So the reference run
(`IR.run`, `IR.runProgram`) covers every start without a parameter of its own, and a claim about a
run holds at every start. This module gives the answer as the instance draws it (`Sys.startOf`): a
pure function of the environment's numbers, which the draw reads and which the interpreter's
`--os-config` gives.

* **R8, the start's descriptors.** The process starts with descriptors 0, 1 and 2 open and no
  other, each on a description of its own whose target is the outside stream of the same number
  (`FVM.OS.Target.stream`), with no offset, so that `Event.out k` and `Event.inp k` name the stream
  that start descriptor `k` reaches. Natively a process inherits every descriptor its parent left
  open, and descriptors may share a description (a terminal's three usually do), so this row
  removes behaviours: an assumption, until the start link answers the whole table.
* **What the answers choose.** Each descriptor's access mode (zero answers give read for 0 and
  write for 1 and 2), the process and parent ids (zero answers give process 1 and parent 0), the
  working directory, the file-mode creation mask and the credentials.
-/

namespace LLVM2Lean.IR

open FVM

namespace Sys

/-- **The access mode of start descriptor `k`**, from answer `c`: by `c mod 3`, the usual one
(read for descriptor 0, write for the others), read and write, or the other one. -/
def startMode (k c : Nat) : OS.AccessMode :=
  match c % 3 with
  | 0 => if k = 0 then .read else .write
  | 1 => .readWrite
  | _ => if k = 0 then .write else .read

/-- The numbers the start reads past its first, `c` (`startOf`): two more modes, the two ids, the
working directory, the mask and eight credential ids. -/
def startNeed : Nat := 14

/-- **The start, from the answers `c :: ns`** (R8): descriptors 0, 1 and 2 on outside streams 0,
1 and 2 with the modes `startMode` reads from `c`, `ns[0]` and `ns[1]`; process id `ns[2] + 1`
(a process id is positive), parent id `ns[3]`, working directory `ns[4]`, mask `ns[5] mod 512`,
and the ids `ns[6]` to `ns[13]` as the real, effective, saved and file-system user ids, then group
ids, with no supplementary group. A missing number reads as zero. -/
def startOf (c : Nat) (ns : List Nat) : OS.Start :=
  let at_ (i : Nat) := ns.getD i 0
  { descriptors := [0, 1, 2].map fun k =>
      (k, { target := .stream k, mode := startMode k (if k = 0 then c else at_ (k - 1)) })
    pid := at_ 2 + 1
    ppid := at_ 3
    workingDirectory := at_ 4
    umask := at_ 5 % 512
    credentials :=
      { uid := at_ 6, euid := at_ 7, suid := at_ 8, fsuid := at_ 9,
        gid := at_ 10, egid := at_ 11, sgid := at_ 12, fsgid := at_ 13, groups := [] } }

/-- R8: the start's descriptors are 0, 1 and 2, whatever the answers. -/
theorem startOf_descriptors (c : Nat) (ns : List Nat) :
    (startOf c ns).descriptors.map (·.1) = [0, 1, 2] := rfl

/-- R8: start descriptor `k` reaches outside stream `k`, with no offset. -/
theorem startOf_targets (c : Nat) (ns : List Nat) :
    (startOf c ns).descriptors.map (fun e => (e.2.target, e.2.offset)) =
      [(.stream 0, none), (.stream 1, none), (.stream 2, none)] := rfl

/-- A process id the start gives is positive. -/
theorem startOf_pid_pos (c : Nat) (ns : List Nat) : 0 < (startOf c ns).pid :=
  Nat.succ_pos _

/-! ## A configured start -/

/-- The answer `startMode k` reads as mode `m` of start descriptor `k`. -/
def modeAnswer (k : Nat) : OS.AccessMode → Nat
  | .read => if k = 0 then 0 else 2
  | .write => if k = 0 then 2 else 0
  | .readWrite => 1

/-- `startMode` reads back the mode `modeAnswer` gives. -/
theorem startMode_modeAnswer (k : Nat) (m : OS.AccessMode) : startMode k (modeAnswer k m) = m := by
  cases m <;> by_cases h : k = 0 <;> simp [modeAnswer, startMode, h]

/-- **A start as the interpreter's `--os-config` gives it**: the three start descriptors' modes,
the process and parent ids, the working directory, the mask, and one user id and one group id for
all four of each. The defaults are the zero oracle's start. -/
structure StartConfig where
  /-- the modes of descriptors 0, 1 and 2 -/
  modes : OS.AccessMode × OS.AccessMode × OS.AccessMode := (.read, .write, .write)
  /-- the process id, positive -/
  pid : Nat := 1
  /-- the parent's process id -/
  ppid : Nat := 0
  /-- the working directory's id -/
  workingDirectory : Nat := 0
  /-- the file-mode creation mask, below `512` -/
  umask : Nat := 0
  /-- the user ids -/
  uid : Nat := 0
  /-- the group ids -/
  gid : Nat := 0
  deriving DecidableEq, Repr

/-- **The answers that draw the configured start** (`SemCfg.osStart`): the start `startOf` gives
from them is the configured one (`startOf_answers`), so a configured run starts as the reference
run does at some environment oracle. -/
def StartConfig.answers (g : StartConfig) : List Nat :=
  [modeAnswer 0 g.modes.1, modeAnswer 1 g.modes.2.1, modeAnswer 2 g.modes.2.2, g.pid - 1, g.ppid,
    g.workingDirectory, g.umask, g.uid, g.uid, g.uid, g.uid, g.gid, g.gid, g.gid, g.gid]

/-- **The configured start is drawn**: from its answers, `startOf` gives the configured modes and
ids (a positive process id, a mask below `512`). -/
theorem startOf_answers (g : StartConfig) (hp : 0 < g.pid) (hu : g.umask < 512) :
    let st := startOf (g.answers.headD 0) g.answers.tail
    st.descriptors.map (·.2.mode) = [g.modes.1, g.modes.2.1, g.modes.2.2] ∧ st.pid = g.pid ∧
      st.ppid = g.ppid ∧ st.workingDirectory = g.workingDirectory ∧ st.umask = g.umask ∧
      st.credentials.uid = g.uid ∧ st.credentials.gid = g.gid := by
  simp [StartConfig.answers, startOf, startMode_modeAnswer, Nat.mod_eq_of_lt hu] <;> omega

end Sys

end LLVM2Lean.IR
