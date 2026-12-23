import FVM.Libraries.OS.Linux.Table

/-!
# Laws of the kernel's table

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

What every row of the tier-1 table keeps, proved once for the table (docs: operating system, "Laws
of the table"):

* **Each touch fits its word's class** (`Table.touchesOk`): every section of every call locks and
  stores only keyed words, and updates only drawn words (`Word.drawn`). So every run of a section
  touches its words as their classes ask (`Table.trace_fits`), with one update at most
  (`Spec.trace_update_le_one`). That fixing keyed words' stores by their versions then loses no
  execution of the kernel's code is the design's argument, not a theorem.
* **The transitions keep the versions** (`Table.step_versions`): a section's transition never
  writes a version, so the versions of a run grow by the runner's count of the section's writes
  alone (`State.version_bumpAll`), one per store and one per lock released.
* **Ids stay fresh** (`Table.step_next`, `Table.step_descriptions`): no tier-1 call makes an
  object, so no transition takes an id or gives a description an id it did not have; a description
  forgotten at its last reference never comes back under its id, and each kernel location belongs to
  one object's lifetime.
* **The extension is the instance's** (`Table.step_extension`): no transition changes it.
* **The rows are the modelled numbers** (`Table.numbers_rows`), and the answers each row admits are
  stated beside the row (`Random.admits`).
-/

namespace FVM.OS.Linux.Table

open FVM.OS.Linux

variable {X P : Type}

/-- The bodies of the operations on a description fit. -/
theorem body_touchesOk (op : DescriptorCall P) (d : Nat) :
    (DescriptorCall.body (X := X) op d).TouchesOk := by
  cases op with
  | read buf count => exact ReadWrite.read_touchesOk buf count d
  | write buf count => exact ReadWrite.write_touchesOk buf count d
  | lseek offset whence => exact Offset.lseek_touchesOk offset whence d
  | fstat buf => exact Metadata.fstat_touchesOk buf d

/-- Each phase's section fits. -/
theorem sectionOf_touchesOk (c : Call P) : (sectionOf (X := X) c).TouchesOk := by
  cases c with
  | descriptor c =>
    exact (Descriptor.sectionOf_touchesOk _ (fun op d => body_touchesOk op d) c).mapResult _
  | emptyPath fd path buf => exact (Metadata.emptyPath_touchesOk path).mapResult _
  | close c => exact (Close.sectionOf_touchesOk c).mapResult _
  | clock_gettime clock buf => exact Time.clock_gettime_touchesOk clock buf
  | getrandom buf len flags => exact Random.getrandom_touchesOk buf len flags
  | getpid => exact Process.getpid_touchesOk
  | getppid => exact Process.getppid_touchesOk
  | gettid => exact Process.gettid_touchesOk
  | exit status => exact Exit.exit_touchesOk status
  | exit_group status => exact Exit.exit_group_touchesOk status

/-- **Every touch of the tier-1 table fits its word's class**: locks and stores at keyed words,
updates at drawn words. -/
theorem touchesOk : (spec (X := X) (P := P)).TouchesOk :=
  Spec.TouchesOk.select sectionOf_touchesOk

/-- **Every run of a section of the table touches its words as their classes ask.** -/
theorem trace_fits (c : Call P) (ans : Answer) (seen : Seen) (s s₁ : State X) (vs : List Int) :
    ∀ t ∈ spec.trace c s vs (spec.step c ans seen s₁).2, Touch.fits t.2 t.1 = true :=
  Spec.trace_fits touchesOk c ans seen s s₁ vs

/-! ## The transitions keep the state's frame -/

/-- A clock's reading recorded keeps the state's frame. -/
@[simp] theorem record_keptFrom (s : State X) (c t : Nat) : (Time.record s c t).KeptFrom s := by
  unfold Time.record
  split <;> simp [State.KeptFrom, State.descriptionIds]

/-- The tactic of the frame proofs: unfold the section, split its cases, and close each with the
frame lemmas of the state's helpers, or by unfolding the frame when the transition updates a
field outside it. -/
local macro "frame_cases" : tactic => `(tactic| (
  repeat' split
  all_goals first
    | (simp [give]; done)
    | simp [give, State.KeptFrom, State.descriptionIds]))

/-- The bodies of the operations on a description keep the state's frame. -/
theorem body_keepsFrame (op : DescriptorCall P) (d : Nat) :
    (DescriptorCall.body (X := X) op d).KeepsFrame := by
  intro a ans seen s
  cases op <;>
    simp only [DescriptorCall.body, ReadWrite.read, ReadWrite.write, Offset.lseek, Offset.moveTo,
      Metadata.fstat] <;>
    frame_cases

/-- Each phase's section keeps the state's frame. -/
theorem sectionOf_keepsFrame (c : Call P) : (sectionOf (X := X) c).KeepsFrame := by
  cases c with
  | descriptor c =>
    exact (Descriptor.sectionOf_keepsFrame _ (fun op d => body_keepsFrame op d) c).mapResult _
  | emptyPath fd path buf =>
    exact Spec.KeepsFrame.mapResult (fun a ans seen s => by
      simp only [Metadata.emptyPath]; frame_cases) _
  | close c =>
    refine Spec.KeepsFrame.mapResult (fun a ans seen s => ?_) _
    cases c <;> simp only [Close.sectionOf, Close.table, Close.flush, Descriptor.put,
      Descriptor.release] <;> frame_cases
  | _ =>
    intro a ans seen s
    simp only [sectionOf, Time.clock_gettime, Random.getrandom, Process.getpid, Process.getppid,
      Process.gettid, Exit.exit, Exit.exit_group]
    frame_cases

/-- **The table's transitions keep the state's frame**: no transition writes a version, takes an
id or makes a description. -/
theorem keepsFrame : (spec (X := X) (P := P)).KeepsFrame :=
  Spec.KeepsFrame.select sectionOf_keepsFrame

/-- **The transitions keep the versions**: a run of a section grows the versions by the runner's
count of its writes alone (`State.version_bumpAll`). -/
theorem step_versions (c : Call P) (ans : Answer) (seen : Seen) (s : State X) :
    (spec.step c ans seen s).1.versions = s.versions :=
  (keepsFrame c ans seen s).1

/-- **No transition takes an id.** -/
theorem step_next (c : Call P) (ans : Answer) (seen : Seen) (s : State X) :
    (spec.step c ans seen s).1.next = s.next :=
  (keepsFrame c ans seen s).2.1

/-- **No transition changes the instance's extension.** -/
theorem step_extension (c : Call P) (ans : Answer) (seen : Seen) (s : State X) :
    (spec.step c ans seen s).1.extension = s.extension :=
  (keepsFrame c ans seen s).2.2.1

/-- **No transition makes a description**: the ids after are some of those before, in order, so
a description forgotten never comes back under its id. -/
theorem step_descriptions (c : Call P) (ans : Answer) (seen : Seen) (s : State X) :
    (spec.step c ans seen s).1.descriptionIds.Sublist s.descriptionIds :=
  (keepsFrame c ans seen s).2.2.2

end FVM.OS.Linux.Table
