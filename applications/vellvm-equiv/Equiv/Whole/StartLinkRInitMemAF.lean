import Equiv.Whole.StartLinkRel

/-!
# R-init's memory relation, address-free (option (4), part (vi))

The address-free restatement of `StartLinkRInit.memRen_initModule_stmt` and `memRen_enter_stmt`
for the address-free `MemRen` of
`StartLinkRen` (no `X`; field `«meta»`, `Option.Rel AddrRel`).

* **`MemPre c mU mL`**: the memory relation after both initialisations, before the start frame's
  push. It has `MemRen`'s block, byte and layout clauses with `Z = []` (`ren_zero`, `ren_mono`,
  `next`, `«meta»`, `bytes`, `keys`, `cover`, `extra_img`, `extra_alive`, `queues`, `joins`), both stacks
  empty (no frame, no stack byte, no `byval` copy), and the unlinked memory has `Cut.initU`
  blocks. Compared with the address-paired `MemPre`, it drops `X`, `meta_eq`/`meta_x` (now
  `«meta»`), `extra_disj`, `mark_le`, `hwm_le`, `markedU`/`markedL` and `x_size`. `Marked`/`Placed`
  are per-side facts and not part of the relation.
* **`MemInit c δ mU mL`**: `MemRen` with no exception cell, after the push, and `Cut.initU`
  unlinked blocks (the address-paired `MemInit` minus `Marked` and `x_size`).
* **(i) `memRen_initModule_stmt`**: `initModule m` against `initModule lm`, both from `St.init`
  and returning, give `MemPre (Cut.ofLink m lm)`. **Both oracles are arbitrary.** Under (4) the
  placements of the two sides are unrelated: the relation carries metadata only up to
  the address, and F4 initialisers are pure (`MemInvInitF4.heval_of`). The unlinked run at
  `o' = orcOf o (fun _ => none)` (`OrcRel`) and the linked one at
  `withStart (startOf m lm file) o` are instances. No `place_init_stmt`, `LibOk` or `file` premise
  is needed.
* **`memRen_enter_stmt`**: the start frame's push (`pushMem {}`, as
  `StartLinkPrologue.enteredSt`) turns `MemPre` into `MemInit` with `δ` the frame's cost.

**Status: statements only (`_stmt` defs), no proof, no sorry.**
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkRInitMemAF
set_option autoImplicit false

/-- The start frame's stack bytes: `δ` of `MemRen` at the call of `main` (`pushMem {}`). -/
def startδ (lm : Module) : Nat := ({} : SemCfg).cost.push (Start.startFn lm)

/-- **The memory relation at the end of the initialisation, after the start frame's push**
(the output of the frame push and input to the argument setup): the address-free `MemRen` with no exception cell, and
the unlinked memory has exactly the `Cut.initU` initialisation blocks. -/
def MemInit (c : Cut) (δ : Nat) (mU mL : Mem) : Prop :=
  MemRen c.ren δ c.extra [] mU mL ∧ mU.blocks.size = c.initU

/-- **The memory relation after both initialisations, before the start frame's push**
((i)'s conclusion): `MemRen`'s block, byte and layout clauses with `Z = []`, no frame, no stack
byte and no `byval` copy on either side, and the unlinked memory has exactly the `Cut.initU`
initialisation blocks. -/
structure MemPre (c : Cut) (mU mL : Mem) : Prop where
  ren_zero : c.ren 0 = 0
  ren_mono : ∀ a b, a < b → c.ren a < c.ren b
  next : c.ren mU.blocks.size = mL.blocks.size
  «meta» : ∀ b, Option.Rel AddrRel (mU.meta? b) (mL.meta? (c.ren b))
  bytes : ∀ b o, mL.byteAt (c.ren b) o = renByte c.ren (mU.byteAt b o)
  keys : ∀ b o, mL.contents.contains (c.ren b, o) = mU.contents.contains (b, o)
  cover : ∀ b', b' < mL.blocks.size → (∃ b, b < mU.blocks.size ∧ c.ren b = b') ∨ c.extra b'
  extra_img : ∀ b b', c.extra b' → c.ren b ≠ b'
  extra_alive : ∀ b', c.extra b' →
    ∃ k, mL.meta? b' = some k ∧ k.live = .alive ∧ ∀ f, k.kind ≠ .heap f
  stackU : mU.frames = [] ∧ mU.used = 0 ∧ mU.peak = 0 ∧ mU.copies = []
  stackL : mL.frames = [] ∧ mL.used = 0 ∧ mL.peak = 0 ∧ mL.copies = []
  queues : mL.queues = mU.queues
  joins : mL.joins = mU.joins
  sizeU : mU.blocks.size = c.initU

/-- **(i) The initialisations are related**: the unlinked `initModule m` and
the linked `initModule lm`, at any oracles, both from `St.init` and returning, give `MemPre`
between the two memories. -/
def memRen_initModule_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (oU oL : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m → Start.link m = .ok lm →
    ∀ (lU lL : List Event) (sU sL : St),
      (haveI : Who := Who.main; (initModule m : M Unit).run oU St.init) = .ret lU (.ok (), sU) →
      (haveI : Who := Who.main; (initModule lm : M Unit).run oL St.init) = .ret lL (.ok (), sL) →
      MemPre (Cut.ofLink m lm) sU.mem sL.mem

/-- **The start frame's push**: `MemPre` gives `MemInit` once the
linked side pushes the start function's frame (`pushMem {}`, as `StartLinkPrologue.enteredSt`),
with `δ` its cost. -/
def memRen_enter_stmt : Prop :=
  ∀ (c : Cut) (mU mL : Mem) (fs : FnId),
    MemPre c mU mL → MemInit c (({} : SemCfg).cost.push fs) mU (pushMem {} fs mL)

end Equiv.Whole.StartLinkRInitMemAF

namespace Equiv.Whole.StartLinkRInitMemAF
set_option autoImplicit false

/-! ## The start frame's push -/

theorem memRen_enter : memRen_enter_stmt := by
  intro c mU mL fs h
  obtain ⟨hfU, huU, hpU, hcU⟩ := h.stackU
  obtain ⟨hfL, huL, hpL, hcL⟩ := h.stackL
  have hmeta : ∀ b, (pushMem {} fs mL).meta? b = mL.meta? b := fun _ => rfl
  have hbyte : ∀ b o, (pushMem {} fs mL).byteAt b o = mL.byteAt b o := fun _ _ => rfl
  have hsize : (pushMem {} fs mL).blocks.size = mL.blocks.size := rfl
  have hframes : (pushMem {} fs mL).frames = [{ usedAt := 0 }] := by
    simp [pushMem, Mem.pushFrame, hfL, huL]
  refine ⟨{
    ren_zero := h.ren_zero
    ren_mono := h.ren_mono
    next := by rw [hsize]; exact h.next
    «meta» := fun b => by rw [hmeta]; exact h.meta b
    bytes := fun b o _ => by rw [hbyte]; exact h.bytes b o
    zcell := fun b o hz => by simp at hz
    keys := fun b o => h.keys b o
    cover := fun b' hb' => h.cover b' (by rw [← hsize]; exact hb')
    extra_img := h.extra_img
    extra_alive := fun b' he => by rw [hmeta]; exact h.extra_alive b' he
    extra_frame := fun fr hfr b' hb' => by
      rw [hframes] at hfr
      simp only [List.mem_singleton] at hfr
      subst hfr
      simp at hb'
    frames := ⟨{ usedAt := 0 }, rfl, rfl, by rw [hframes, hfU]; rfl⟩
    used := by simp [pushMem, huL, huU]
    peak := by simp [pushMem, huL, hpL, hpU]
    copies := by simp [pushMem, Mem.pushFrame, hcL, hcU]
    queues := h.queues
    joins := h.joins }, h.sizeU⟩

end Equiv.Whole.StartLinkRInitMemAF
