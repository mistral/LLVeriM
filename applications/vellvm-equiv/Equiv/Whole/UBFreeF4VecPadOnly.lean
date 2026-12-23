import Equiv.Whole.UBFreeF4ConverseExactE

/-!
# `VecPadOnly` preservation cores

`VecPadOnly q V x` (`UBFreeF4AllocEndVecE`) says that a `V` aid occurs, in any frame's locals,
only as the whole value of a vecPad `alloca`'s result of that frame's own function, a pointer at the
logged base, and in no global. It reads only the log, the locals of each frame (with the frame's
`bmap`) and the globals, not memory. Its preservation is split like `Exact3V`'s:

* `vecPadOnly_frame`: a step keeps the globals and the log on `V`, and every new local binding that
  carries a `V` aid is an old binding of a frame with the same `bmap`;
* `vecPadOnly_alloca`: a vecPad `alloca %y` of a fresh aid binds `%y` to it and adds it to `V`; a
  non-vecPad `alloca` keeps `V` (the fresh aid is not in `V`).

The per-instruction leaves come from `AllocEndVecElem` (a vecPad `alloca`'s result is not mentioned
by any operand other than a `load`/`store` pointer, any φ or terminator), with the same leaf
lemmas as `localsInLogG_leaf4` (`opLeaves4`: an operation's aids come from the locals it mentions).
-/

namespace Equiv.Whole.UBFreeF4VecPadOnly

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (VPos ptrOf LogE)
open Equiv.Whole.UBFreeF4AllocEndVecE (VecPadOnly VecPadDef)

set_option autoImplicit false

/-- The frames of a position: each frame's block map and state, the top one first. -/
def frames (x : VPos) : List (rmap (block dtyp) × FusedS) :=
  (x.top.bmap, x.st) :: x.callers.map (fun c => (c.frm.bmap, c.st))

theorem vecPadOnly_iff {q : mcfg dtyp} {V : N → Prop} {x : VPos} :
    VecPadOnly q V x ↔ ∀ a, V a → ∃ le, x.log a = some le ∧
      (∀ fs ∈ frames x, ∀ y v, Maps.lookup y (locals fs.2) = some v → a ∈ RelF3.dvAids v →
        ptrOf v = some (le.base, a) ∧ VecPadDef q fs.1 y le.size) ∧
      (∀ g v, Maps.lookup g (globals x.st) = some v → a ∉ RelF3.dvAids v) := Iff.rfl

/-- **The frame core**: a step that keeps the globals and `V`'s log entries, and whose new
bindings carrying a `V` aid are old bindings of a frame with the same block map, keeps
`VecPadOnly`. This covers every step but `alloca`'s binding of a fresh aid: `load` (no pointer
result), `store` (locals kept), an operation, a call's entry, a jump's φs and a return's result,
none of which can read a vecPad `alloca`'s result under `AllocEndVecElem`. -/
theorem vecPadOnly_frame {q : mcfg dtyp} {V : N → Prop} {x x' : VPos}
    (hlog : ∀ a, V a → x'.log a = x.log a) (hgl : globals x'.st = globals x.st)
    (hfr : ∀ fs' ∈ frames x', ∀ y v, Maps.lookup y (locals fs'.2) = some v →
      ∀ a, V a → a ∈ RelF3.dvAids v →
      ∃ fs ∈ frames x, fs.1 = fs'.1 ∧ Maps.lookup y (locals fs.2) = some v)
    (h : VecPadOnly q V x) : VecPadOnly q V x' := by
  intro a ha
  obtain ⟨le, hl, hL, hG⟩ := h a ha
  refine ⟨le, by rw [hlog a ha]; exact hl, fun fs' hfs' y v hy hav => ?_, fun g v hg => ?_⟩
  · obtain ⟨fs, hfs, hb, hy0⟩ := hfr fs' hfs' y v hy a ha hav
    rw [← hb]; exact hL fs hfs y v hy0 hav
  · rw [hgl] at hg; exact hG g v hg

/-- **The `alloca` core**: `alloca %y` in the top frame binds `%y` to a pointer at `base` with a
fresh aid `aid` (in no `V`, no old local of any frame, no global), logged at `⟨base, S, _⟩`. The
callers and the globals are kept, and so is the log on `V`. `V` grows by `aid` exactly when the
`alloca` is a vecPad one of the top frame's function (`VecPadDef q x.top.bmap y S`, the form
`exactV_step_alloca` gives with `vecPadD t`). -/
theorem vecPadOnly_alloca {q : mcfg dtyp} {V : N → Prop} {x x' : VPos} (y : raw_id) (base : Z)
    (aid : N) (le : LogE) (P : Prop)
    (hP : P → VecPadDef q x.top.bmap y le.size)
    (hb : x'.top.bmap = x.top.bmap) (hc : x'.callers = x.callers)
    (hlog : ∀ a, V a → x'.log a = x.log a) (hla : x'.log aid = some le) (hbase : le.base = base)
    (hgl : globals x'.st = globals x.st)
    (hloc : ∀ z, Maps.lookup z (locals x'.st) =
      if z = y then some (DVALUE_Base (DVALUE_Pointer (base, some [aid])))
      else Maps.lookup z (locals x.st))
    (hfV : ¬ V aid)
    (hfL : ∀ fs ∈ frames x, ∀ z v, Maps.lookup z (locals fs.2) = some v → aid ∉ RelF3.dvAids v)
    (hfG : ∀ g v, Maps.lookup g (globals x.st) = some v → aid ∉ RelF3.dvAids v)
    (h : VecPadOnly q V x) : VecPadOnly q (fun a => V a ∨ (a = aid ∧ P)) x' := by
  intro a ha
  rcases ha with ha | ⟨rfl, hp⟩
  · obtain ⟨le0, hl, hL, hG⟩ := h a ha
    have hne : a ≠ aid := fun e => hfV (e ▸ ha)
    refine ⟨le0, by rw [hlog a ha]; exact hl, fun fs' hfs' z v hz hav => ?_, fun g v hg => ?_⟩
    · simp only [hc, List.mem_cons] at hfs'
      rcases hfs' with rfl | hfs'
      · simp only at hz
        rw [hloc z] at hz
        split at hz
        · cases hz
          simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at hav
          exact absurd hav hne
        · rw [hb]; exact hL _ (List.mem_cons_self ..) z v hz hav
      · exact hL fs' (List.mem_cons_of_mem _ hfs') z v hz hav
    · rw [hgl] at hg; exact hG g v hg
  · refine ⟨le, hla, fun fs' hfs' z v hz hav => ?_, fun g v hg => ?_⟩
    · simp only [hc, List.mem_cons] at hfs'
      rcases hfs' with rfl | hfs'
      · simp only at hz
        rw [hloc z] at hz
        split at hz
        · rename_i hzy
          cases hz; subst hzy
          refine ⟨?_, by rw [hb]; exact hP hp⟩
          simp [ptrOf, Equiv.Bridge.VPtr.aid?, hbase]
        · exact absurd hav (hfL _ (List.mem_cons_self ..) z v hz)
      · exact absurd hav (hfL fs' (List.mem_cons_of_mem _ hfs') z v hz)
    · rw [hgl] at hg; exact hfG g v hg

end Equiv.Whole.UBFreeF4VecPadOnly
