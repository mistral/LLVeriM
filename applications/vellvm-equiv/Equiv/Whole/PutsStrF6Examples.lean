import Equiv.Whole.PutsStrF6
import Equiv.Ops.MemWrite
import Equiv.Bridge.MemExamples
import Equiv.Bridge.MemHeapLemmas

/-!
# Rule 6 for `PutsStrF6.GlobBytesNoArgv6` (`callPuts6`'s `hargv`)

`PutsArgv6 p F` is `GlobBytesNoArgv6` at every `Reach6` position, so the per-state predicate is what
the examples exercise.

* Checker `globBytesNoArgv?` over Vellvm's stored bytes and the global environment, with its
  soundness (`globBytesNoArgv?_sound`).
* **Instance** `globBytes_ok`: global `@g` points into allocation `5`, and a byte of allocation `5`
  holds fragment 0 of a pointer into allocation `3` (not `argv`'s). The predicate holds, and not
  vacuously: the byte is owned by a global's allocation and carries an id (the `example` after it).
* **Mutation** `not_globBytes_argv`: the same byte is a fragment of a pointer into allocation `1`
  (`argv`'s array, `ArgvAid`). The predicate fails, so `hargv` excludes exactly the shape
  `ArgvSealedF6.ArgvSealed`'s second and third conjuncts rule out.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.PutsStrF6Examples

open Equiv.Whole.PutsStrF6 Equiv.Sim.VInstr Equiv.Bridge
open Vellvm.Syntax.LLVMAst Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (initial_state)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- The checker of `GlobBytesNoArgv6`: every stored byte owned by an allocation that a global's
value points to carries no `argv` id (`1` or `2`). -/
def globBytesNoArgv? (st : FusedS) : Bool :=
  (Vellvm.Utils.IntMaps.IM.elements (Memory_stack_memory (state_memory_stack st.1))).all fun e =>
    match e.2.2 with
    | some aid =>
      !((Vellvm.Syntax.RawIdMaps.RM.elements (globals st)).any fun g =>
          (Equiv.Whole.RelF3.dvAids g.2).contains aid) ||
        (Equiv.Whole.GlueF4.mbAids e.2.1).all fun k => k != N.ofNat 1 && k != N.ofNat 2
    | none => true

theorem globBytesNoArgv?_sound {st : FusedS} (h : globBytesNoArgv? st = true) :
    GlobBytesNoArgv6 st := by
  intro a mb aid hr ⟨g, v, hg, hv⟩ k hk hA
  have hm : (a, (mb, some aid)) ∈
      Vellvm.Utils.IntMaps.IM.elements (Memory_stack_memory (state_memory_stack st.1)) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((Memory_stack_memory (state_memory_stack st.1)) :
        Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mpr hr
  have hgm : (g, v) ∈ Vellvm.Syntax.RawIdMaps.RM.elements (globals st) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((globals st) : Std.TreeMap Vellvm.Syntax.RawIdMaps.RM.key _
        Vellvm.Syntax.RawIdMaps.RM.cmp))).mpr hg
  have h1 := List.all_eq_true.1 h _ hm
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true,
    Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd (List.elem_iff.2 hv) (by simpa using h1 _ hgm)
  · rcases hA with rfl | rfl
    · exact (h1 _ hk).1 rfl
    · exact (h1 _ hk).2 rfl

/-- `@g`. -/
def gId : raw_id := Name (string.ofString "g")

/-- A state whose only stored byte, at address `8` and owned by allocation `5`, is `mb`; global
`@g` points to `(8, [5])`. -/
def stWith (mb : Vellvm.Semantics.MemoryBytes.memory_byte) : FusedS :=
  (Equiv.Ops.VState.setMem initial_state
      (set_byte_raw_mem (Memory_stack_memory (state_memory_stack initial_state)) (Z.ofInt 8)
        (mb, some (N.ofNat 5))),
    ((⟨Vellvm.Syntax.RawIdMaps.RM.empty, none, none⟩, []),
      Vellvm.Syntax.RawIdMaps.RM.add gId
        (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 5]))) Vellvm.Syntax.RawIdMaps.RM.empty))

/-- Fragment 0 of a pointer into allocation `aid`. -/
def frag (aid : Nat) : Vellvm.Semantics.MemoryBytes.memory_byte :=
  .BYTE_Pointer (Z.ofInt 4, some [N.ofNat aid]) (N.ofNat 0)

/-- **Instance**: a global's block holds a pointer byte into allocation `3`. -/
theorem globBytes_ok : GlobBytesNoArgv6 (stWith (frag 3)) :=
  globBytesNoArgv?_sound (by decide +kernel)

/-- Not vacuous: the stored byte is owned by `@g`'s allocation and carries id `3`. -/
example : (Vellvm.Utils.IntMaps.IM.elements
    (Memory_stack_memory (state_memory_stack (stWith (frag 3)).1))).map
      (fun e => e.2.2 == some (N.ofNat 5) && Equiv.Whole.GlueF4.mbAids e.2.1 == [N.ofNat 3]) =
    [true] := by decide +kernel

/-- **Mutation**: the same byte pointing into `argv`'s array (allocation `1`) breaks the
predicate. -/
theorem not_globBytes_argv : ¬ GlobBytesNoArgv6 (stWith (frag 1)) := by
  intro h
  refine h (Z.ofInt 8) (frag 1) (N.ofNat 5) ?_ ⟨gId, DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 5])), ?_, ?_⟩ (N.ofNat 1) ?_ (.inl rfl)
  · simp only [stWith, Equiv.Ops.VState.setMem, read_byte_raw_mem, set_byte_raw_mem,
      Equiv.Bridge.IM_find_add', ite_true]
  · exact Equiv.Ops.MainEntryF4.lookup_add_self gId _ _
  · decide +kernel
  · decide +kernel


end Equiv.Whole.PutsStrF6Examples
