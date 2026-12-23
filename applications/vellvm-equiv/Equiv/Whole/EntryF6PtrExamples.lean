import Equiv.Whole.EntryF6Ptr
import Equiv.Ops.MemInvInitF4ModExamples
import Equiv.Whole.EntryF6Examples
import Equiv.Whole.EntryF6LSet

/-! # Rule-6 instance of `EntryF6Defs.ModF6`

`entry_f4_ptrinit.ll` (`@p = global ptr @g`) is `InF6` and `CorrP`, `ModF4` fails on it
(`MemInvInitF4ModExamples.not_modF4_PB`), and `ModF6` holds: `@p`'s clause is `OkF6` (an `@g`
atom at a `ptr` type). So `ModF6` is strictly weaker than `ModF4` exactly at a pointer global, and
the F6 entry statements of `EntryF6Ptr` are not vacuous there. `ModF4` implies `ModF6`
(`EntryF6Defs.modF6_of_modF4`), shown at `entry_f4_align.ll`.

Section `LSet` is the rule-6 instance of `EntryF6LSet.lQuiet6` / `allSane6` at the same program:
the real `initModule` and `mainSetupL m 0 "todo"` runs of `entry_f4_ptrinit.ll` at `Orc.zero`
(kernel-evaluated) return, their memories have 6 and 8 blocks, and byte 0 of block 2 (`@p`) is a
pointer fragment (`.frag`), the case `heval` cannot cover (`@p`'s initialiser `@g` reads the address
table). `lQuiet6`/`allSane6` give `Quiet`, `accessFree` and `AllSane` of exactly these states. -/

namespace Equiv.Whole.EntryF6PtrExamples

open Equiv.Whole.EntryF6Defs (ModF6 OkF6 memTyD6 modF6_of_modF4)
open Equiv.Ops.MemInvInitF4ModExamples

/-- Every global of `PB`, after lowering, has `OkF6`'s two Boolean parts. -/
theorem okF6_VB_bool : VB.m_globals.all (fun g =>
    (g.g_exp.all (Equiv.Corr.atomD5 (VB.m_globals.map (·.g_ident)))) && memTyD6 g.g_typ) = true := by
  decide +kernel

/-- **`ModF6` holds on the pointer-global probe** (where `ModF4` fails). -/
theorem modF6_PB : ModF6 (Equiv.Corr.lower PB) mB := by
  obtain ⟨⟨ws, hw⟩, -⟩ := corrP_PB
  refine ⟨hw.globals, fun g hg => .inr ?_, Equiv.Whole.EntryF6.nodup_of_F6 Equiv.Whole.EntryF6Examples.inF6_PB,
    hw.kernels⟩
  rw [lower_PB] at hg ⊢
  have h := List.all_eq_true.1 okF6_VB_bool g hg
  simp only [Bool.and_eq_true, Option.all_eq_true_iff_get] at h
  refine ⟨fun e he => ?_, h.2⟩
  have := h.1 (by simp [he]); simpa [he] using this

/-- `ModF6` is strictly weaker than `ModF4`: it holds where `ModF4` fails. -/
theorem modF6_PB_not_modF4 :
    ModF6 (Equiv.Corr.lower PB) mB ∧ ¬ Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower PB) mB :=
  ⟨modF6_PB, not_modF4_PB⟩

/-- `ModF4` gives `ModF6` (the pointer-free probe). -/
theorem modF6_PA : ModF6 (Equiv.Corr.lower PA) mA :=
  modF6_of_modF4 Equiv.Whole.EntryF6Examples.modF4_PA'

section LSet

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.BlockSane4Entry (AllSane)

/-- `entry_f4_ptrinit.ll`'s `initModule` run at the zero oracle returns. Its memory has 6 blocks,
and byte 0 of `@p`'s block 2 is a pointer fragment (`@p = global ptr @g`). -/
theorem initModule_PB : ∃ s1 : St,
    (letI : Who := Who.main; (initModule mB : M Unit)).run Orc.zero { mem := Mem.empty } =
      .ret [] (.ok (), s1) ∧ s1.mem.blocks.size = 6 ∧
    (match s1.mem.byteAt 2 0 with | .frag _ _ _ => true | _ => false) = true := by
  letI : Who := Who.main
  have h : (match (initModule mB : M Unit).run Orc.zero { mem := Mem.empty } with
      | .ret [] (.ok (), s) => decide (s.mem.blocks.size = 6) &&
          (match s.mem.byteAt 2 0 with | .frag _ _ _ => true | _ => false)
      | _ => false) = true := by
    decide +kernel
  split at h
  · rename_i s1 heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨s1, heq, h⟩
  · cases h

/-- `entry_f4_ptrinit.ll`'s `mainSetupL` run (`@main` at `0`, file `"todo"`) at the zero oracle
returns `argc = 1` and an `argv` pointer. Its memory has 8 blocks (the module's 6, then `argv`'s
string and array), and `@p`'s byte is still a fragment. -/
theorem mainSetupL_PB : ∃ (pl : Ptr) (s1 : St),
    (Equiv.Sim.L.mainSetupL mB 0 "todo" : M CallTarget).run Orc.zero St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
    s1.mem.blocks.size = 8 ∧
    (match s1.mem.byteAt 2 0 with | .frag _ _ _ => true | _ => false) = true := by
  have h : (match (Equiv.Sim.L.mainSetupL mB 0 "todo" : M CallTarget).run Orc.zero St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val _)], [], site⟩, s) =>
          decide (site = {}) && decide (s.mem.blocks.size = 8) &&
          (match s.mem.byteAt 2 0 with | .frag _ _ _ => true | _ => false)
      | _ => false) = true := by
    decide +kernel
  split at h
  · rename_i pl site s1 heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hn⟩, hf⟩ := h
    exact ⟨pl, s1, heq, hn, hf⟩
  · cases h

/-- **Instance of `lQuiet6` and `allSane6`** at `entry_f4_ptrinit.ll` (`InF6`, `CorrP`, not
`ModF4`): the real set-up states, whose memories hold a pointer fragment, are `Quiet`, take the
`accessFree` fast path and have every one of their 6 (resp. 8) blocks sane. -/
theorem lset_PB :
    (∃ s1 : St,
      (letI : Who := Who.main; (initModule mB : M Unit)).run Orc.zero { mem := Mem.empty } =
        .ret [] (.ok (), s1) ∧ s1.mem.blocks.size = 6 ∧
      (match s1.mem.byteAt 2 0 with | .frag _ _ _ => true | _ => false) = true ∧
      Equiv.Ops.MemInvInitF4.Quiet s1 ∧ s1.accessFree = true ∧ AllSane s1.mem) ∧
    (∃ (pl : Ptr) (s1 : St),
      (Equiv.Sim.L.mainSetupL mB 0 "todo" : M CallTarget).run Orc.zero St.init =
        .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
      s1.mem.blocks.size = 8 ∧
      (match s1.mem.byteAt 2 0 with | .frag _ _ _ => true | _ => false) = true ∧
      Equiv.Ops.MemInvInitF4.Quiet s1 ∧ s1.accessFree = true ∧ AllSane s1.mem) := by
  have hp := Equiv.Whole.EntryF6Examples.inF6_PB
  have hq := Equiv.Whole.EntryF6LSet.lQuiet6 PB mB hp corrP_PB
  have ha := Equiv.Whole.EntryF6LSet.allSane6 PB mB hp corrP_PB
  obtain ⟨s1, h1, hn1, hf1⟩ := initModule_PB
  obtain ⟨pl, s2, h2, hn2, hf2⟩ := mainSetupL_PB
  obtain ⟨hq1, hf1'⟩ := hq.1 _ _ h1
  obtain ⟨hq2, hf2'⟩ := hq.2 _ _ _ _ h2
  exact ⟨⟨s1, h1, hn1, hf1, hq1, hf1', ha.1 _ _ h1⟩,
    ⟨pl, s2, h2, hn2, hf2, hq2, hf2', ha.2 _ _ _ _ h2⟩⟩

end LSet

end Equiv.Whole.EntryF6PtrExamples
