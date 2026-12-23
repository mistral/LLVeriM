import Equiv.Whole.EntryF6PtrInit
import Equiv.Whole.EntryF6
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Whole.EntryF6LRetCore

/-!
# LLVM2Lean's set-up returns at F6

`EntryF6Ptr.LRet6Stmt`: at an `InF6` program and a module `CorrP` relates to it, `initModule`, and
`mainSetupL` at file `"todo"`, return. The F4 proof (`InitModuleNoOomF4.premises`) goes through
`ModF4` and `heval`; at F6 a pointer initialiser reads the address table, so neither applies.

* `premises6`: the size and alignment premises of the set-up (`hal`, `gsum + 44 ≤ B`) and its
  module shape (`kernels = []`, plain globals), from `InF6 p` and `CorrP p m` alone: `good6` at
  `memTyD6` types gives `LayoutMemTy.Good`, and the rest is `InitModuleNoOomF4.premises`' counting.
-/

namespace Equiv.Whole.EntryF6PtrLRet

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Ops.PlaceOk Equiv.Ops.InitModuleNoOom
open Equiv.Ops.MemInvInitF4 Equiv.Ops.InitModuleNoOomF4
open Equiv.Corr (CorrP lower)
open Equiv.Fragment (InF6)

/-- A global of a related F6 module: its LLVM2Lean type is `Good` at its Vellvm type. -/
theorem good_of_rel6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p) {g : global dtyp}
    {gl : Global} (hg : g ∈ (lower p).m_globals) (hr : Equiv.Corr.GlobalRel m g gl) :
    Equiv.Ops.LayoutMemTy.Good g.g_typ gl.ty := by
  obtain ⟨t, ht⟩ := Equiv.Whole.EntryF6PtrInit.good6 g.g_typ
    (Equiv.Whole.EntryF6PtrLow.globalOkD6 p hp g hg).2
  have : t = gl.ty := Equiv.Bridge.TyRel.unique (Equiv.Bridge.toTy?_eq_some_iff.mp ht.1) hr.2.1
  subst this; exact ht

/-- `globalsSmallD` at an F6 program (`EntryF6PtrLow.globalsSmall_of_F6`'s `hD`). -/
theorem globalsSmallD_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) :
    Equiv.Corr.globalsSmallD (lower p) = true := by
  have hp' := hp
  unfold InF6 Equiv.FragX.f6? Equiv.FragX.f6fr? Equiv.FragX.fxfr? at hp'
  simp only [Bool.and_eq_true] at hp'
  have hgs := hp'.2.1
  have hb := Equiv.Whole.EntryF6PtrLow.lowBoundD_lower6 p (fun g hg => by
    have := Equiv.Whole.EntryF6PtrLow.globalOk6_of_F6 hp g hg
    simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at this
    exact ⟨this.1.1.1.2, this.1.1.2⟩)
  unfold Equiv.FragX.globalsSmallX at hgs
  unfold Equiv.Corr.globalsSmallD
  rw [hb, Equiv.Corr.LowerF4.lower_globals']
  simpa [List.isEmpty_iff] using hgs

/-- **The set-up's premises at F6** (`InitModuleNoOomF4.premises` without `ModF4`/`heval`): no
kernel, plain globals, every global's block alignment within `B`, and the globals plus `"todo"`'s
`argv` (`44` bytes of slack) within `B`. -/
theorem premises6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p) (hc : CorrP p m) :
    m.kernels = [] ∧ (∀ g ∈ m.globals.toList, g.kind = .plain) ∧
    (∀ g ∈ m.globals.toList, g.blockAlign ≤ B) ∧ gsum m.globals.toList + 44 ≤ B := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  have hglob := hw.globals
  have hna := Equiv.Whole.EntryF6.noAlign_of_F6 hp
  have hs := globalsSmallD_of_F6 hp
  have hlen := forall2_length hglob
  have hlow : (lower p).m_globals ≠ [] → lowBound (lower p) < 2 ^ 21 := fun hne => by
    rw [← Equiv.Corr.lowBoundD_eq]; exact Equiv.Corr.globalsSmallD_bound hs hne
  have hgc : ∀ g ∈ (lower p).m_globals, (lower p).m_globals ≠ [] → gcost g + 21 ≤ lowBound (lower p) := fun g hg _ => by
    unfold lowBound
    have := gcost_le_sum hg
    omega
  have hG : ∀ g ∈ (lower p).m_globals, ∃ gl, Equiv.Corr.GlobalRel m g gl ∧
      Equiv.Ops.LayoutMemTy.Good g.g_typ gl.ty := fun g hg => by
    obtain ⟨gl, -, hr⟩ := forall2_exists_right hglob hg
    exact ⟨gl, hr, good_of_rel6 hp hg hr⟩
  have hsum := gsum_le hglob hG
  have twin : ∀ gl ∈ m.globals.toList, ∃ j g, (lower p).m_globals[j]? = some g ∧
      m.globals.toList[j]? = some gl ∧ Equiv.Corr.GlobalRel m g gl := fun gl hgl => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hgl
    have hlt : j < (lower p).m_globals.length := by
      have := (List.getElem?_eq_some_iff.1 hj).1; omega
    exact ⟨j, (lower p).m_globals[j], List.getElem?_eq_getElem hlt, hj,
      forall2_getElem? hglob (List.getElem?_eq_getElem hlt) hj⟩
  refine ⟨hw.kernels, fun gl hgl => ?_, fun gl hgl => ?_, ?_⟩
  · obtain ⟨j, g, -, -, hr⟩ := twin gl hgl
    exact hr.2.2.2.2.2.2.2.2.2.2.1
  · obtain ⟨j, g, hg, -, hr⟩ := twin gl hgl
    have hgm : g ∈ (lower p).m_globals := List.mem_of_getElem? hg
    have hgd := good_of_rel6 hp hgm hr
    obtain ⟨-, -, -, -, -, ⟨e, c, -, hci, -⟩, -, hal, -, -, -, -, hodr⟩ := hr
    rw [hna g hgm] at hal
    have hab : gl.ty.abiAlign ≤ gcost g := by
      rw [← hgd.2.1.2]; exact Nat.le_add_right _ _
    have hne : (lower p).m_globals ≠ [] := List.ne_nil_of_mem hgm
    have h1 := hlow hne
    have h2 := hgc g hgm hne
    have h3 := prefAlign_le gl.ty
    unfold Global.blockAlign Ty.globalAlign
    simp only [hal, hci, Option.isSome_some, hodr, Bool.not_false, Bool.and_true, ↓reduceIte]
    unfold Equiv.Ops.PlaceOk.B
    split <;> omega
  · by_cases hne : (lower p).m_globals = []
    · have : m.globals.toList = [] := by
        rw [← List.length_eq_zero_iff, ← hlen, hne]; rfl
      rw [this]; unfold Equiv.Ops.PlaceOk.B; simp [gsum]
    · have h1 := hlow hne
      have : 21 + ((lower p).m_globals.map gcost).sum ≤ lowBound (lower p) := by unfold lowBound; omega
      unfold Equiv.Ops.PlaceOk.B; omega

end Equiv.Whole.EntryF6PtrLRet

namespace Equiv.Whole.EntryF6PtrLRet

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Ops.PlaceOk Equiv.Ops.InitModuleNoOom
open Equiv.Corr (CorrP)
open Equiv.Fragment (InF6)

/-- `"todo"`'s `argv` takes `5 + 16` bytes. -/
theorem todo_len : ("todo".toUTF8.toList.length + 1) + 16 = 21 := by decide +kernel

/-- **`LRet6Stmt` from the heval-free set-up core**: `initModule` and `mainSetupL`
return at a related module once the alignment and size premises hold; `premises6` gives them. -/
theorem lret6_of
    (hI : ∀ {p : Equiv.Fragment.Prog} {m : Module}, InF6 p → CorrP p m →
      (∀ g ∈ m.globals.toList, g.blockAlign ≤ B) → gsum m.globals.toList ≤ B → ∀ o : Orc,
      ∃ s1 : St, (haveI : Who := Who.main
        (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)))
    (hS : ∀ {p : Equiv.Fragment.Prog} {m : Module}, InF6 p → CorrP p m → ∀ (f : FnId) (file : String),
      (∀ g ∈ m.globals.toList, g.blockAlign ≤ B) →
      gsum m.globals.toList + (file.toUTF8.toList.length + 1) + 16 ≤ B → ∀ o : Orc,
      ∃ (pl : Ptr) (s1 : St), (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1)) :
    Equiv.Whole.EntryF6Ptr.LRet6Stmt := by
  intro p m hp hc
  obtain ⟨-, -, hal, hB⟩ := premises6 hp hc
  refine ⟨fun o => hI hp hc hal (by omega) o, fun f o => hS hp hc f "todo" hal ?_ o⟩
  rw [Nat.add_assoc, todo_len]; omega

/-- **`LRet6Stmt`**: `lret6_of` at the set-up core's `EntryF6LRetCore.initModule_ret6` and
`EntryF6LRetCore.mainSetupL_ret6`. -/
theorem lret6 : Equiv.Whole.EntryF6Ptr.LRet6Stmt :=
  lret6_of EntryF6LRetCore.initModule_ret6 EntryF6LRetCore.mainSetupL_ret6

end Equiv.Whole.EntryF6PtrLRet
