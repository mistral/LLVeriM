import Equiv.Sim.NoFrag4Code
import Equiv.Sim.LocalsLive4Examples
import Equiv.Ops.MemInvInitF4L
import LLVM2Lean.IR.CallKept.Local

/-!
# Rule-6 instances of `NoFrag4Code`

On the real zero-oracle `mainSetupL` run of `argc_f4.ll` (`LocalsLive4Examples.argcRun`): `main`'s
entry state `sL`, where every fragment byte is in block 5, `argv`'s array (a `global`-kind block),
and `main`'s entry locals `lA` binding `%argv` (`ex = some argv`).

* instance `argc_noFrag4_step`: `noFrag4_step`'s hypotheses all hold for a step from `sL` that binds
  `%y` to `i32 1` (`noFrag4_add`; `hSt` from block 5's record, kind `global`), so `NoFrag4` holds
  after it, under every map `μ`;
* instance `argc_noFrag4_gep`: `%q = getelementptr i8, ptr %r, i64 0` with `%r` an old non-`argv`
  local holding a pointer into an allocation the map does not relate (`noFrag4_gep`, `LeafOk.old`);
* mutation `argc_not_noFrag4_copy`: copying `argv`'s pointer into another local `%p` (`%p = %argv`,
  a step `hleaf` rejects: the leaf is no old non-`ex` local's, no global's, no stack block's) breaks
  `NoFrag4` under the map relating `argv`'s allocation to block 5, so `hleaf` is needed.

Coverage of the remaining lemmas, on the same run, entering `main`'s frame
(`sP`, `sL`'s memory with `pushFrame`; `Mem.Wf` from `wf_mainSetupL`):

* instance `argc_noFrag4_alloca`: `%a = alloca i32` (block 6), under `μA` (`μ5` plus `%a`'s
  allocation 2 ↦ block 6) (`noFrag4_alloca`, `LeafOk.stack`);
* instance `argc_noFrag4_store`: then `store i32 3, ptr %a` (`noFrag4_store`, `noFrag4_setMem`);
* instance `argc_leafOk_mono`: `%a`'s `LeafOk.stack` survives that store (`LeafOk.mono`);
* instance `argc_noFrag4_global`: `%gp = getelementptr i8, ptr @g, i64 0`, `@g` (block 1, the
  module's only global) related to Vellvm's allocation 3 at address 4096 by `μG` (`LeafOk.global`,
  through `noFrag4_gep`).
-/

namespace Equiv.Sim.NoFrag4CodeExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Sim.InstrF4Mem Equiv.Sim.InstrF3 Equiv.Sim.NoFrag4Code
open Equiv.Sim.LocalsLive4Examples (mA o0 fragsIn fragsIn_sound argv lA lA_lookup argc_noFrag4 μ5)

set_option autoImplicit false
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The argc run's entry state, with block 5's record: kind `global`, and every fragment byte in
block 5. -/
theorem argcRunMeta : ∃ pl sL,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    fragsIn sL.mem 5 = true ∧ (∃ k, sL.mem.meta? 5 = some k ∧ k.kind = .global) ∧
    (match sL.mem.byteAt 5 0 with | .frag .. => true | _ => false) = true := by
  have h : (match (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val p)], [], fa⟩, s) =>
        decide (v = 1) && decide (fa = {}) && fragsIn s.mem 5 &&
          (match s.mem.meta? 5 with | some k => decide (k.kind = .global) | none => false) &&
          (match s.mem.byteAt 5 0 with | .frag .. => true | _ => false)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v p fa s heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hf⟩, hk⟩, hb⟩ := h
    refine ⟨p, s, heq, hf, ?_, hb⟩
    revert hk
    cases s.mem.meta? 5 with
    | none => simp
    | some k => simp only [decide_eq_true_eq]; exact fun h => ⟨k, rfl, h⟩
  · cases h

/-- No stack block of the argc entry state holds a fragment byte (`noFrag4_step`'s `hSt`). -/
theorem argc_hSt {sL : St} (hf : fragsIn sL.mem 5 = true)
    (hk : ∃ k, sL.mem.meta? 5 = some k ∧ k.kind = .global) :
    ∀ b k, sL.mem.meta? b = some k → k.kind = .stack →
      ∀ o q j as, sL.mem.byteAt b o ≠ .frag q j as := by
  intro b k hb hs o q j as h
  have h5 := fragsIn_sound hf h
  subst h5
  obtain ⟨k', hk', hg⟩ := hk
  rw [hk'] at hb
  cases hb
  rw [hg] at hs
  cases hs

/-- `%y`, `%p`, `%q`, `%r`. -/
def y : local_id := .Name (string.ofString "y")
def p : local_id := .Name (string.ofString "p")
def q : local_id := .Name (string.ofString "q")
def r : local_id := .Name (string.ofString "r")

/-- **Instance** (`noFrag4_step` through `noFrag4_add`): from the argc entry, `%y = add i32 0, 1`
keeps `NoFrag4`, under every map. -/
theorem argc_noFrag4_step : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ∀ μ : Equiv.Bridge.MemMap, NoFrag4 μ sL (some argv) lA ∧
      NoFrag4 μ sL (some argv) (Maps.add y (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1))) lA) := by
  obtain ⟨pl, sL, hrun, hf, hk, -⟩ := argcRunMeta
  obtain ⟨sL', ⟨pl', hrun'⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun'
  cases hrun'
  refine ⟨sL, ⟨pl, hrun⟩, fun μ => ⟨hN μ, ?_⟩⟩
  exact noFrag4_add (hN μ) (argc_hSt hf hk) fun _ addr aid h => by cases h

/-- `%r` holds a pointer into Vellvm's allocation 7 (one the maps here do not relate), next to
`%argv`. -/
def lR : local_env :=
  Maps.add r (DVALUE_Base (DVALUE_Pointer (Z.ofInt 64, some [N.ofNat 7]))) lA

/-- `lR` binds `%r` (to its pointer) and `%argv` only. -/
theorem lR_lookup {x : local_id} {v : dvalue} (h : Maps.lookup x lR = some v) :
    (x = r ∧ v = DVALUE_Base (DVALUE_Pointer (Z.ofInt 64, some [N.ofNat 7]))) ∨ x = argv := by
  unfold lR at h
  rw [Equiv.Sim.RMLaw.lookup_add] at h
  split at h
  · rename_i h'; cases h; exact .inl ⟨h'.symm, rfl⟩
  · exact .inr (lA_lookup h)

/-- **Instance** (`noFrag4_gep` with `LeafOk.old`): from the argc entry with `%r` bound,
`%q = getelementptr i8, ptr %r, i64 0` keeps `NoFrag4` under `μ5` (which relates `argv`'s
allocation to block 5, the fragment block). The gep's value is any `eval_gep` result off `%r`. -/
theorem argc_noFrag4_gep : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    NoFrag4 μ5 sL (some argv) lR ∧
    ∀ (fl : gep_flags) (dt : dtyp) (vs : List dvalue) (v : dvalue),
      Vellvm.Semantics.Operations.Gep.eval_gep fl dt
        (Equiv.Ops.vptr (Z.ofInt 64, some [N.ofNat 7])) vs = .raise_ret v →
      NoFrag4 μ5 sL (some argv) (Maps.add q v lR) := by
  obtain ⟨pl, sL, hrun, hf, hk, -⟩ := argcRunMeta
  obtain ⟨sL', ⟨pl', hrun'⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun'
  cases hrun'
  have hNR : NoFrag4 μ5 sL (some argv) lR := by
    intro b o q' j as hb
    obtain ⟨hG, hL⟩ := hN μ5 b o q' j as hb
    refine ⟨hG, fun x v hx hex pp hp addr aid base hpp => ?_⟩
    rcases lR_lookup hx with ⟨rfl, rfl⟩ | rfl
    · subst hpp
      cases hp
      intro h
      have h7 : N.ofNat 7 ≠ N.ofNat 1 := by decide
      simp [μ5, h7] at h
    · exact absurd rfl hex
  refine ⟨sL, ⟨pl, hrun⟩, hNR, fun fl dt vs v hg => ?_⟩
  refine noFrag4_gep hNR (argc_hSt hf hk) hg fun aid haid => ?_
  cases haid
  refine LeafOk.old (y := r) (u := DVALUE_Base (DVALUE_Pointer (Z.ofInt 64, some [N.ofNat 7])))
    (a' := Z.ofInt 64) ?_ ?_ .base
  · unfold lR; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  · intro h
    have : r ≠ argv := by decide +kernel
    exact this (Option.some.inj h).symm

/-- **Mutation** (`hleaf` is needed): copying `argv`'s pointer into `%p` (a leaf of the excluded
`ex` local only: no old non-`ex` local's, no global's, no stack block's) breaks `NoFrag4` on the
argc run under `μ5`. -/
theorem argc_not_noFrag4_copy : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    NoFrag4 μ5 sL (some argv) lA ∧
    ¬ NoFrag4 μ5 sL (some argv)
      (Maps.add p (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) lA) := by
  obtain ⟨pl, sL, hrun, -, -, hb⟩ := argcRunMeta
  obtain ⟨sL', ⟨pl', hrun'⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun'
  cases hrun'
  refine ⟨sL, ⟨pl, hrun⟩, hN μ5, fun h => ?_⟩
  revert hb
  cases e : sL.mem.byteAt 5 0 with
  | frag q' j as =>
    intro _
    exact (h 5 0 q' j as e).2 p _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (by decide +kernel) _ .base
      (Z.ofInt 8) (N.ofNat 1) 0 rfl (by simp [μ5])
  | _ => simp

/-! ## `alloca`, `store`, `LeafOk.mono` and `LeafOk.global` -/

section N1
open LLVM2Lean.IR.CallKept

/-- `argvSetupL "todo"` keeps `Mem.Wf`: two `allocGlobal`s, each followed by an in-bounds write. -/
theorem wf_argvSetupL [Who] : KT (fun s => s.mem.Wf) (Equiv.Sim.L.argvSetupL "todo" : M Val)
    (fun _ s => s.mem.Wf) := by
  unfold Equiv.Sim.L.argvSetupL
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun str s => s.mem.Wf ∧ ∃ k, s.mem.meta? str.blk = some k ∧
      "todo".toUTF8.toList.length + 1 ≤ k.size) fun s hs str mm e => ?_).bind fun str => ?_
  · obtain ⟨s₀, h0, rfl⟩ := hs
    refine ⟨Mem.Wf.allocGlobal h0 e, ?_⟩
    unfold Mem.allocGlobal at e
    obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok e
    simp [Mem.meta?, StG.setMem]
  refine (KT.memWrite (Q := fun _ s => s.mem.Wf) fun s hs mm e => ?_).bind fun _ => ?_
  · obtain ⟨hw, k, hk, hsz⟩ := hs
    cases e
    exact hw.writeBytes hk (by simpa using hsz)
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c2 => ?_
  refine (KT.liftMem (Q := fun arr s => s.mem.Wf ∧ ∃ k, s.mem.meta? arr.blk = some k ∧
      16 ≤ k.size) fun s hs arr mm e => ?_).bind fun arr => ?_
  · obtain ⟨s₀, h0, rfl⟩ := hs
    refine ⟨Mem.Wf.allocGlobal h0 e, ?_⟩
    unfold Mem.allocGlobal at e
    obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok e
    simp [Mem.meta?, StG.setMem]
  refine (KT.memWrite (Q := fun _ s => s.mem.Wf) fun s hs mm e => ?_).bind fun _ => ?_
  · obtain ⟨hw, k, hk, hsz⟩ := hs
    cases e
    exact hw.writeBytes hk (by simp [length_encode]; omega)
  exact KT.pure _ fun _ h => h

/-- `main`'s set-up of `argc_f4.ll` keeps `Mem.Wf` (`wfK_initModule`, then `wf_argvSetupL`).
Duplicates `NoFrag4MemExamples.kt_mainSetupL_wf`. -/
theorem wf_mainSetupL : (letI : Who := Who.main; KT (fun s => s.mem.Wf)
    (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget) (fun _ s => s.mem.Wf)) := by
  letI : Who := Who.main
  unfold Equiv.Sim.L.mainSetupL
  refine (wfK_initModule mA).bind fun _ => ?_
  rw [bind_assoc]
  refine wf_argvSetupL.bind fun v => ?_
  rw [pure_bind]
  exact KT.pure _ fun _ h => h

/-- The argc run's entry state, with `@g` at block 1 (`s.addrs.globals[0]`), and, in `main`'s frame,
`alloca i32` (block 6) and `store i32 3` into it, both succeeding. -/
theorem argcRunAlloca : ∃ pl sL q m' m'',
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    sL.addrs.globals[0]? = some ⟨1, 0, []⟩ ∧
    sL.mem.pushFrame.alloca 4 4 false 0 = .ok (q, m') ∧ q.blk = 6 ∧
    m'.store (.int 32) (.val q) (.int 32 (.val 3)) 4 = .ok m'' := by
  have h : (match (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val p)], [], fa⟩, s) =>
        decide (v = 1) && decide (fa = {}) && decide (s.addrs.globals[0]? = some ⟨1, 0, []⟩) &&
          (match s.mem.pushFrame.alloca 4 4 false 0 with
            | .ok (q, m') => decide (q.blk = 6) &&
                (match m'.store (.int 32) (.val q) (.int 32 (.val 3)) 4 with
                  | .ok _ => true | .error _ => false)
            | .error _ => false)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v p fa s heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv, hfa⟩, hg⟩, ha⟩ := h
    subst hv; subst hfa
    revert ha
    cases e : s.mem.pushFrame.alloca 4 4 false 0 with
    | error => simp
    | ok r =>
      obtain ⟨q, m'⟩ := r
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨hq, h2⟩
      split at h2
      · rename_i m'' e2
        exact ⟨p, s, q, m', m'', heq, hg, e, hq, e2⟩
      · cases h2
  · cases h

/-- `main`'s frame on the argc entry state: `sL` with `pushFrame` (bytes and records unchanged). -/
def sP (sL : St) : St := sL.setMem sL.mem.pushFrame

/-- The argc entry facts `noFrag4_*` need, in `main`'s frame: `Mem.Wf`, `NoFrag4` under every map,
no fragment byte in a stack block, and the `alloca`/`store` of `argcRunAlloca`. -/
theorem argcFrame : ∃ sL q m' m'', (sP sL).mem.Wf ∧
    (∀ μ : Equiv.Bridge.MemMap, NoFrag4 μ (sP sL) (some argv) lA) ∧
    (∀ b k, (sP sL).mem.meta? b = some k → k.kind = .stack →
      ∀ o q j as, (sP sL).mem.byteAt b o ≠ .frag q j as) ∧
    sL.addrs.globals[0]? = some ⟨1, 0, []⟩ ∧
    (sP sL).mem.alloca 4 4 false 0 = .ok (q, m') ∧ q.blk = 6 ∧
    m'.store (.int 32) (.val q) (.int 32 (.val 3)) 4 = .ok m'' := by
  obtain ⟨pl, sL, hrun, hf, hk, -⟩ := argcRunMeta
  obtain ⟨pl', sL', q, m', m'', hrun', hg, ha, hq, hs⟩ := argcRunAlloca
  rw [hrun] at hrun'
  cases hrun'
  obtain ⟨sL'', ⟨pl'', hrun''⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun''
  cases hrun''
  have hw : sL.mem.Wf := by
    have := (wf_mainSetupL).run (o := o0) (s := St.init) Mem.Wf.empty
    rw [hrun] at this
    exact this
  exact ⟨sL, q, m', m'', hw.pushFrame, hN, argc_hSt hf hk, hg, ha, hq, hs⟩

/-- `%a`. -/
def xa : local_id := .Name (string.ofString "a")

/-- `μ5` plus `%a`'s allocation 2 ↦ block 6 (the `alloca`'s), at base 0. -/
def μA : Equiv.Bridge.MemMap :=
  ⟨⟨fun aid => if aid = N.ofNat 1 then some (5, 0) else if aid = N.ofNat 2 then some (6, 0)
    else none⟩, fun _ => 0, fun _ _ => false, fun _ => false⟩

theorem μ5_le_μA : μ5.Le μA :=
  ⟨fun aid e h => by
      by_cases h1 : aid = N.ofNat 1
      · subst h1; simpa [μ5, μA] using h
      · simp [μ5, h1] at h,
    fun _ _ _ => rfl, rfl, fun _ h => by simp [Equiv.Bridge.VOnly, μ5] at h⟩

/-- The only allocation `μA` adds to `μ5` is block 6's. -/
theorem μA_new : ∀ aid e, μ5.ι.blockOf aid = none → μA.ι.blockOf aid = some e → e.1 = 6 := by
  intro aid e h1 h2
  by_cases ha : aid = N.ofNat 1
  · subst ha; simp [μ5] at h1
  · by_cases hb : aid = N.ofNat 2
    · subst hb; simp only [μA, ha, ite_false] at h2; cases h2; rfl
    · simp [μA, ha, hb] at h2

theorem μA_2 : μA.ι.blockOf (N.ofNat 2) = some (6, 0) := by decide +kernel

/-- **Instance** (`noFrag4_alloca`, `LeafOk.stack`): in `main`'s frame of the argc run,
`%a = alloca i32` (block 6) binds `%a` to Vellvm's allocation 2, which `μA` relates to block 6, and
keeps `NoFrag4`. -/
theorem argc_noFrag4_alloca : ∃ sL q m', (sP sL).mem.alloca 4 4 false 0 = .ok (q, m') ∧
    NoFrag4 μ5 (sP sL) (some argv) lA ∧
    NoFrag4 μA ((sP sL).setMem m') (some argv)
      (Maps.add xa (DVALUE_Base (DVALUE_Pointer (Z.ofInt 0, some [N.ofNat 2]))) lA) := by
  obtain ⟨sL, q, m', -, hw, hN, hSt, -, ha, hq, -⟩ := argcFrame
  refine ⟨sL, q, m', ha, hN μ5, ?_⟩
  exact noFrag4_alloca (hN μ5) μ5_le_μA hw hSt ha (fun aid e h1 h2 => by
    rw [hq]; exact μA_new aid e h1 h2) (by rw [hq]; exact μA_2)

/-- **Instance** (`noFrag4_store`, through `noFrag4_setMem`): then `store i32 3, ptr %a` keeps
`NoFrag4`. -/
theorem argc_noFrag4_store : ∃ sL q m' m'',
    (sP sL).mem.alloca 4 4 false 0 = .ok (q, m') ∧
    m'.store (.int 32) (.val q) (.int 32 (.val 3)) 4 = .ok m'' ∧
    NoFrag4 μA (((sP sL).setMem m').setMem m'') (some argv)
      (Maps.add xa (DVALUE_Base (DVALUE_Pointer (Z.ofInt 0, some [N.ofNat 2]))) lA) := by
  obtain ⟨sL, q, m', m'', hw, hN, hSt, -, ha, hq, hs⟩ := argcFrame
  refine ⟨sL, q, m', m'', ha, hs, ?_⟩
  have hA := noFrag4_alloca (x := xa) (a := Z.ofInt 0) (hN μ5) μ5_le_μA hw hSt ha
    (fun aid e h1 h2 => by rw [hq]; exact μA_new aid e h1 h2) (by rw [hq]; exact μA_2)
  exact noFrag4_store (s := (sP sL).setMem m') hA (Equiv.Bridge.TyRel.int 32) (by decide) hs

/-- **Instance** (`LeafOk.mono`): `%a`'s leaf is `LeafOk` (`.stack`, block 6) after the `alloca`,
and still after the `store` (which keeps every block's record). -/
theorem argc_leafOk_mono : ∃ sL q m' m'',
    (sP sL).mem.alloca 4 4 false 0 = .ok (q, m') ∧
    m'.store (.int 32) (.val q) (.int 32 (.val 3)) 4 = .ok m'' ∧
    LeafOk μ5 μA (sP sL) ((sP sL).setMem m') (some argv) lA (N.ofNat 2) ∧
    LeafOk μ5 μA (sP sL) (((sP sL).setMem m').setMem m'') (some argv) lA (N.ofNat 2) := by
  obtain ⟨sL, q, m', m'', -, -, -, -, ha, hq, hs⟩ := argcFrame
  obtain ⟨-, -, k, hk, -, -, hks, -⟩ := LLVMKit.MemOps.alloca_new ha
  have h1 : LeafOk μ5 μA (sP sL) ((sP sL).setMem m') (some argv) lA (N.ofNat 2) :=
    LeafOk.stack (b0 := q.blk) (by rw [hq]; exact μA_2) (by simpa [StG.setMem] using hk) hks
  refine ⟨sL, q, m', m'', ha, hs, h1, h1.mono (fun _ _ h => h) (fun _ _ h => h) ?_⟩
  intro b k' hb _
  obtain ⟨q', k'', -, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hs
  simpa [StG.setMem] using hb

/-- `μ5` plus `@g`'s allocation 3 ↦ block 1 at base 4096. The Vellvm side of `@g` (allocation 3 at
address 4096) is a chosen witness, not read off a Vellvm run: `LeafOk.global` only needs some map
relating a global's allocation to its LLVM2Lean block. -/
def μG : Equiv.Bridge.MemMap :=
  ⟨⟨fun aid => if aid = N.ofNat 1 then some (5, 0) else if aid = N.ofNat 3 then some (1, Z.ofInt 4096)
    else none⟩, fun _ => 0, fun _ _ => false, fun _ => false⟩

/-- `@g`'s Vellvm pointer `(4096, some [3])` is related by `μG` to LLVM2Lean's `@g`, block 1 at
offset 0. -/
theorem μG_g : Equiv.Bridge.PtrRel μG.ι (Z.ofInt 4096, some [N.ofNat 3]) (.val ⟨1, 0, []⟩) := by
  have h := Equiv.Bridge.PtrRel.alloc (ι := μG.ι) (Z.ofInt 4096) (N.ofNat 3) 1 (Z.ofInt 4096)
    (by decide +kernel)
  have e : (⟨1, BitVec.ofInt 64 ((Z.ofInt 4096).toInt - (Z.ofInt 4096).toInt), []⟩ : Ptr) =
      ⟨1, 0, []⟩ := by decide
  rw [e] at h
  exact h

/-- **Instance** (`LeafOk.global`, through `noFrag4_gep`): on the argc run,
`%gp = getelementptr i8, ptr @g, i64 0` (any `eval_gep` result off `@g`'s pointer) keeps `NoFrag4`
under `μG`, which relates `@g`'s allocation to its block. -/
theorem argc_noFrag4_global : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    sL.addrs.globals[0]? = some ⟨1, 0, []⟩ ∧
    ∀ (fl : gep_flags) (dt : dtyp) (vs : List dvalue) (v : dvalue),
      Vellvm.Semantics.Operations.Gep.eval_gep fl dt
        (Equiv.Ops.vptr (Z.ofInt 4096, some [N.ofNat 3])) vs = .raise_ret v →
      NoFrag4 μG sL (some argv) (Maps.add q v lA) := by
  obtain ⟨pl, sL, hrun, hf, hk, -⟩ := argcRunMeta
  obtain ⟨pl', sL', -, -, -, hrun', hg, -⟩ := argcRunAlloca
  rw [hrun] at hrun'
  cases hrun'
  obtain ⟨sL'', ⟨pl'', hrun''⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun''
  cases hrun''
  refine ⟨sL, ⟨pl, hrun⟩, hg, fun fl dt vs v hgep => ?_⟩
  refine noFrag4_gep (hN μG) (argc_hSt hf hk) hgep fun aid haid => ?_
  cases haid
  exact LeafOk.global (Equiv.Bridge.MemMap.Le.refl _) hg μG_g

end N1

end Equiv.Sim.NoFrag4CodeExamples
