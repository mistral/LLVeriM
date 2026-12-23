import Equiv.Sim.NoFrag4CodeExamples

/-!
# Rule-6 mutations of `NoFrag4Code`: `alloca`, `store`, `LeafOk.global`

Rule 6 asks for a mutation per clause. `NoFrag4CodeExamples` has the positive instances
for `noFrag4_alloca`, `noFrag4_store` and `LeafOk.global`, but its only mutation is
`argc_not_noFrag4_copy`. This file adds one mutation per clause, each next to a positive
instance built in the same state, so that the instance and the mutation differ only in the mutated
premise. Everything is on the real zero-oracle `mainSetupL` run of `argc_f4.ll`
(`LocalsLive4Examples.argcRun`): `main`'s entry state `sL`, whose fragment bytes all lie in block
5 (`argv`'s array), with `@g` at block 1 and `main`'s entry locals `lA` (`%argv` bound,
`ex = some argv`). `main`'s frame is pushed (`Mem.pushFrame`) before the `alloca`.

* `alloca`: `%a = alloca i64` makes block 6 (`argcStep`).
  * instance `argc_noFrag4_alloca`: under `μ6`, which maps `%a`'s allocation 2 to the new block 6.
  * mutation `argc_not_noFrag4_alloca_old`: `μ6bad` maps allocation 2 to block 5, an old block
    that holds fragments, and `NoFrag4` fails. So `hnew`/`hι` are needed.
* `store` into `%a`'s block 6.
  * instance `argc_noFrag4_store`: `store i32 1` (`i32` is `memTyD`) keeps `NoFrag4` under `μ6`.
  * mutation `argc_not_noFrag4_store_ptr`: `store ptr %argv` (`ptr` is not `memTyD`) writes a
    pointer fragment into block 6, which `%a` reaches, and `NoFrag4` fails. So `hd` is needed.
* `LeafOk.global`: `@g`'s Vellvm pointer `(16, some [3])`.
  * instance `argc_noFrag4_gep_global`: under `μg` (allocation 3 at `@g`'s block 1), every
    `eval_gep` result off it keeps `NoFrag4`.
  * mutation `argc_not_noFrag4_global_bad`: under `μgBad` (allocation 3 at block 5, no global's
    block) no global's pointer is related to it (`argc_not_globalRel_bad`), so `LeafOk.global`'s
    premise fails, and binding `%q` to it breaks `NoFrag4`.
-/

namespace Equiv.Sim.NoFrag4CodeExamples2

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Sim.InstrF4Mem Equiv.Sim.InstrF3 Equiv.Sim.NoFrag4Code
open Equiv.Sim.LocalsLive4Examples (mA o0 fragsIn fragsIn_sound argv lA lA_lookup argc_noFrag4 μ5)
open Equiv.Sim.NoFrag4CodeExamples (argcRunMeta argc_hSt q)

set_option autoImplicit false
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## `Mem.Wf` of the argc entry state -/

/-- The argc entry state is well formed (`noFrag4_alloca`'s `hw`), from `wf_mainSetupL`. -/
theorem wf_argcRun {pl : Ptr} {sL : St}
    (hrun : (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0
      St.init = .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    sL.mem.Wf := by
  have := (Equiv.Sim.NoFrag4CodeExamples.wf_mainSetupL).run (o := o0) (s := St.init) Mem.Wf.empty
  rw [hrun] at this
  exact this

/-! ## The concrete steps -/

/-- The argc run, then `main`'s frame, `%a = alloca i64` (block 6), and the two stores into it:
`store i32 1` succeeds, and `store ptr %argv` succeeds and leaves a pointer fragment at byte 0 of
block 6. `@g`'s pointer is `⟨1, 0, []⟩`. -/
theorem argcStep : ∃ pl sL qa m' m2 m3,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    sL.addrs.globals[0]? = some ⟨1, 0, []⟩ ∧
    sL.mem.pushFrame.alloca 8 8 false 0 = .ok (qa, m') ∧ qa.blk = 6 ∧
    m'.store (.int 32) (.val qa) (.int 32 (.val 1)) 4 = .ok m2 ∧
    m'.store (.ptr 0) (.val qa) (.ptr (.val pl)) 8 = .ok m3 ∧
    (match m3.byteAt 6 0 with | .frag .. => true | _ => false) = true := by
  have h : (match (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val p)], [], fa⟩, s) =>
        decide (v = 1) && decide (fa = {}) && decide (s.addrs.globals[0]? = some ⟨1, 0, []⟩) &&
          (match s.mem.pushFrame.alloca 8 8 false 0 with
          | .ok (qa, m') => decide (qa.blk = 6) &&
            (match m'.store (.int 32) (.val qa) (.int 32 (.val 1)) 4 with
              | .ok _ => true | .error _ => false) &&
            (match m'.store (.ptr 0) (.val qa) (.ptr (.val p)) 8 with
              | .ok m3 => (match m3.byteAt 6 0 with | .frag .. => true | _ => false)
              | .error _ => false)
          | .error _ => false)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v p fa s heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hg⟩, hA⟩ := h
    split at hA
    · rename_i qa m' hal
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
      obtain ⟨⟨hb, h2⟩, h3⟩ := hA
      split at h2
      · rename_i m2 hs2
        split at h3
        · rename_i m3 hs3
          exact ⟨p, s, qa, m', m2, m3, heq, hg, hal, hb, hs2, hs3, h3⟩
        · cases h3
      · cases h2
    · cases hA
  · cases h

/-! ## The maps -/

theorem n21 : ¬ N.ofNat 2 = N.ofNat 1 := by decide
theorem n31 : ¬ N.ofNat 3 = N.ofNat 1 := by decide

/-- A map with no sizes, padding or Vellvm-only allocations. -/
def mkMap (f : N → Option (BlockId × Z)) : Equiv.Bridge.MemMap :=
  ⟨⟨f⟩, fun _ => 0, fun _ _ => false, fun _ => false⟩

theorem mkMap_le {f g : N → Option (BlockId × Z)} (h : ∀ aid e, f aid = some e → g aid = some e) :
    (mkMap f).Le (mkMap g) :=
  ⟨h, fun _ _ _ => rfl, rfl, fun _ h => by simp [Equiv.Bridge.VOnly, mkMap] at h⟩

/-- `μ5` plus `%a`'s allocation 2 at the new block 6. -/
def μ6 : Equiv.Bridge.MemMap :=
  mkMap fun aid => if aid = N.ofNat 1 then some (5, 0) else
    if aid = N.ofNat 2 then some (6, 0) else none

/-- `μ5` plus allocation 2 at block 5 (an old block), the mutation of `hnew`/`hι`. -/
def μ6bad : Equiv.Bridge.MemMap :=
  mkMap fun aid => if aid = N.ofNat 1 then some (5, 0) else
    if aid = N.ofNat 2 then some (5, 0) else none

/-- `μ5` plus allocation 3 at `@g`'s block 1, base 16. -/
def μg : Equiv.Bridge.MemMap :=
  mkMap fun aid => if aid = N.ofNat 1 then some (5, 0) else
    if aid = N.ofNat 3 then some (1, Z.ofInt 16) else none

/-- `μ5` plus allocation 3 at block 5 (not a global's block). -/
def μgBad : Equiv.Bridge.MemMap :=
  mkMap fun aid => if aid = N.ofNat 1 then some (5, 0) else
    if aid = N.ofNat 3 then some (5, Z.ofInt 16) else none

theorem μ5_eq : μ5 = mkMap fun aid => if aid = N.ofNat 1 then some (5, 0) else none := rfl

theorem μ5_le_μ6 : μ5.Le μ6 := by
  rw [μ5_eq]; refine mkMap_le fun aid e h => ?_
  by_cases h1 : aid = N.ofNat 1 <;> simp_all

/-- `%a`. -/
def a : local_id := .Name (string.ofString "a")

/-- `%a`'s Vellvm pointer, allocation 2. -/
def aPtr : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 24, some [N.ofNat 2]))

/-- The entry state with `main`'s frame pushed. -/
def withFrame (s : St) : St := s.setMem s.mem.pushFrame

/-- `NoFrag4` and `hSt` survive pushing a frame (no block, byte or global changes). -/
theorem argc_frame {pl : Ptr} {sL : St}
    (hrun : (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0
      St.init = .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    (∀ μ, NoFrag4 μ (withFrame sL) (some argv) lA) ∧
    (∀ b k, (withFrame sL).mem.meta? b = some k → k.kind = .stack →
      ∀ o q j as, (withFrame sL).mem.byteAt b o ≠ .frag q j as) ∧ (withFrame sL).mem.Wf := by
  obtain ⟨pl', sL', hrun', hf, hk, -⟩ := argcRunMeta
  rw [hrun] at hrun'
  cases hrun'
  obtain ⟨sL'', ⟨pl'', hrun''⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun''
  cases hrun''
  exact ⟨fun μ => hN μ, argc_hSt hf hk, (wf_argcRun hrun).pushFrame⟩

/-! ## `alloca` -/

/-- **Instance** (`noFrag4_alloca`): from the argc entry with `main`'s frame, `%a = alloca i64`
(block 6) keeps `NoFrag4` under `μ6`, which maps `%a`'s allocation 2 onto the new block only. -/
theorem argc_noFrag4_alloca : ∃ sL qa m', (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    (withFrame sL).mem.alloca 8 8 false 0 = .ok (qa, m') ∧ qa.blk = 6 ∧
    NoFrag4 μ5 (withFrame sL) (some argv) lA ∧
    NoFrag4 μ6 ((withFrame sL).setMem m') (some argv) (Maps.add a aPtr lA) := by
  obtain ⟨pl, sL, qa, m', -, -, hrun, -, hal, hb, -⟩ := argcStep
  obtain ⟨hN, hSt, hw⟩ := argc_frame hrun
  refine ⟨sL, qa, m', ⟨pl, hrun⟩, hal, hb, hN μ5, ?_⟩
  refine noFrag4_alloca (hN μ5) μ5_le_μ6 hw hSt hal (fun aid e h1 h2 => ?_) (base := 0) ?_
  · rw [hb]
    simp only [μ5, μ6, mkMap] at h1 h2
    by_cases e1 : aid = N.ofNat 1
    · simp [e1] at h1
    · by_cases e2 : aid = N.ofNat 2
      · simp [e2, n21] at h2; subst h2; rfl
      · simp [e1, e2] at h2
  · rw [hb]; simp [μ6, mkMap, n21]

/-- **Mutation** (`hnew`/`hι` are needed): the same `alloca`, under `μ6bad`, which maps allocation
2 to the old block 5 (`argv`'s array, holding fragments) instead of the new block, breaks
`NoFrag4`. -/
theorem argc_not_noFrag4_alloca_old : ∃ sL qa m', (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    (withFrame sL).mem.alloca 8 8 false 0 = .ok (qa, m') ∧ μ5.Le μ6bad ∧
    NoFrag4 μ5 (withFrame sL) (some argv) lA ∧
    ¬ NoFrag4 μ6bad ((withFrame sL).setMem m') (some argv) (Maps.add a aPtr lA) := by
  obtain ⟨pl, sL, qa, m', -, -, hrun, -, hal, -, -⟩ := argcStep
  obtain ⟨pl', sL', hrun', -, -, hb⟩ := argcRunMeta
  rw [hrun] at hrun'
  cases hrun'
  obtain ⟨hN, -, -⟩ := argc_frame hrun
  have hle : μ5.Le μ6bad := by
    rw [μ5_eq]; refine mkMap_le fun aid e h => ?_
    by_cases h1 : aid = N.ofNat 1 <;> simp_all
  refine ⟨sL, qa, m', ⟨pl, hrun⟩, hal, hle, hN μ5, fun h => ?_⟩
  revert hb
  cases e : sL.mem.byteAt 5 0 with
  | frag q' j as =>
    intro _
    have e' : ((withFrame sL).setMem m').mem.byteAt 5 0 = .frag q' j as := by
      simp only [St.mem_setMem]
      rw [LLVMKit.MemOps.byteAt_alloca hal]
      exact e
    exact (h 5 0 q' j as e').2 a _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (by decide +kernel) _
      .base (Z.ofInt 24) (N.ofNat 2) 0 rfl (by simp [μ6bad, mkMap, n21])
  | _ => simp

/-! ## `store` -/

/-- **Instance** (`noFrag4_store`): after the `alloca`, `store i32 1, ptr %a` keeps `NoFrag4`
under `μ6` (`i32` is `memTyD`: the bytes are no fragment). -/
theorem argc_noFrag4_store : ∃ sL qa m' m2, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    (withFrame sL).mem.alloca 8 8 false 0 = .ok (qa, m') ∧
    m'.store (.int 32) (.val qa) (.int 32 (.val 1)) 4 = .ok m2 ∧
    NoFrag4 μ6 ((withFrame sL).setMem m') (some argv) (Maps.add a aPtr lA) ∧
    NoFrag4 μ6 (((withFrame sL).setMem m').setMem m2) (some argv) (Maps.add a aPtr lA) := by
  obtain ⟨sL, qa, m', ⟨pl, hrun⟩, hal, -, -, hN⟩ := argc_noFrag4_alloca
  obtain ⟨pl', sL', qa', m'', m2, -, hrun', -, hal', -, hs2, -⟩ := argcStep
  rw [hrun] at hrun'
  cases hrun'
  have hal2 : sL.mem.pushFrame.alloca 8 8 false 0 = .ok (qa, m') := hal
  rw [hal2] at hal'
  cases hal'
  refine ⟨sL, qa, m', m2, ⟨pl, hrun⟩, hal, hs2, hN, ?_⟩
  exact noFrag4_store (dt := .DTYPE_Base (.DTYPE_I 32)) hN (Equiv.Bridge.TyRel.int 32)
    (by decide) hs2

/-- **Mutation** (`hd` is needed): `store ptr %argv, ptr %a` (`ptr` is not `memTyD`) writes a
pointer fragment into block 6, which `%a` reaches under `μ6`: `NoFrag4` fails after it. -/
theorem argc_not_noFrag4_store_ptr : ∃ sL qa m' m3, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    m'.store (.ptr 0) (.val qa) (.ptr (.val pl)) 8 = .ok m3) ∧
    (withFrame sL).mem.alloca 8 8 false 0 = .ok (qa, m') ∧
    Equiv.Corr.memTyD (.DTYPE_Base .DTYPE_Pointer) = false ∧
    NoFrag4 μ6 ((withFrame sL).setMem m') (some argv) (Maps.add a aPtr lA) ∧
    ¬ NoFrag4 μ6 (((withFrame sL).setMem m').setMem m3) (some argv) (Maps.add a aPtr lA) := by
  obtain ⟨sL, qa, m', ⟨pl, hrun⟩, hal, -, -, hN⟩ := argc_noFrag4_alloca
  obtain ⟨pl', sL', qa', m'', -, m3, hrun', -, hal', -, -, hs3, hb⟩ := argcStep
  rw [hrun] at hrun'
  cases hrun'
  have hal2 : sL.mem.pushFrame.alloca 8 8 false 0 = .ok (qa, m') := hal
  rw [hal2] at hal'
  cases hal'
  refine ⟨sL, qa, m', m3, ⟨pl, hrun, hs3⟩, hal, by decide, hN, fun h => ?_⟩
  revert hb
  cases e : m3.byteAt 6 0 with
  | frag q' j as =>
    intro _
    exact (h 6 0 q' j as e).2 a _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (by decide +kernel) _
      .base (Z.ofInt 24) (N.ofNat 2) 0 rfl (by simp [μ6, mkMap, n21])
  | _ => simp

/-! ## `LeafOk.global` -/

/-- `@g`'s Vellvm pointer, allocation 3 at address 16. -/
def gPtr : Equiv.Bridge.VPtr := (Z.ofInt 16, some [N.ofNat 3])

/-- `μg` relates `gPtr` to `@g`'s LLVM2Lean pointer `⟨1, 0, []⟩`. -/
theorem gRel : Equiv.Bridge.PtrRel μg.ι gPtr (.val ⟨1, 0, []⟩) := by
  have h := Equiv.Bridge.PtrRel.alloc (ι := μg.ι) (Z.ofInt 16) (N.ofNat 3) 1 (Z.ofInt 16)
    (by simp [μg, mkMap, n31])
  have e : BitVec.ofInt 64 ((Z.ofInt 16).toInt - (Z.ofInt 16).toInt) = 0 := by simp
  rw [e] at h
  exact h

/-- **Instance** (`noFrag4_gep` with `LeafOk.global`): from the argc entry, every `eval_gep`
result off `@g`'s pointer, bound to `%q`, keeps `NoFrag4` under `μg`. -/
theorem argc_noFrag4_gep_global : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    sL.addrs.globals[0]? = some ⟨1, 0, []⟩ ∧
    NoFrag4 μg sL (some argv) lA ∧
    ∀ (fl : gep_flags) (dt : dtyp) (vs : List dvalue) (v : dvalue),
      Vellvm.Semantics.Operations.Gep.eval_gep fl dt (Equiv.Ops.vptr gPtr) vs = .raise_ret v →
      NoFrag4 μg sL (some argv) (Maps.add q v lA) := by
  obtain ⟨pl, sL, -, -, -, -, hrun, hg, -⟩ := argcStep
  obtain ⟨pl', sL', hrun', hf, hk, -⟩ := argcRunMeta
  rw [hrun] at hrun'
  cases hrun'
  obtain ⟨sL'', ⟨pl'', hrun''⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun''
  cases hrun''
  refine ⟨sL, ⟨pl, hrun⟩, hg, hN μg, fun fl dt vs v hgep => ?_⟩
  refine noFrag4_gep (hN μg) (argc_hSt hf hk) hgep fun aid haid => ?_
  cases haid
  exact LeafOk.global (Equiv.Bridge.MemMap.Le.refl μg) hg gRel

/-- No global's pointer is related to `gPtr` under `μgBad` (it maps allocation 3 to block 5,
and `@g`, the only global, is block 1): `LeafOk.global` does not apply. -/
theorem argc_not_globalRel_bad : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ¬ ∃ (g : Nat) (pg : Ptr), sL.addrs.globals[g]? = some pg ∧
      Equiv.Bridge.PtrRel μgBad.ι gPtr (.val pg) := by
  obtain ⟨pl, sL, hrun, -, hgl, -, -⟩ := Equiv.Sim.LocalsLive4Examples.argcRun
  refine ⟨sL, ⟨pl, hrun⟩, fun ⟨g, pg, hpg, hr⟩ => ?_⟩
  have hm : pg.blk ∈ sL.addrs.globals.toList.map Ptr.blk :=
    List.mem_map_of_mem (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hpg))
  rw [hgl] at hm
  cases hr with
  | alloc _ _ b base h =>
    simp [μgBad, mkMap, n31] at h
    obtain ⟨rfl, -⟩ := h
    simp at hm

/-- **Mutation** (`LeafOk.global`'s premise is needed): binding `%q` to `gPtr` under `μgBad`, where
allocation 3 is block 5 (holding fragments, no global's), breaks `NoFrag4`. -/
theorem argc_not_noFrag4_global_bad : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    NoFrag4 μgBad sL (some argv) lA ∧
    ¬ NoFrag4 μgBad sL (some argv) (Maps.add q (DVALUE_Base (DVALUE_Pointer gPtr)) lA) := by
  obtain ⟨pl, sL, hrun, -, -, hb⟩ := argcRunMeta
  obtain ⟨sL', ⟨pl', hrun'⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun'
  cases hrun'
  refine ⟨sL, ⟨pl, hrun⟩, hN μgBad, fun h => ?_⟩
  revert hb
  cases e : sL.mem.byteAt 5 0 with
  | frag q' j as =>
    intro _
    exact (h 5 0 q' j as e).2 q _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (by decide +kernel) _
      .base (Z.ofInt 16) (N.ofNat 3) (Z.ofInt 16) rfl (by simp [μgBad, mkMap, n31])
  | _ => simp

end Equiv.Sim.NoFrag4CodeExamples2
