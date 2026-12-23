import Equiv.Sim.NoFrag4CodeExamples

/-!
# Rule-6 instances of `InstrF4Mem.CodeFrag4`

`CodeFrag4` is `CodeOk4A`'s 12th conjunct: what an F4 code step records about fragment bytes, newly
mapped allocations and new pointer leaves, from which `RelF4Walk.noFrag4_ok4` rebuilds `InvF4`'s
`NoFrag4` conjunct (`NoFrag4Code.noFrag4_step`). On the real zero-oracle `mainSetupL` run of
`argc_f4.ll` (`NoFrag4CodeExamples.argcRunMeta`), `main`'s entry state `sL` and locals `lA`:

* instance `argc_codeFrag4_add`: `%y = add i32 0, 1` meets `CodeFrag4` (`CodeFrag4.add`, as
  `load_sim4A`/`op` steps supply it), and `noFrag4_ok4`'s route gives `NoFrag4` after it;
* mutation `argc_not_codeFrag4_copy`: copying `argv`'s pointer into `%p` does not meet `CodeFrag4`
  under `μ5` (which relates `argv`'s allocation to block 5, holding the fragment bytes): if it did,
  `noFrag4_step` would give `NoFrag4` after the copy, which `argc_not_noFrag4_copy` refutes. So the
  leaf clause is not vacuous: it is what keeps a non-`ex` local out of `argv`'s array. The fresh
  disjunct does not rescue it, because `μ5` already maps `argv`'s allocation;
* instance `argc_codeFrag4_fresh` (the 4th leaf disjunct, `malloc`'s shape): a new local `%h` holding
  a pointer into an allocation that `μ0` leaves unmapped and `μ9` maps onto block 7, which has no
  fragment byte, meets `CodeFrag4 μ0 μ9`, and `NoFrag4 μ9` holds after it;
* mutation `argc_not_codeFrag4_freshFrag`: the same fresh leaf, mapped by `μ5` onto `argv`'s block 5,
  fails `CodeFrag4 μ0 μ5`. So the fresh disjunct is guarded by the fresh-block clause.
-/

namespace Equiv.Sim.CodeFrag4Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Sim.InstrF4Mem Equiv.Sim.InstrF3 Equiv.Sim.NoFrag4Code
open Equiv.Sim.LocalsLive4Examples (mA o0 argv lA argc_noFrag4 μ5)
open Equiv.Sim.NoFrag4CodeExamples (argcRunMeta argc_hSt argc_not_noFrag4_copy y p)

set_option autoImplicit false
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `noFrag4_ok4`'s route at one state (`s0 = s`, so `hA` is the identity): `CodeFrag4` and the
stack premise give `NoFrag4` after the step. -/
theorem noFrag4_of_codeFrag4 {m : Module} {μ μ' : Equiv.Bridge.MemMap} {s s' : St}
    {ex : Option local_id} {l l' : local_env} (hN : NoFrag4 μ s ex l) (hle : μ.Le μ')
    (hg : s'.addrs.globals = s.addrs.globals)
    (hSt : ∀ b k, s'.mem.meta? b = some k → k.kind = .stack →
      ∀ o q j as, s'.mem.byteAt b o ≠ .frag q j as)
    (h : CodeFrag4 m μ μ' s s' ex l l') : NoFrag4 μ' s' ex l' := by
  refine noFrag4_step hN hle hg h.1 hSt h.2.1 ?_
  intro x v hx hex addr aid hp
  rcases h.2.2 x v hx hex addr aid hp with h1 | ⟨g, -, pl, base, -, hpl, hb⟩ | h3
  · exact .inl h1
  · exact .inr (.inl ⟨g, pl, base, hpl, hb⟩)
  · exact .inr (.inr h3)

/-- **Instance**: from the argc entry, `%y = add i32 0, 1` meets `CodeFrag4` (no pointer leaf), and
`NoFrag4` holds after it, under every map. -/
theorem argc_codeFrag4_add : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ∀ μ : Equiv.Bridge.MemMap,
      CodeFrag4 mA μ μ sL sL (some argv) lA
        (Maps.add y (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1))) lA) ∧
      NoFrag4 μ sL (some argv)
        (Maps.add y (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1))) lA) := by
  obtain ⟨pl, sL, hrun, hf, hk, -⟩ := argcRunMeta
  obtain ⟨sL', ⟨pl', hrun'⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun'
  cases hrun'
  have hC : ∀ μ : Equiv.Bridge.MemMap, CodeFrag4 mA μ μ sL sL (some argv) lA
      (Maps.add y (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1))) lA) :=
    fun _ => letI : Who := Who.main; CodeFrag4.add (fun _ _ _ h => by cases h)
  exact ⟨sL, ⟨pl, hrun⟩, fun μ => ⟨hC μ,
    noFrag4_of_codeFrag4 (hN μ) (Equiv.Bridge.MemMap.Le.refl μ) rfl (argc_hSt hf hk) (hC μ)⟩⟩

/-- **Mutation**: copying `argv`'s pointer (`(8, [1])`, block 5 under `μ5`) into `%p` does not meet
`CodeFrag4`'s leaf clause. -/
theorem argc_not_codeFrag4_copy : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ¬ CodeFrag4 mA μ5 μ5 sL sL (some argv) lA
      (Maps.add p (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) lA) := by
  obtain ⟨pl, sL, hrun, hf, hk, -⟩ := argcRunMeta
  obtain ⟨sL', ⟨pl', hrun'⟩, hN, hnot⟩ := argc_not_noFrag4_copy
  rw [hrun] at hrun'
  cases hrun'
  exact ⟨sL, ⟨pl, hrun⟩, fun h =>
    hnot (noFrag4_of_codeFrag4 hN (Equiv.Bridge.MemMap.Le.refl μ5) rfl (argc_hSt hf hk) h)⟩

/-- The empty map. -/
def μ0 : Equiv.Bridge.MemMap :=
  ⟨⟨fun _ => none⟩, fun _ => 0, fun _ _ => false, fun _ => false⟩

/-- `μ0` plus allocation 9 at block 7, a block that holds no fragment byte on the argc run. -/
def μ9 : Equiv.Bridge.MemMap :=
  ⟨⟨fun aid => if aid = N.ofNat 9 then some (7, 0) else none⟩, fun _ => 0, fun _ _ => false,
    fun _ => false⟩

def hh : local_id := .Name (string.ofString "h")

theorem μ0_le (μ : Equiv.Bridge.MemMap) (hp : μ.pad = μ0.pad) :
    μ0.Le μ :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), hp, fun a h => (by
    simp [Equiv.Bridge.VOnly, μ0] at h)⟩

/-- **Instance** (the fresh leaf disjunct): `%h` points into allocation 9, which `μ0` leaves unmapped
and `μ9` maps onto block 7 (no fragment byte). `CodeFrag4 μ0 μ9` holds, and so does `NoFrag4 μ9`
after the step. -/
theorem argc_codeFrag4_fresh : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    CodeFrag4 mA μ0 μ9 sL sL (some argv) lA
      (Maps.add hh (DVALUE_Base (DVALUE_Pointer (Z.ofInt 0, some [N.ofNat 9]))) lA) ∧
    NoFrag4 μ9 sL (some argv)
      (Maps.add hh (DVALUE_Base (DVALUE_Pointer (Z.ofInt 0, some [N.ofNat 9]))) lA) := by
  obtain ⟨pl, sL, hrun, hf, hk, -⟩ := argcRunMeta
  obtain ⟨sL', ⟨pl', hrun'⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun'
  cases hrun'
  have hC : CodeFrag4 mA μ0 μ9 sL sL (some argv) lA
      (Maps.add hh (DVALUE_Base (DVALUE_Pointer (Z.ofInt 0, some [N.ofNat 9]))) lA) := by
    refine ⟨fun _ _ _ _ _ h => h, ?_, ?_⟩
    · intro aid e _ he o q j as hb
      have h7 := Equiv.Sim.LocalsLive4Examples.fragsIn_sound hf hb
      simp only [μ9] at he
      split at he
      · cases he; simp at h7
      · cases he
    · intro x v hx _ addr aid _
      exact .inr (.inr (.inr rfl))
  exact ⟨sL, ⟨pl, hrun⟩, hC,
    noFrag4_of_codeFrag4 (hN μ0) (μ0_le μ9 rfl) rfl (argc_hSt hf hk) hC⟩

/-- **Mutation**: the same fresh leaf, with `μ5` mapping it onto `argv`'s block 5 (fragment bytes),
fails `CodeFrag4 μ0 μ5`: the fresh-block clause rejects it. -/
theorem argc_not_codeFrag4_freshFrag : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ¬ CodeFrag4 mA μ0 μ5 sL sL (some argv) lA
      (Maps.add hh (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) lA) := by
  obtain ⟨pl, sL, hrun, -, -, hb⟩ := argcRunMeta
  refine ⟨sL, ⟨pl, hrun⟩, fun h => ?_⟩
  revert hb
  cases e : sL.mem.byteAt 5 0 with
  | frag q' j as =>
    intro _
    exact h.2.1 (N.ofNat 1) (5, 0) rfl (by simp [μ5]) 0 q' j as e
  | _ => simp

end Equiv.Sim.CodeFrag4Examples
