import Equiv.Whole.RelF6
import Equiv.Sim.CallF6

/-!
# A call's argument liveness at F6 (`ArgsLiveF6`)

CallDef6 part (b) (`.args`), the liveness half. `RelF4.ArgsLiveF4` is what the callee's entry
(`R_F4_callee_entry`, at F6 `R_F6_callee_entry`) asks of a call's arguments, and its stack disjunct
requires the block to be alive and owned by a frame. At F6 a caller's local may hold a dangling
stack pointer (`RelF6.LocalsLiveF6`), and passing it is legal, so `ArgsLiveF6` is `ArgsLiveF4` with
`LocalsLiveF6`'s stack disjunct: `k.live = .alive` and `∃ fr ∈ mem.frames, b ∈ fr.blks` are dropped.
Every other clause is `ArgsLiveF4`'s. `ArgsLiveF6.of_F4` shows it is weaker.

* `argLive6_of_src`: one argument's clause from its source (`CallF5.ArgSrc5`) and the caller's
  `RelF6.LiveF6` (`CallDefF5Aux.argLive5_of_src` at F6).
* `argsLive6_of_call`: `ArgsLiveF6` of `callArgs args dvs` from per-index facts, the form
  `CallF6.call_sim6` gives (`RelF3.callArgs_index`).

Consequence for part (a): the callee's entry at F6 must take `ArgsLiveF6`, not `ArgsLiveF4`.
Its proof maps the stack disjunct into the callee's `LocalsLiveF6`, which has the same disjunct.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (ValRel MemMap)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF4 (GlobalConstAid HeapAid ArgsLiveF4)
open Equiv.Whole.RelF3 (dvPtrs dvAids)
open Equiv.Whole.RelF6 (LiveF6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.CallArgsF6

/-- **One argument's liveness, F6**: `ArgsLiveF4`'s per-argument clause with `LocalsLiveF6`'s stack
disjunct (no `k.live = .alive`, no frame membership). -/
def ArgLiveF6 (μ : MemMap) (x : VPos) (mem : Mem) (dv : dvalue) (w : Val) : Prop :=
  (∀ p ∈ dvPtrs dv, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧ RelF3.valNoprov w = false ∧
  ∀ aid ∈ dvAids dv,
    (GlobalConstAid μ mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧
      k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
    (GlobalConstAid μ mem aid ∨ HeapAid μ x mem aid ∨
    ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧ ∀ o, μ.pad b o = false)

/-- **A call's pointer arguments, F6** (module docstring): `RelF4.ArgsLiveF4` with `LocalsLiveF6`'s
stack disjunct. -/
def ArgsLiveF6 (μ : MemMap) (x : VPos) (mem : Mem) (args : List (dtyp × dvalue)) (vs : List Val) :
    Prop :=
  (∀ a ∈ args, ∀ p ∈ dvPtrs a.2, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧
  (∀ w ∈ vs, RelF3.valNoprov w = false) ∧
  (∀ a ∈ args, ∀ aid ∈ dvAids a.2,
    (GlobalConstAid μ mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧
      k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
    (GlobalConstAid μ mem aid ∨ HeapAid μ x mem aid ∨
    ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧ ∀ o, μ.pad b o = false))

/-- **`ArgsLiveF4` gives `ArgsLiveF6`** (the stack disjunct only loses conjuncts). -/
theorem ArgsLiveF6.of_F4 {μ : MemMap} {x : VPos} {mem : Mem} {args : List (dtyp × dvalue)}
    {vs : List Val} (h : ArgsLiveF4 μ x mem args vs) : ArgsLiveF6 μ x mem args vs := by
  obtain ⟨h0, h4, h1⟩ := h
  refine ⟨h0, h4, fun a ha aid hai => ⟨(h1 a ha aid hai).1, ?_⟩⟩
  rcases (h1 a ha aid hai).2 with hg | hh | ⟨le, b, k, hl, hb, hk, -, hh, hr, hs, -, hp⟩
  · exact .inl hg
  · exact .inr (.inl hh)
  · exact .inr (.inr ⟨le, b, k, hl, hb, hk, hh, hr, hs, hp⟩)

/-- **One argument's liveness from its source, F6** (`CallDefF5Aux.argLive5_of_src` at `LiveF6`):
an argument whose source is a caller's local (not `argv`), an address (`AddrCase4`) or a pointer-free
constant satisfies `ArgLiveF6`, from the caller's `LiveF6`. A local may hold a dangling stack
pointer; `LocalsLiveF6`'s disjunct carries over unchanged. -/
theorem argLive6_of_src {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    (hLv : LiveF6 μ ex x ρ mem) {l : Vellvm.Semantics.Handlers.local_env} (hl : locals x.st = l)
    {dt : dtyp} {e : exp dtyp} {dv : dvalue} {w : Val}
    (hS : Equiv.Sim.CallF5.ArgSrc5 μ mem l ρ dt e dv w)
    (hxa : Equiv.Sim.InstrF3.NotArgv ex e) :
    ArgLiveF6 μ x mem dv w := by
  subst hl
  obtain ⟨⟨h0, h4, h1, -⟩, -, -, hAO, -, -⟩ := hLv
  rcases hS with ⟨i, he, hi, hw⟩ | hc | ⟨-, hp, hn⟩
  · have hex : ex ≠ some i := fun h => hxa i h he
    exact ⟨h0 i dv hi, h4 w hw, fun aid ha => ⟨hAO i dv hi hex aid ha, h1 i dv hi aid ha⟩⟩
  · obtain ⟨q, rfl, hc, hgp⟩ := hc
    unfold Equiv.Sim.InstrF4Mem.AddrCase4 at hc
    rcases hc with ⟨hd, hq⟩ | ⟨addr, hd, hq⟩ | ⟨addr, aid, b, base, hd, hb, hq, -⟩
    · subst_vars
      exact ⟨by simp [RelF3.dvPtrs], rfl, by simp [RelF3.dvAids]⟩
    · subst_vars
      exact ⟨by simp [RelF3.dvPtrs], rfl, by simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]⟩
    · subst_vars
      refine ⟨by simp [RelF3.dvPtrs], rfl, fun aid' ha => ?_⟩
      have : aid' = aid := by
        simpa [RelF3.dvAids, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?] using ha
      subst this
      -- an address argument with an allocation's provenance is `@g` (`ArgSrc5`'s global clause)
      obtain ⟨a0, aid0, b0, base0, k, heq, hb0, hk, hgc, hlive, hhid, hpad⟩ := hgp addr aid' rfl
      simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨fun _ => ⟨b0, base0, k, hb0, hk, hlive, hhid, hpad⟩, .inl ⟨b0, base0, k, hb0, hk, hgc⟩⟩
  · -- a pointer-free constant: no pointer leaf, so no aid
    refine ⟨by simp [hp], hn, fun aid ha => ?_⟩
    rw [Equiv.Whole.RelF3.dvAids_nil_of_dvPtrs (by simp [hp])] at ha
    cases ha

/-- **A call's argument liveness, F6**: from `CallF6.call_sim6`'s per-index facts (each argument
has a source `ArgSrc5`), the caller's `LiveF6` and `NotArgv` at every argument, the arguments
`callArgs args dvs` and LLVM2Lean's values `ws` satisfy `ArgsLiveF6` (`RelF3.callArgs_index`). -/
theorem argsLive6_of_call {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    (hLv : LiveF6 μ ex x ρ mem) {l : Vellvm.Semantics.Handlers.local_env} (hl : locals x.st = l)
    {α : Type} {args : List ((dtyp × exp dtyp) × List param_attr)} {dvs : List dvalue}
    {cas : List α} {ws : List Val}
    (hl1 : dvs.length = args.length) (hl2 : ws.length = cas.length) (hl3 : cas.length = args.length)
    (hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv ex p.1.2)
    (hp : ∀ (j : Nat) p a dv w, args[j]? = some p → cas[j]? = some a → dvs[j]? = some dv →
      ws[j]? = some w → Equiv.Sim.CallF5.ArgSrc5 μ mem l ρ p.1.1 p.1.2 dv w) :
    ArgsLiveF6 μ x mem (Equiv.Sim.Call.callArgs args dvs) ws := by
  have hsrc := Equiv.Whole.RelF3.callArgs_index (cas := cas) (ws := ws)
    (fun p dv w => ArgLiveF6 μ x mem dv w) hl1 hl2 hl3
    (fun j p a dv w h1 h2 h3 h4 =>
      argLive6_of_src hLv hl (hp j p a dv w h1 h2 h3 h4) (hxa p (List.mem_of_getElem? h1)))
  refine ⟨fun a ha => ?_, fun w hw => ?_, fun a ha => ?_⟩
  · obtain ⟨p, -, w, h, -⟩ := hsrc.1 a ha; exact h
  · obtain ⟨p, dv, -, h, -⟩ := hsrc.2 w hw; exact h
  · obtain ⟨p, -, w, -, -, h⟩ := hsrc.1 a ha; exact h

end Equiv.Whole.CallArgsF6
