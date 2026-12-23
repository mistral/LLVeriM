import Equiv.Sim.LoadPtrsF6
import Equiv.Whole.WalkOkF6

/-!
# the leaves of a loaded value (`loadSim6`'s `post`)

A Vellvm `load` through a pointer `(addr, some [aid])`, with `aid` mapped, reads bytes owned by
`aid` (`load_bytes`, `MemRel.bytesV`: no wildcard owner, `access_allowed`), so `MemPtrsLive6`
(`LiveF6`'s 7th conjunct) holds at each of them. With `deser_ptrs`, every pointer leaf of the loaded
value has empty provenance or is a single-allocation pointer of such a byte (`load_leaf`), whose
allocation is `AdmAid6` and, if a global/const one, alive, visible and unpadded. From that:
* `load_leaf_kind`: every allocation of a leaf is a stack/heap block's, or an alive, visible
  global/const block's (`loadSim6`'s (g), `CodeLeaf6`'s third disjunct). (e), `LivePtr6`, is
  `LoadPostF6.loadPost_livePtr6`, from the same `MemPtrsLive6` facts;
* `load_aids_logG`: every allocation of the value is in `logG`, given the operand's allocation is
  and `MemInLogG` (`loadSim6`'s (h)).
-/

namespace Equiv.Sim.LoadPtrsPostF6

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.LLVMEvents

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Whole.MemPtrsF6Defs (mbPtrs mbitPtrs MemPtrsByte6 MemPtrsLive6 AdmAid6)
open Equiv.Whole.GlueF4 (mbAids mbitAids)
open Equiv.Whole.RelF3 (dvPtrs dvAids)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Bridge (MemMap VPtr)

/-! ## Bytes -/

theorem mem_mbitAids_of_mem_mbitPtrs {p : VPtr} {a : N} (ha : p.2 = some [a]) :
    ∀ {bits : List memory_bit}, p ∈ mbitPtrs bits → a ∈ mbitAids bits
  | [], h => by cases h
  | .Bit_ptr q i :: bs, h => by
      simp only [mbitPtrs, List.mem_cons] at h
      simp only [mbitAids, List.mem_append]
      rcases h with rfl | h
      · left; obtain ⟨p1, p2⟩ := p; simp only at ha; subst ha
        simp [Equiv.Bridge.VPtr.aid?]
      · exact .inr (mem_mbitAids_of_mem_mbitPtrs ha h)
  | .Bit_psn :: bs, h => by
      simp only [mbitPtrs] at h; simp only [mbitAids]; exact mem_mbitAids_of_mem_mbitPtrs ha h
  | .Bit_bit _ :: bs, h => by
      simp only [mbitPtrs] at h; simp only [mbitAids]; exact mem_mbitAids_of_mem_mbitPtrs ha h

/-- A single-allocation pointer of a byte (`mbPtrs`) carries an allocation id of it (`mbAids`). -/
theorem mem_mbAids_of_mem_mbPtrs {p : VPtr} {a : N} (ha : p.2 = some [a]) :
    ∀ {mb : memory_byte}, p ∈ mbPtrs mb → a ∈ mbAids mb
  | .BYTE_Pointer q _, h => by
      simp only [mbPtrs, List.mem_singleton] at h; subst h
      obtain ⟨p1, p2⟩ := p; simp only at ha; subst ha
      simp [mbAids, Equiv.Bridge.VPtr.aid?]
  | .BYTE_I _, h => by simp [mbPtrs] at h
  | .BYTE_Mixed _, h => by simp only [mbPtrs] at h; exact mem_mbitAids_of_mem_mbitPtrs ha h

/-- **The owner of a byte that `(_, some [aid])` may access is `aid`** (`MemRel.bytesV`: no
wildcard owner). -/
theorem owner_of_access {μ : MemMap} {σ : Equiv.Bridge.VState} {m : LLVM2Lean.IR.Mem}
    (hR : Equiv.Bridge.MemRel μ σ m) {aid : N} {z : Z} {mb : memory_byte} {o : Option N}
    (hr : read_byte_raw_mem (Equiv.Ops.memV σ) z = some (mb, o))
    (hac : Vellvm.Semantics.Interfaces.Provenance.access_allowed (some [aid]) o = true) :
    o = some aid := by
  cases o with
  | none =>
    exfalso
    rcases hR.bytesV z mb none hr with ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
  | some a1 =>
    simp [Vellvm.Semantics.Interfaces.Provenance.access_allowed] at hac
    rw [Equiv.Bridge.Num.N_eqb_toNat, beq_iff_eq] at hac
    rw [Equiv.Bridge.Num.N_toNat_inj hac]

/-! ## The leaves of a loaded value -/

/-- **A loaded value's pointer leaves** (`load_bytes`, `deser_ptrs`, `owner_of_access`, and
`MemPtrsLive6` at the read bytes): through a mapped `(addr, some [aid])`, each leaf has empty
provenance, or is `(_, some [a])` for an allocation `a` of a byte owned by `aid`, with `MemPtrsByte6`'s
facts at `a`. -/
theorem load_leaf {μ : MemMap} {x : VPos} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {addr : Z} {aid : N}
    {e} {σ' : Equiv.Bridge.VState} {v : dvalue}
    (hR : Equiv.Bridge.MemRel μ x.st.1 m) (hMP : MemPtrsLive6 μ x m)
    (hι : μ.ι.blockOf aid = some e)
    (hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) x.st.1 =
      .raise_ret (σ', v)) :
    ∀ p ∈ dvPtrs v, p.2 = some [] ∨ ∃ a, p.2 = some [a] ∧
      (AdmAid6 μ x m a ∧ (Equiv.Whole.RelF4.GlobalConstAid μ m a →
        ∃ b r k, μ.ι.blockOf a = some (b, r) ∧ m.meta? b = some k ∧ k.live = .alive ∧
          k.hidden = false ∧ ∀ o, μ.pad b o = false)) ∧
      ∃ z mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) z = some (mb, some aid) ∧ a ∈ mbAids mb := by
  obtain ⟨bs, hd, hbs⟩ := Equiv.Sim.LoadPtrsF6.load_bytes hr
  intro p hp
  rcases Equiv.Sim.LoadPtrsF6.deser_ptrs hd p hp with ⟨mb, hmb, hpm⟩ | h
  · obtain ⟨z, o, hz, hac⟩ := hbs mb hmb
    have ho : o = some aid := owner_of_access hR hz hac
    subst ho
    have hB : MemPtrsByte6 μ x m mb :=
      hMP z mb (some aid) hz (fun k hk => by cases hk; exact Equiv.Bridge.VOnly.not_mapped hι)
    rcases hB.1 p hpm with ⟨a, ha⟩ | h
    · have hma := mem_mbAids_of_mem_mbPtrs ha hpm
      exact .inr ⟨a, ha, hB.2 a hma, z, mb, hz, hma⟩
    · exact .inl h
  · exact .inl h

/-- **(g) The block of a loaded leaf's allocation**: a stack or heap block, or an alive, visible
global/const block (`WalkOkF6.CodeLeaf6`'s third disjunct). -/
theorem load_leaf_kind {μ : MemMap} {x : VPos} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {addr : Z}
    {aid : N} {e} {σ' : Equiv.Bridge.VState} {v : dvalue}
    (hR : Equiv.Bridge.MemRel μ x.st.1 m) (hMP : MemPtrsLive6 μ x m)
    (hι : μ.ι.blockOf aid = some e)
    (hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) x.st.1 =
      .raise_ret (σ', v)) :
    ∀ addr' aid', Equiv.Sim.InstrF3.PtrIn (addr', some [aid']) v →
      ∀ b base, μ.ι.blockOf aid' = some (b, base) → ∃ k, m.meta? b = some k ∧
        (k.kind = .stack ∨ (∃ f, k.kind = .heap f) ∨
          ((k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false)) := by
  intro addr' aid' hq b0 base0 hb0
  rcases load_leaf hR hMP hι hr _ (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hq) with
    h | ⟨a, ha, ⟨hadm, hgc⟩, -⟩
  · cases h
  simp only [Option.some.injEq, List.cons.injEq, and_true] at ha; subst ha
  rcases hadm with hG | ⟨b, r, k, fam, hb, hk, hkind, -, -⟩ | ⟨le, b, k, -, hb, hk, -, -, hkind, -⟩
  · obtain ⟨b, r, k, hb, hk, hkind⟩ := hG
    obtain ⟨b', r', k', hb', hk', hl', hh', -⟩ := hgc ⟨b, r, k, hb, hk, hkind⟩
    rw [hb] at hb'; cases hb'
    rw [hk] at hk'; cases hk'
    rw [hb] at hb0; cases hb0
    exact ⟨k, hk, .inr (.inr ⟨hkind, hl', hh'⟩)⟩
  · rw [hb] at hb0; cases hb0
    exact ⟨k, hk, .inr (.inl ⟨fam, hkind⟩)⟩
  · rw [hb] at hb0; cases hb0
    exact ⟨k, hk, .inl hkind⟩

/-- **(h) A loaded value's allocations are in `logG`** when the operand's allocation `aid` is
(`MemInLogG`: the bytes of a `logG` block carry only `logG` allocations). -/
theorem load_aids_logG {μ : MemMap} {q : Vellvm.Syntax.CFG.mcfg dtyp} {x : VPos} {m : LLVM2Lean.IR.Mem}
    {dt : dtyp} {addr : Z} {aid : N} {e} {σ' : Equiv.Bridge.VState} {v : dvalue}
    (hR : Equiv.Bridge.MemRel μ x.st.1 m) (hMP : MemPtrsLive6 μ x m)
    (hMIL : Equiv.Whole.GlueF4.MemInLogG q x)
    (hι : μ.ι.blockOf aid = some e) (hlog : (Equiv.Whole.GlueF4.logG q x aid).isSome = true)
    (hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) x.st.1 =
      .raise_ret (σ', v)) :
    ∀ aid' ∈ dvAids v, (Equiv.Whole.GlueF4.logG q x aid').isSome = true := by
  intro aid' ha
  obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
  rcases load_leaf hR hMP hι hr p hp with h | ⟨a, ha', -, z, mb, hz, hma⟩
  · rw [hpa] at h; cases h
  rw [hpa] at ha'
  simp only [Option.some.injEq, List.cons.injEq, and_true] at ha'; subst ha'
  exact hMIL z mb aid hz hlog aid' hma

/-- `logG` split into its two parts (`x.log` or `globalLogE`). -/
theorem logG_isSome_iff {q : Vellvm.Syntax.CFG.mcfg dtyp} {x : VPos} {a : N} :
    (Equiv.Whole.GlueF4.logG q x a).isSome = true ↔
      (Equiv.Whole.GlueF4.globalLogE q x a).isSome = true ∨ (x.log a).isSome = true := by
  simp only [Equiv.Whole.GlueF4.logG]
  cases x.log a <;> simp

end Equiv.Sim.LoadPtrsPostF6
