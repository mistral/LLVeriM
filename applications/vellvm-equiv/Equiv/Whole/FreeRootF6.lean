import Equiv.Whole.WalkLibF4
import Equiv.Whole.NofreeDefsF6
import Equiv.Corr.FactsF6
import Equiv.Whole.RelF6

/-!
# The root route of F6's `free` site

The two lemmas the root arm of `OtherIntrF6.libStep6_heap`'s `free` dispatch
(`FreeSiteF6.FreeRootArg`, through `FreeLocalF6.freeLocal_root6`) needs for a `free` whose argument
holds a live heap pointer, one per case of F6's fragment clause
`(6 ≤ k && noNofreeDef p) || freeOk env.libs d` (`FragX.defX`):

* **`freeRoot6_of_freeOk`**, some definition of `p` is `nofree` (`noNofreeDef p = false`): then
  every definition is `FragX.freeOk`, so `free`'s argument is a local of `mallocRootsD d`
  (`freeArg_root_of_inF6`, the F6 twin of `InF5Facts.freeArg_root_of_inF5D`), and `FreeRoot`
  follows as at F4/F5 (`WalkLibF5.freeRoot_walk5`'s proof, verbatim apart from the root lemma):
  `RootsF4` (`HeapSite.RootsInv`) gives the root value with `NofreeYoung`, and `¬ GlueF4.BadFree`
  the live heap start (`FreeRootF4.freeRoot_of_rootsInv`).
* **`heapStart6`**, no definition is `nofree` (`noNofreeDef p = true`): `freeOk` is not available,
  so the argument need not be a root. The lemma is stated over a value, not a local (reused for a
  local and for `@g`): from `MemF6`, a live heap start `GlueF4.LiveHeapStart σ addr
  aid` (from `¬ BadFree`) and no `nofree` activation, it gives every conjunct of
  `FreeSim4.FreeRoot` except the local's value. The block and its liveness come from `MemInv`'s
  heap relation and bytes (`FreeRootF4.heapRoot_of_live`), `0 < addr` from `VAddrBound`, the
  `malloc` family from `MemF6.heap` (`HeapMalloc`), and `NofreeYoung` holds vacuously.
  `hNY_of_noNofreeDef` gives its activation premise from `ActsF6`'s `NofreeDefs` and
  `NofreeDefsF6.funcs_not_nofree_of_noNofreeDef`. `freeRoot_of_heapStart6` adds the local back.

**Status:** proved. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Vellvm.Semantics.Handlers.Local (local_env)
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.FreeRootF6

open Equiv.Whole.RelF4 (maskSc lvF4 llF4)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Corr (InstRel)
open Equiv.Fragment (Prog InF6)
open Equiv.Ops.HeapSite (NofreeYoung)

/-! ## (A) Some definition is `nofree`: `free` frees a `malloc` root -/

/-- **The `free` argument's slot holds no `noprov` value**: the slot-wise form of
`InstrF3.NoNoprov` that the root route reads, at the level of `sc` naming `free`'s local argument.
F6a has it from `NoNoprov` (`ArgNoNoprov.of_noNoprov`); at `wild := true`
`FreeLocalF6.argNoNoprov_wild` derives it from `WildPairsF6.WildPairs6` and `¬ GlueF4.BadFree`. -/
def ArgNoNoprov (sc : Equiv.Corr.Scope) (ρ : Env) (ins : instr dtyp) : Prop :=
  ∀ (y : local_id) (lvl : Nat) (w : Val), Equiv.Sim.FreeSim4.freeArg? ins = some y →
    sc[lvl]? = some (some y) → ρ[lvl]? = some w → Equiv.Whole.RelF3.valNoprov w = false

/-- `NoNoprov` gives `ArgNoNoprov` (F6a's route). -/
theorem ArgNoNoprov.of_noNoprov {sc : Equiv.Corr.Scope} {ρ : Env} {ins : instr dtyp}
    (h : Equiv.Sim.InstrF3.NoNoprov ρ) : ArgNoNoprov sc ρ ins :=
  fun _ _ w _ _ hρ => h w (Array.mem_toList_iff.2 (Array.mem_of_getElem? hρ))

/-- **`freeOkD` at F6 when some definition is `nofree`**: `defX 6`'s last clause
`(6 ≤ 6 && noNofreeDef p) || freeOk env.libs d0` with `noNofreeDef p = false`, lowered
(`LowerF4.freeOk_low`, `LowerF4.declNamesD_lower`). -/
theorem freeOkD_of_inF6 {p : Prog} (hp : InF6 p) (hn : Equiv.FragX.noNofreeDef p = false)
    {d : VDef} (hd : d ∈ (Equiv.Corr.lower p).m_definitions) :
    Equiv.Corr.freeOkD (Equiv.Corr.declNamesD (Equiv.Corr.lower p)) d = true := by
  obtain ⟨d0, hd0, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd
  have h := Equiv.Corr.FactsF6.defX6_of_inF6 hp hd0
  unfold Equiv.FragX.defX at h
  simp only at h
  split at h
  · simp at h
  simp only [Bool.and_eq_true, hn, Bool.and_false, Bool.false_or] at h
  rw [Equiv.Corr.LowerF4.freeOk_low, Equiv.Corr.LowerF4.declNamesD_lower]
  exact h.2

/-- **`free`'s argument is a local of `mallocRootsD d`, F6** (`InF5Facts.freeArg_root_of_inF5D`
at F6, when some definition is `nofree`). `free` being declared (`hdecl`) is
`OtherIntrStepF6.intr_declared6`'s conclusion, a premise here to keep the import order. -/
theorem freeArg_root_of_inF6 {p : Prog} (hp : InF6 p) (hn : Equiv.FragX.noNofreeDef p = false)
    (hdecl : (Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Equiv.FragX.nm "free") = true)
    {d : VDef} (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    (him : ((id, ins), md) ∈ vb.blk_code)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free")) :
    ∃ y, Equiv.Sim.FreeSim4.freeArg? ins = some y ∧ y ∈ Equiv.Corr.mallocRootsD d := by
  have hfa := Equiv.Sim.HeapCallDecF4.freeArgOkD_of_freeOkD (freeOkD_of_inF6 hp hn hd) hvb him
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hli
  obtain ⟨t, args, anns, obs, rfl, hlk⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hli
  simp only [Equiv.Sim.HeapCallDecF4.freeArgOkD, hdecl, Bool.not_true, Bool.false_or,
    show (Name (string.ofString "free")) = Equiv.FragX.nm "free" from rfl, bne_self_eq_false]
    at hfa
  split at hfa
  · exact ⟨_, rfl, List.contains_iff_mem.1 hfa⟩
  · cases hfa

/-- **`free`'s argument is a live heap root, F6, some definition `nofree`**
(`WalkLibF5.freeRoot_walk5` at `InF6`): the root from `freeArg_root_of_inF6`, the rest as at F5
(`RootsF4`'s `RootsInv`, `¬ GlueF4.BadFree`, `FreeRootF4.freeRoot_of_rootsInv`). -/
theorem freeRoot6_of_freeOk {F : FTab} {p : Prog} (hp : InF6 p)
    (hn : Equiv.FragX.noNofreeDef p = false)
    (hdecl : (Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Equiv.FragX.nm "free") = true)
    {d : VDef} (hd : d ∈ (Equiv.Corr.lower p).m_definitions) {vb : VBlock}
    (hvb : vb ∈ d.df_instrs.blks) {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} (him : ((id, ins), md) ∈ vb.blk_code)
    (hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hok : Equiv.Sim.FreeSim4.freeCallOk (id, ins) = true)
    {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {dead : List local_id} {Γ : Ctx} {ρ : Env}
    {s : St} {x : VPos} {c : code dtyp} {cc : LLVM2Lean.IR.Call}
    (hcode : x.top.code = ((id, ins), md) :: c) (hN : (sc.filterMap _root_.id).Nodup)
    (hE : EnvRel μ.ι (maskSc dead sc) Γ (locals x.st) ρ)
    (hI : InstRel m (maskSc dead sc) id ins md (.call cc))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call cc) = .ok ()) (hNN : ArgNoNoprov (maskSc dead sc) ρ ins)
    (hM : Equiv.Ops.MemInv μ x.st.1 s.mem)
    (hR : Equiv.Ops.HeapSite.RootsInv μ s (Equiv.Corr.mallocRootsD d) (lvF4 (locals x.st))
      (llF4 sc ρ))
    (hbf : ¬ GlueF4.BadFree F x)
    (hnp : ∀ y, Equiv.Sim.FreeSim4.freeArg? ins = some y →
      Maps.lookup y (locals x.st) ≠ some (DVALUE_Base DVALUE_Poison)) :
    ∃ y, Equiv.Sim.FreeSim4.freeArg? ins = some y ∧
      Equiv.Sim.FreeSim4.FreeRoot μ x.st.1 s (locals x.st) y := by
  obtain ⟨y0, hy0, hroot⟩ := freeArg_root_of_inF6 hp hn hdecl hd hvb him hli
  obtain ⟨n0, fname, y, anns, pa, rfl, rfl, -⟩ := Equiv.Sim.FreeSim4.freeCallOk_parts hok
  simp only [Equiv.Sim.FreeSim4.freeArg?, Option.some.injEq] at hy0
  subst hy0
  refine ⟨y, rfl, ?_⟩
  -- the argument's slot
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, ccc⟩ := cc
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  cases hI with
  | call hC =>
  obtain ⟨fs, hfe0, -, -, -, hA, -⟩ := hC
  cases hfe0
  simp only at hA
  cases hA with
  | @cons _ _ _ _ a _ as _ _ hta hO _ =>
  generalize hav : a.val = av at hO
  cases hO with
  | const hc => cases hc
  | loc hsc =>
  rename_i lvl
  obtain ⟨dv, w, t, hl, hρ, hΓ, dt, ht, hv⟩ := hE.2.2 lvl y hsc
  have hat : a.ty = .ptr 0 := by generalize a.ty = u at hta; cases hta; rfl
  have hck := hops (a.val, a.ty) (by
    simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys])
  rw [hav, hat] at hck
  simp only [LLVM2Lean.IR.Opd.check, hΓ, FVM.FrontendKit.req] at hck
  have ht0 : t = .ptr 0 := by
    cases hq : (t == LLVM2Lean.IR.Ty.ptr 0)
    · simp [hq] at hck
    · exact beq_iff_eq.1 hq
  have hdt := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht ht0
  have hnn : Equiv.Whole.RelF3.valNoprov w = false := hNN y lvl w rfl hsc hρ
  obtain ⟨p, q0, rfl, rfl⟩ := Equiv.Whole.RelF4.freeArgPtr_walk4 hv hdt hnn
    (fun h => hnp y rfl (h ▸ hl))
  have hidx : sc.idxOf? (some y) = some lvl :=
    Equiv.Whole.RelF4.idxOf?_of_getElem? hN (Equiv.Whole.RelF4.maskSc_getElem? hsc).1
  have hll : llF4 sc ρ y = some q0 := by simp [llF4, hidx, hρ]
  have hlv : lvF4 (locals x.st) y = some p := by simp [lvF4, hl]
  obtain ⟨aid, hpv, -, -, hpos, -⟩ := hR y hroot p q0 hlv hll
  obtain ⟨addr, pr⟩ := p
  simp only [Prod.mk.injEq, true_and] at hpv
  subst hpv
  have hfe : GlueF4.isFreeExp (EXP_Ident (ID_Global (Name fname))) = true := by
    simp only [GlueF4.libIntr?] at hli
    simp only [GlueF4.isFreeExp, hli, Equiv.Whole.RelF4.string_eqb_refl']
  have hhf : GlueF4.headFree x =
      some (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local y)) := by
    simp only [GlueF4.headFree, hcode, hfe, ite_true]
  have hev : Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base DTYPE_Pointer))
      (EXP_Ident (ID_Local y)) x.st (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) :=
    Equiv.Whole.RelF4.evalTo_atom2
      (by simpa [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] using hl)
  have hlh : ∃ aid', Equiv.Whole.RunHypF3.ptrOf (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) =
      some (addr, aid') ∧ GlueF4.LiveHeapStart x.st.1 addr aid' := by
    refine Classical.byContradiction fun hn => ?_
    exact hbf ⟨_, _, _, addr, hhf, hev, ⟨_, rfl, rfl⟩, Int.ne_of_gt hpos, hn⟩
  obtain ⟨aid', hpo, hlh⟩ := hlh
  simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
    Option.some.injEq, Prod.mk.injEq, true_and] at hpo
  subst hpo
  exact Equiv.Sim.FreeRootF4.freeRoot_of_rootsInv hR hM hroot hl hlv hll hlh

/-! ## (B) No definition is `nofree`: a live heap start -/

/-- **No `nofree` activation when no definition of `p` is `nofree`** (`ActsF6`'s `NofreeDefs` and
`NofreeDefsF6.funcs_not_nofree_of_noNofreeDef`): `heapStart6`'s `hNY`. -/
theorem hNY_of_noNofreeDef {ws : List FnWit} {p : Prog} {m : Module} {s : St}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hn : Equiv.FragX.noNofreeDef p = true)
    (hAc : Equiv.Whole.RelF6.ActsF6 m s) : ∀ a ∈ s.acts, a.nofree = false :=
  hAc.2 (Equiv.Whole.NofreeDefsF6.funcs_not_nofree_of_noNofreeDef hC hn)

/-- **A live heap start is a live `malloc` block's start, F6, no `nofree` activation**: every
conjunct of `FreeSim4.FreeRoot` but the local's value, over the value `(addr, some [aid])`
(module docstring). -/
theorem heapStart6 {μ : MemMap} {σ : VState} {s : St} {addr : Z} {aid : N} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hM : Equiv.Whole.RelF6.MemF6 μ σ s.mem wild Ad) (hNY : ∀ a ∈ s.acts, a.nofree = false)
    (hlh : GlueF4.LiveHeapStart σ addr aid) :
    ∃ b k, μ.ι.blockOf aid = some (b, addr) ∧ 0 < addr.toInt ∧ s.mem.meta? b = some k ∧
      k.kind = .heap .malloc ∧ k.live = .alive ∧ 0 < k.size ∧ NofreeYoung s.acts b ∧
      ∀ ps, Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) = some ps →
        ∀ p ∈ ps, Equiv.Bridge.VPtr.aid? p = some aid := by
  have hlh' : Equiv.Sim.FreeRootF4.LiveHeapStartV σ addr aid := hlh
  obtain ⟨hsome, mb0, hb0⟩ := hlh
  obtain ⟨ps, hl⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨p, hpm⟩ := List.exists_mem_of_ne_nil ps (hM.inv.vheap.nonempty addr ps hl)
  -- the root's pointer `p`: its allocation `a1` is mapped from `addr` to an alive heap block, and
  -- its first byte is `a1`'s, so `a1 = aid` (`FreeRootF4.heapRoot_of_live`'s argument)
  obtain ⟨a1, b1, k1, fam1, ha1, hι1, hk1, hkind1, hlive1⟩ := hM.inv.rel.heap.toL addr ps hl p hpm
  obtain ⟨a2, mb, ha2, hbyte⟩ := hM.inv.vheap.bytes addr ps hl p hpm
  rw [ha1] at ha2; cases ha2
  have hnv : ¬ Equiv.Bridge.VOnly μ.ι μ.vo a1 := Equiv.Bridge.VOnly.not_mapped hι1
  obtain ⟨a3, b3, base3, k3, e3, hι3, hk3, hle3, hlt3, -, -, -⟩ :=
    hM.inv.rel.bytesV' p.1 mb a1 hbyte hnv
  cases e3
  rw [hι1] at hι3; cases hι3
  rw [hk1] at hk3; cases hk3
  have hsz : 0 < μ.size a1 := by omega
  obtain ⟨mb1, hb1⟩ := hM.inv.rel.bytesL a1 b1 addr k1 0 hι1 hk1 hlive1 hsz
  rw [show ((addr.toInt + ((0 : Nat) : Int)) : Int) = addr.toInt by simp,
    Equiv.Bridge.Num.Z_ofInt_toInt, hb0] at hb1
  cases hb1
  obtain ⟨hroot, k, fam, hk, hkind, hlive, hsize⟩ :=
    Equiv.Sim.FreeRootF4.heapRoot_of_live hM.inv hι1 hlh'
  have hfam : fam = .malloc := hM.heap b1 k fam hk hkind
  subst hfam
  refine ⟨b1, k, hι1, (hM.vab.base _ b1 addr k hι1 hk).1, hk, hkind, hlive, hsize, ?_, hroot⟩
  intro a ha hnf
  rw [hNY a ha] at hnf
  cases hnf

/-- **`FreeRoot` from `heapStart6`**: the local `y` holds `(addr, some [aid])`. -/
theorem freeRoot_of_heapStart6 {μ : MemMap} {σ : VState} {s : St} {l : local_env} {y : local_id}
    {addr : Z} {aid : N} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} (hM : Equiv.Whole.RelF6.MemF6 μ σ s.mem wild Ad)
    (hNY : ∀ a ∈ s.acts, a.nofree = false) (hlh : GlueF4.LiveHeapStart σ addr aid)
    (hly : Maps.lookup y l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid])))) :
    Equiv.Sim.FreeSim4.FreeRoot μ σ s l y := by
  obtain ⟨b, k, hι, hpos, hk, hkind, hlive, hsz, hy, hroot⟩ := heapStart6 hM hNY hlh
  exact ⟨addr, aid, b, k, hly, hι, hpos, hk, hkind, hlive, hsz, hy, hroot⟩

end Equiv.Whole.FreeRootF6
