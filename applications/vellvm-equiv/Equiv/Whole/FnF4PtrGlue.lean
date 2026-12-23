import Equiv.Whole.FnF4Glue
import Equiv.Whole.FnF4PtrDefs

/-!
# `equiv_F4_call_ptr` and `equiv_F4_call_ptr_mem` (per-call F4, pointer parameters)

`FnF4Ptr.equiv_F4_call_ptr`'s and `equiv_F4_call_ptr_mem`'s statements, proved
(`FnF4PtrGlue.equiv_F4_call_ptr`/`_mem`, word for word the same statements). The proof is
`FnF4Glue.call_key`'s with three changes:

* **The lock** (`lock_call_F4_ptr`) is `FnF4Lock.lock_call_F4` without the integer-parameter premise;
  the argument clauses of `R_F4_callee_entry` become premises.
* **The argument clauses** come from `args_case`: under `PtrCall` and `PtrArgsPinned`, a related
  argument is an integer or poison (no pointer), a pointer `(a, some [aid])` against
  `⟨b, a - base, []⟩` with `μ0.ι.blockOf aid = some (b, base)` (`PtrRel.alloc`), or a null-block pointer
  `(a, some [])` against `⟨0, a, []⟩` (`PtrRel.nullBlock`). Every allocation the entry map `μ0` maps is
  a global's block `j + 1` (`memInv_init_F4_call_back`), so it is alive, visible, of kind
  global/const and unpadded (`GlobalsMeta`, `padF4`), and it has `logG`'s overlay entry
  (`globalLogE_of_ptr`, through `GlobalsBlk` and the map's injectivity). `initModule`'s memory has
  no fragment byte (`side_L`), so `NoFrag4`'s locals half holds.
* **The call's entry** is `GlueF3.callL_eqR` (`entryOKr`, `rootsNeeded = false`, `ArgsOKrP`): a pointer
  argument names a block with metadata (`MemRel.mapped`, or block 0 for the null block).
-/

namespace Equiv.Whole.FnF4PtrGlue


open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap ValRel MemMap MemRel TyRel)
open Equiv.Whole.FnF4
open Equiv.Whole.RelEntry (ArgsRel)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (SegV SegL entryV tv restL callee_enter)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.FnF4Lock (callPos)
open Equiv.Corr (CorrWith FnWit InF4D InF4L)
open Equiv.Ops (MemF3)
open Equiv.Sim.Instr Equiv.Whole.Glue
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.GlueF3 (PadG)
open Equiv.Whole.RelF4
open Equiv.Whole.GlueF1 (FunTable)
open Equiv.Whole.FnF4Glue (globalsAligned_of_vpreCall vEndsAt_of_outTo)

/-- **The shape of a pinned argument** (`args_case`): an integer or poison, carrying no pointer; a
pointer into an allocation mapped by `ι` (`PtrRel.alloc`); or a null-block pointer
(`PtrRel.nullBlock`). -/
def ArgCase (ι : PtrMap) (v : dvalue) (u : Val) : Prop :=
  (Equiv.Whole.RelF3.dvPtrs v = [] ∧ Equiv.Whole.RelF3.dvAids v = [] ∧
    ((∃ w x, u = .int w x) ∨ u = .ptr .poison)) ∨
  (∃ (q : Equiv.Bridge.VPtr) (aid : N) (b : BlockId) (base : _) (off : BitVec 64),
    v = DVALUE_Base (DVALUE_Pointer q) ∧ q.2 = some [aid] ∧ ι.blockOf aid = some (b, base) ∧
    u = .ptr (.val ⟨b, off, []⟩)) ∨
  (∃ (q : Equiv.Bridge.VPtr) (off : BitVec 64), v = DVALUE_Base (DVALUE_Pointer q) ∧ q.2 = some [] ∧
    u = .ptr (.val ⟨0, off, []⟩))

/-- A related argument of an integer or pointer parameter, neither a Vellvm wildcard nor an
LLVM2Lean `noprov` pointer, has `ArgCase`'s shape. -/
theorem arg_case {ι : PtrMap} {dt : dtyp} {t : Ty} {v : dvalue} {u : Val}
    (ht : TyRel dt t) (hs : (∃ w, t = .int w) ∨ t = .ptr 0) (hv : ValRel ι dt v u)
    (hw : ∀ q : Equiv.Bridge.VPtr, q.2 = none → v ≠ DVALUE_Base (DVALUE_Pointer q))
    (hn : ∀ x res sole st, u ≠ .ptr (.noprov x res sole st)) : ArgCase ι v u := by
  rcases hs with ⟨w, rfl⟩ | rfl
  · cases ht with
    | int sz =>
      cases hv with
      | int _ x => exact .inl ⟨rfl, rfl, .inl ⟨_, _, rfl⟩⟩
      | poison _ t h =>
        simp only [Equiv.Bridge.toTy?, Option.some.injEq] at h
        subst h
        exact .inl ⟨rfl, rfl, .inl ⟨_, _, rfl⟩⟩
  · cases ht with
    | ptr =>
      cases hv with
      | ptr q q' hr =>
        cases hr with
        | alloc a aid b base hb => exact .inr (.inl ⟨_, aid, b, base, _, rfl, rfl, hb, rfl⟩)
        | nullBlock a => exact .inr (.inr ⟨_, _, rfl, rfl, rfl⟩)
        | noprovNil a res sole st => exact absurd rfl (hn _ res sole st)
        | noprovWild a res sole _ => exact absurd rfl (hw (a, none) rfl)
        | nullBlockWild a => exact absurd rfl (hw (a, none) rfl)
      | poison _ t h =>
        simp only [Equiv.Bridge.toTy?, Option.some.injEq] at h
        subst h
        exact .inl ⟨rfl, rfl, .inr rfl⟩

/-- `arg_case` over a related argument list (`ArgsRel`) at integer or pointer parameter types,
with pinned arguments. -/
theorem args_case {ι : PtrMap} {a : List (dtyp × dvalue)} {tys : List Ty} {vs : List Val}
    (hA : ArgsRel ι a tys vs) (hs : ∀ t ∈ tys, (∃ w, t = .int w) ∨ t = .ptr 0)
    (hpin : PtrArgsPinned a vs) :
    (∀ x ∈ a, ∃ u, ArgCase ι x.2 u) ∧ ∀ u ∈ vs, ∃ v, ArgCase ι v u := by
  obtain ⟨h1, h2, h3⟩ := hA
  have key : ∀ j (hj : j < a.length), ArgCase ι a[j].2 (vs[j]'(by omega)) := by
    intro j hj
    have hjt : j < tys.length := by omega
    have hjv : j < vs.length := by omega
    have := h3 j a[j] tys[j] vs[j] (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hjt)
      (List.getElem?_eq_getElem hjv)
    refine arg_case this.1 (hs _ (List.getElem_mem hjt)) this.2 (fun q hq => ?_)
      (hpin.2 _ (List.getElem_mem hjv))
    obtain ⟨x, y⟩ := q
    simp only at hq; subst hq
    exact hpin.1 _ (List.getElem_mem hj) x
  refine ⟨fun x hx => ?_, fun u hu => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, key j hj⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    exact ⟨_, key j (by omega)⟩

namespace ArgCase

variable {ι : PtrMap} {v : dvalue} {u : Val}

theorem ptrs (h : ArgCase ι v u) :
    ∀ q ∈ Equiv.Whole.RelF3.dvPtrs v, (∃ aid, q.2 = some [aid]) ∨ q.2 = some [] := by
  rcases h with ⟨hp, -, -⟩ | ⟨q, aid, b, base, off, rfl, hq, -, -⟩ | ⟨q, off, rfl, hq, -⟩
  · rw [hp]; simp
  · intro q' hq'
    simp only [Equiv.Whole.RelF3.dvPtrs, List.mem_singleton] at hq'
    subst hq'; exact .inl ⟨aid, hq⟩
  · intro q' hq'
    simp only [Equiv.Whole.RelF3.dvPtrs, List.mem_singleton] at hq'
    subst hq'; exact .inr hq

theorem noprov (h : ArgCase ι v u) : Equiv.Whole.RelF3.valNoprov u = false := by
  rcases h with ⟨-, -, ⟨w, x, rfl⟩ | rfl⟩ | ⟨q, aid, b, base, off, -, -, -, rfl⟩ | ⟨q, off, -, -, rfl⟩ <;>
    rfl

theorem aid (h : ArgCase ι v u) :
    ∀ aid ∈ Equiv.Whole.RelF3.dvAids v, ∃ b base, ι.blockOf aid = some (b, base) := by
  rcases h with ⟨-, ha, -⟩ | ⟨q, aid, b, base, off, rfl, hq, hb, -⟩ | ⟨q, off, rfl, hq, -⟩
  · rw [ha]; simp
  · intro aid' ha
    obtain ⟨x, y⟩ := q
    simp only at hq; subst hq
    simp only [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?, Option.toList_some,
      List.mem_singleton] at ha
    subst ha; exact ⟨b, base, hb⟩
  · intro aid' ha
    obtain ⟨x, y⟩ := q
    simp only at hq; subst hq
    simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha

theorem okr (h : ArgCase ι v u) {mem : Mem}
    (hm : ∀ aid b base, ι.blockOf aid = some (b, base) → ∃ k, mem.meta? b = some k)
    (h0 : 0 < mem.blocks.size) :
    ((∃ w x, u = .int w x) ∨ ∃ p, u = .ptr (.val p) ∧ (mem.meta? p.blk).isSome = true) ∨
      u = .ptr .poison := by
  rcases h with ⟨-, -, hi | hp⟩ | ⟨q, aid, b, base, off, -, -, hb, rfl⟩ | ⟨q, off, -, -, rfl⟩
  · exact .inl (.inl hi)
  · exact .inr hp
  · obtain ⟨k, hk⟩ := hm aid b base hb
    exact .inl (.inr ⟨_, rfl, by simp [hk]⟩)
  · refine .inl (.inr ⟨_, rfl, ?_⟩)
    simp [Mem.meta?, h0]

end ArgCase

/-- **The lock for a call of `f` with any related arguments, F4**: `FnF4Lock.lock_call_F4`
without its integer-parameter premise, which only made the argument clauses of `R_F4_callee_entry`
vacuous. They are premises here (`ArgsLiveF4`, `ArgvOnly4`, `LocalsInLogG`, `NoFrag4`); `call_key_ptr`
discharges them for pinned pointer arguments at the entry map. -/
theorem lock_call_F4_ptr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (dt : dtyp) (hdt : TyRel dt fn.ty.ret) (a : List (dtyp × dvalue)) (vs : List Val) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (s1 : St) (μ0 : MemMap),
      ArgsRel μ0.ι a fn.ty.params vs →
      FunTable q F s0.2.2 →
      s1.active = [] → s1.acts = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (callPos df b0 s0 a) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      (∀ n, o.int n ≠ 1) →
      ArgsLiveF4 μ0 (callPos df b0 s0 a) s1.mem a vs →
      ArgvOnly4 μ0 (Equiv.Corr.argvOf df) (callPos df b0 s0 a) s1.mem →
      LocalsInLogG q (callPos df b0 s0 a) (Equiv.Corr.argvOf df) →
      Equiv.Sim.InstrF4Mem.NoFrag4 μ0 s1 (Equiv.Corr.argvOf df) (locals (callPos df b0 s0 a).st) →
      s1.os.started = false →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (callPos df b0 s0 a) (entryV df b0 dt a s0) (GlueF4.entryL4 m o f fn vs s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl := by
  intro o F s0 s1 μ0 hA hT hact hacts hM hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hLO hAL hAO hLG hNF hos
  refine ⟨R_F4 q ws m F s0.2.2 o, ?_, blockLockF4_of_sim q ws m F s0.2.2 o hC hD hL hLO⟩
  exact R_F4_callee_entry q ws m F s0.2.2 o μ0 hC hT hf hdf hb0 dt hdt a vs hA s0 rfl s1
    (fun x hx => by rw [hact] at hx; exact absurd hx List.not_mem_nil) hM
    (inF4L_attrs hL hf) hAF hG hGLog hLib _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim)
    (fun _ b _ k fam _ hk hs => (hNH b k fam hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [callPos] at h,
      fun _ _ h => by simp [callPos] at h⟩ hGL hPd hLG hMLG hCG hNF (actsF4_nil hacts) hBK hos

/-- **The per-oracle key of `equiv_F4_call_ptr`**: `FnF4Glue.call_key` for `PtrCall` functions with
pinned arguments. The lock's argument clauses come from `args_case` (each argument is an integer,
poison, a pointer into a mapped allocation or a null-block pointer) and from the entry map: every
allocation `μ0` maps is a global's block `j + 1` (`memInv_init_F4_call_back`), alive, visible,
unpadded and in `logG`. The call's entry is `GlueF3.callL_eqR` (`entryOKr`/`ArgsOKr`, pointer
arguments). -/
theorem call_key_ptr (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : PtrCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hpin : PtrArgsPinned a vs) (hrun : RunHypF4Call p dt f a) (o : Orc) (ho : LibOk m "" o) :
    ∃ μ0, EntryMap p m o μ0 ∧ (∃ oV, ObsV (runVCall p dt f a) oV ∧
      Agree (CallRet μ0 dt) oV (ObsL (LLVM2Lean.IR.runAt {} m g vs o))) ∧
      ∀ (sV : FusedS) (v : dvalue) (l : List LLVM2Lean.IR.Event) (w : LLVM2Lean.IR.Val)
        (st : LLVM2Lean.IR.St), VEndsAt (runVCall p dt f a) sV v →
        LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st) →
        ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w := by
  letI : Who := Who.main
  have hD := Equiv.Corr.lower_F4 p hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F4 p hp
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : Equiv.Corr.InF4L m := Equiv.Corr.inF4L_of_corrP hD hp hi hc
  obtain ⟨df, w, hdf, -, hfr, hwf⟩ := Equiv.Whole.Scope.of_corrWith hcw hfn
  obtain ⟨b0, hb0⟩ := Equiv.Whole.EntryF1.entry_b0 hfr hwf
  have hdfmem : df ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hdf
  have hname : fn.name = f := by
    have := Array.of_findIdx?_eq_some (p := fun g : Func => g.name == f) hg
    rw [hfn] at this
    simpa using this
  have hn : dc_name (df_prototype df) = Name (string.ofString f) := by rw [hfr.name, hname]
  obtain ⟨hra, hpa, hfa⟩ := Equiv.Whole.RelF4.inF4D_hA hD df hdfmem
  have hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true := by
    rw [hfr.cconv]; rfl
  -- LLVM2Lean's entry and the entry map at `o`
  obtain ⟨sL, hi0, hh, hact, hacts, hAF, hNS⟩ := Equiv.Whole.FnF4LEnt.lent_F4 p m hp hc o
  obtain ⟨s0V, hVp⟩ := Equiv.Whole.FnF4VEnt.vPreCall_exists p m hp hc
  obtain ⟨μ0, hMI, hSB, hNC, hPFC, hVAB, hNS', hPG, hGR, hGB, hpad, hback⟩ :=
    Equiv.Ops.MemInvInitF4.memInv_init_F4_call_back hM hba hVp (globalsLow_call hM hba hVp hD) o sL hi0
  have hEM : EntryMap p m o μ0 := ⟨s0V, sL, hVp, hi0, hMI, hGR, hGB, hpad⟩
  have hAr : ArgsRel μ0.ι a fn.ty.params vs := hA o μ0 ho hEM
  have hlen : (df_args df).length = a.length := by rw [hfr.len]; exact hAr.2.1.trans hAr.1.symm
  -- Vellvm's entry
  obtain ⟨F, fv, s0, h1, hfv, hchk, hFT, hLT, -, -, hPins, -, hReach⟩ :=
    Equiv.Whole.FnF4VEnt.vent_F4 p m hp hc dt f a df b0 hdfmem hn hb0 hlen
  have e0 : s0V = s0 := vPreCall_det hVp hPins.1
  subst e0
  -- the lock's memory premises
  have hMF3 := Equiv.Ops.MemF3InitF4.memF3_of_initF4 hMI hSB hNC hPFC hVAB hNS' hPG
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ :=
    Equiv.Ops.MemInvInitF4.initModule_run_inv (Equiv.Ops.MemInvInitF4.heval_of hM) hi0
  have hKm := Equiv.Ops.MemF3InitF4Live.globalsMeta_init hG hF hI
  have hGL := Equiv.Ops.MemF3InitF4Live.globalsLive_of_blk hM hGR hGB hKm hpad
    (Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4 hp hc)
  have hLog : Equiv.Whole.GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0V.2.2 sL.mem :=
    ⟨Equiv.Ops.MemInvInitF4.globalsLog_of_blk hM (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp)
      (Equiv.Whole.GlueF4.globalsNoTail_of_inF4D hD) hGB,
     globalsAligned_of_vpreCall hM hba hVp, Equiv.Ops.MemInvInitF4.globalsAidInj_of_blk hGB⟩
  have hCG := Equiv.Whole.EntryConjF4.constGlobals_of_cbgE
    (Equiv.Ops.MemF3InitF4Const.constBlocksGlobal_of_init hM hMI.rel.inj hGB
      (Equiv.Ops.MemF3InitF4Const.const_init hG hF hI))
  obtain ⟨-, -, hnf⟩ := Equiv.Ops.MemInvInitF4.side_L hM hG hF hI
  have hMLG : Equiv.Whole.GlueF4.MemInLogG (Equiv.Corr.lower p) (Equiv.Whole.FnF4VEnt.callPos df b0 s0V a) :=
    Equiv.Whole.EntryConjF4.memInLogG_of_glob (μ := μ0) (mem := sL.mem) (fun _ => rfl) hMI.rel rfl
      (Equiv.Whole.EntryConjF4.globHyp_of_blk hGB hKm (fun i _ _ o q j as => hnf _ o q j as))
  have hNFG := Equiv.Whole.NoFrag4Call.noFragG_of_initModule hM hi0
  have hBK := Equiv.Whole.BlockSane4Entry.blockSane4_entry_main0 hp hc hi0 μ0
  have hNH := (Equiv.Ops.noHeap_initModule_run m hi0).2
  -- the argument clauses: every argument is an integer, poison, or a pinned pointer, and every
  -- allocation `μ0` maps is a global's block
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4 hp hc
  have hlenG := Equiv.Ops.MemInvInitF4.Forall2_length hM.globals
  have hgaid : ∀ aid b base, μ0.ι.blockOf aid = some (b, base) → ∃ k, sL.mem.meta? b = some k ∧
      (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
      ∀ o, μ0.pad b o = false := by
    intro aid b base hb
    obtain ⟨j, hj, rfl⟩ := hback aid b base hb
    have hj' : j < m.globals.toList.length := hlenG ▸ hj
    obtain ⟨k, hk, hkind, hlive, hhid⟩ := hKm j _ (List.getElem?_eq_getElem hj')
    exact ⟨k, hk, hkind, hlive, hhid, fun o => by
      rw [hpad]; exact Equiv.Ops.MemF3InitF4Live.padF4_false hnp _ o⟩
  obtain ⟨hAa, hAv⟩ := args_case hAr hsc.1 hpin
  have hAL : Equiv.Whole.RelF4.ArgsLiveF4 μ0 (Equiv.Whole.FnF4Lock.callPos df b0 s0V a) sL.mem a vs := by
    refine ⟨fun x hx q hq => ?_, fun u hu => ?_, fun x hx aid ha => ?_⟩
    · obtain ⟨u, hcs⟩ := hAa x hx; exact hcs.ptrs q hq
    · obtain ⟨v, hcs⟩ := hAv u hu; exact hcs.noprov
    · obtain ⟨u, hcs⟩ := hAa x hx
      obtain ⟨b, base, hb⟩ := hcs.aid aid ha
      obtain ⟨k, hk, hkind, hl, hh, hpd⟩ := hgaid aid b base hb
      exact ⟨fun _ => ⟨b, base, k, hb, hk, hl, hh, hpd⟩, .inl ⟨b, base, k, hb, hk, hkind⟩⟩
  have hAO : Equiv.Whole.RelF4.ArgvOnly4 μ0 (Equiv.Corr.argvOf df)
      (Equiv.Whole.FnF4Lock.callPos df b0 s0V a) sL.mem := by
    intro i v _ _ aid _ hgc
    obtain ⟨b, r, -, hb, -, -⟩ := hgc
    obtain ⟨k, hk, -, hl, hh, hpd⟩ := hgaid aid b r hb
    exact ⟨b, r, k, hb, hk, hl, hh, hpd⟩
  have hLG : Equiv.Whole.RelF4.LocalsInLogG (Equiv.Corr.lower p)
      (Equiv.Whole.FnF4Lock.callPos df b0 s0V a) (Equiv.Corr.argvOf df) := by
    intro i v hv _ aid ha
    obtain ⟨x, hx, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame df a i v hv
    obtain ⟨u, hcs⟩ := hAa x hx
    obtain ⟨b, base, hb⟩ := hcs.aid aid ha
    obtain ⟨j, hj, rfl⟩ := hback aid b base hb
    have hgj : (Equiv.Corr.lower p).m_globals[j]? = some (Equiv.Corr.lower p).m_globals[j] :=
      List.getElem?_eq_getElem hj
    obtain ⟨aid', base', -, -, hf, hb', -⟩ := hGB j _ hgj
    obtain rfl : aid = aid' := hMI.rel.inj.2 aid aid' _ base base' hb hb'
    exact Equiv.Whole.RelF4.logG_of_globalLogE (Equiv.Whole.RelF4.globalLogE_of_ptr
      (List.mem_map_of_mem (List.mem_of_getElem? hgj)) hf rfl)
  have hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ0 sL (Equiv.Corr.argvOf df)
      (locals (Equiv.Whole.FnF4Lock.callPos df b0 s0V a).st) :=
    fun b o q j as hfr => ⟨hNFG b o q j as hfr, fun _ _ _ _ _ _ => absurd hfr (hnf b o q j as)⟩
  obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ :=
    lock_call_F4_ptr (Equiv.Corr.lower p) ws m hcw hD hL df b0 g fn hdf hfn hb0
      dt hdt a vs o F s0V sL μ0 hAr hFT hact hacts hMF3 hAF hNS hNH hPG hLT hGR hGL hLog hMLG hCG hNFG
      hBK hpad ho.1 hAL hAO hLG hNF
      (Equiv.Whole.RelF4.os_of_run (keepsOs_initModule m) hi0 rfl)
  let cvM := entryV df b0 dt a s0V
  let x0 := Equiv.Whole.FnF4Lock.callPos df b0 s0V a
  let clM := Equiv.Whole.GlueF4.entryL4 m o g fn vs sL n0
  let K := retK df dt a Ret
  have hlenvs : vs.length = fn.ty.params.length := hAr.2.1.symm
  have hok : entryOKr {} fn vs {} = true := by
    have hsp := Equiv.Corr.inertAttrsL.meet_speculatable (Equiv.Whole.RelF4.inF4L_attrs hL hfn)
    simp [entryOKr, FnAttrs.unchecked, hsp, hlenvs, hsc.2.2]
  have hrn : rootsNeeded {} fn {} vs = false :=
    Equiv.Whole.RelF3.rootsNeeded_F3 fn vs (Equiv.Whole.RelF4.inF4L_attrs hL hfn)
      (Equiv.Whole.RelF4.hM_of_InF4L hL g fn hfn).1
  have hA' := Equiv.Whole.RelF3.argsOKrP_plainP (m := sL.mem) (Equiv.Whole.RelF4.hM_of_InF4L hL g fn hfn).1
    (vs := vs) (fun u hu => by
      obtain ⟨v, hcs⟩ := hAv u hu
      exact hcs.okr hMI.rel.mapped hMI.wf.nonnull)
  have hcall : (Module.call {} m ⟨.fn g, vs, [], {}⟩).run o sL = restL m o clM :=
    (Equiv.Whole.GlueF3.callL_eqR m o (tys := []) n0 hfn hok hrn hA'
      (NorecOK.of_not_mem (by simp [hact]))).trans
      (Equiv.Whole.GlueF4.restL_entryL4 m o g fn vs sL n0).symm
  have he : interp_mcfg (denote_mcfg F dt fv a) s0V =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt CC_Ccc fv a)) Ret) s0V := by
    rw [bind_ret_r]; rfl
  have h1' := h1
  rw [he] at h1'
  have h0 : TauTo (runVCall p dt f a) (ITree.bind (tv F cvM K) mainK) :=
    h1'.trans (TauTo.bind_left (callee_enter F dt CC_Ccc fv a s0V df b0 hfv hchk hcc hpa hlen hb0 Ret)
      mainK)
  refine ⟨μ0, hEM, ?_⟩
  by_cases hE : ∃ res, Equiv.Whole.GlueF4.EndsF4 (Equiv.Corr.lower p) F m o μ0 x0 cvM clM res
  · obtain ⟨res, hE⟩ := hE
    cases res with
    | ret v w st' s' μ' y wo =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hLr, hEv⟩, hFB, hle, hval, hMF, -⟩ :=
        Equiv.Whole.GlueF4.EndsF4.sem hE
      have hh' : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh
      have hRA := Equiv.Whole.FnF4LEnt.runAt_call_ret hi0 (hcall.trans hLr) hh'
      -- Vellvm's call reaches `Ret (retSt s0V st' fm, v)`
      have hTr : TauTo (ITree.bind (VRun (mcfg_ctx F) (K (.inr v)) st') mainK)
          (ITree.Ret (retSt s0V st' fm, v) : V.Tree) := by
        refine (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
          dt a s0V st' v fm hra hfa hfm hls Ret) mainK).trans (.of_eq ?_)
        show ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK = _
        rw [VRun_ret, bind_ret_l]
        simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
          interp_ret, interp_state_ret]
      have hOut : Equiv.Whole.GlueF4.OutTo (runVCall p dt f a) wo
          (ITree.Ret (retSt s0V st' fm, v) : V.Tree) :=
        Equiv.Whole.GlueF4.OutTo.post (Equiv.Whole.GlueF4.OutTo.pre h0
          (Equiv.Whole.GlueF4.OutTo.bind_left (hV K) mainK)) hTr
      refine ⟨⟨.fin wo (.ret v), ?_, ?_⟩, ?_⟩
      · have h := Equiv.Whole.GlueF4.ObsV_OutTo hOut (o := {}) (e := .ret v) (by simp)
        rwa [Equiv.Whole.GlueF4.Out.append_empty'] at h
      · rw [hRA]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree]
        exact ⟨trivial, μ', hle, hval⟩
      · intro sV v' l' w' st hVE hLE
        obtain ⟨rfl, rfl⟩ := vEndsAt_of_outTo hOut hVE
        rw [hRA] at hLE
        cases hLE
        exact ⟨μ', hle, (hMF fm hfm).inv.rel, hval⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV, l, hLr, hEv⟩ := Equiv.Whole.GlueF4.EndsF4.sem hE
      have hRA := Equiv.Whole.FnF4LEnt.runAt_call_err hi0 (hcall.trans hLr)
      refine ⟨⟨.fin wo .ub, ?_, ?_⟩, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        have h := Equiv.Whole.GlueF4.ObsV_OutTo (Equiv.Whole.GlueF4.OutTo.bind_left (hV K) mainK) hu
        rwa [Equiv.Whole.GlueF4.Out.append_empty'] at h
      · rw [hRA]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree, and_self]
      · intro sV v' l' w' st _ hLE
        rw [hRA] at hLE
        cases hLE
  · let P := Reach4Call p dt f a F
    have hPs : ∀ {x y}, P x → Equiv.Whole.GlueF4.VSteps4 (Equiv.Corr.lower p) F x y → P y :=
      fun ⟨fv', a', s0', x0', ht, hEn, hs, hp'⟩ hab => ⟨fv', a', s0', x0', ht, hEn, hs.trans hab, hp'⟩
    have hPx : ∀ {x} (cv : SegV), P x → ¬ Equiv.Whole.GlueF4.ExcusedV4 (Equiv.Corr.lower p) F x cv := by
      intro x cv hx ⟨y, hxy, _, hb⟩
      have hy := hPs hx hxy
      rcases hb with hb | hb | hb | hb | hb | hb
      · exact hrun.1 F y hy hb
      · exact hrun.2.1 F y hy hb
      · exact hrun.2.2.1 F y hy hb
      · exact hrun.2.2.2.1 F y hy hb
      · exact hrun.2.2.2.2.1 F y hy hb
      · exact hrun.2.2.2.2.2 F y hy hb
    have hN0 : Equiv.Whole.GlueF4.NoEndF4 (Equiv.Corr.lower p) F m o R P μ0 x0 cvM clM :=
      ⟨hR0, hReach, hE⟩
    obtain ⟨d, hd, hdok, hdV⟩ :=
      Equiv.Whole.GlueF4.noEndF4_div hRs hPs hPx (Equiv.Whole.GlueF4.libOk_not_excusedL4 ho) hN0
    obtain ⟨c, hc', hlim⟩ := hdV K mainK
    obtain ⟨c', hc'', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc'
    have hRA := Equiv.Whole.FnF4LEnt.runAt_call_div hi0 (hcall.trans hd)
    refine ⟨⟨.div c', hc'', ?_⟩, ?_⟩
    · rw [hRA]
      exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩
    · intro sV v' l' w' st _ hLE
      rw [hRA] at hLE
      cases hLE

/-- **F4, per call, integer and pointer parameters**: `FnF4Ptr.equiv_F4_call_ptr`'s
statement, word for word, proved from `call_key_ptr` as `FnF4Glue.equiv_F4_call` from `call_key`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0 (`fvm-v0.6.0`). -/
theorem equiv_F4_call_ptr (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : PtrCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hpin : PtrArgsPinned a vs) (hrun : RunHypF4Call p dt f a) :
    E1okCall p m dt f a vs := by
  obtain ⟨-, -, ⟨oV, hV, -⟩, -⟩ :=
    call_key_ptr p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hpin hrun Orc.zero (libOk_zero m "")
  refine ⟨g, hg, oV, hV, fun o ho => ?_⟩
  obtain ⟨μ0, hEM, ⟨oV', hV', hag⟩, -⟩ :=
    call_key_ptr p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hpin hrun o ho
  rw [ObsV.unique hV hV']
  exact ⟨μ0, hEM, hag⟩

/-- **F4, per call, integer and pointer parameters, final memory**:
`FnF4Ptr.equiv_F4_call_ptr_mem`'s statement, word for word, proved from `call_key_ptr`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0 (`fvm-v0.6.0`). -/
theorem equiv_F4_call_ptr_mem (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : PtrCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hpin : PtrArgsPinned a vs) (hrun : RunHypF4Call p dt f a)
    (o : FVM.Orc) (ho : LibOk m "" o)
    {sV : FusedS} {v : dvalue} (hV : VEndsAt (runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event} {w : LLVM2Lean.IR.Val} {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st)) :
    ∃ μ0, EntryMap p m o μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w := by
  obtain ⟨μ0, hEM, -, hmem⟩ := call_key_ptr p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hpin hrun o ho
  exact ⟨μ0, hEM, hmem sV v l w st hV hL⟩

end Equiv.Whole.FnF4PtrGlue
