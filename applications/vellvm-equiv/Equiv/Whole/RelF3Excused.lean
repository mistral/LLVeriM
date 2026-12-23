import Equiv.Whole.RelF3
import Equiv.Sim.InstrF3

/-!
# `excusedI3_bad`, an excused F3 instruction is a `Bad` position

`instr_sim3`'s excused alternative (G4) is `InstrF3.ExcusedI3 μ σ s.mem l vi` at the input state.
`walk_step3` (`RelF3Lock`) needs `ExcusedV q F x cv` instead: a `Bad` position reachable from `x`.
`excusedI3_bad` bridges the two at the walk position `y` whose head is `vi`. Case map:
* `MemBoundFails` → `BadBound` (`memBoundFails_bad`; F3's `alloca` count is 1);
* a `load`/`store` excused at its block (`AccessExcused` → `BlockExcused`, `access_bad`):
  offset out of `[0, 2^64)` → `BadRange`/`BadAllocEnd`; misaligned for LLVM2Lean (D-0009) →
  `BadAlign` (`LogMatch`'s alignment clause); past Vellvm's size (D-0026) → `BadAllocEnd`; dead,
  hidden, read-only or function block → impossible (`live_logged`: the pointer is a local's,
  `LocalsLive` makes its block a live logged stack block); zero bytes → impossible (`memTyD`);
* Vellvm's `align` check (D-0050, `VAlignFails`): through a logged allocation → `BadAlign`
  (`RunHypF3.ptrAligned_of_log`); through the empty provenance → not excused (R2: `VAlignFails`
  asks `p.2 ≠ some []`; UB on both sides, `CodeSim3`'s UB-both alternative);
* a flagged `gep` (`GepExcused`): base outside `(0, 2^63)` → impossible (`VAddrBound`); out of
  LLVM2Lean's object at `k.size` → `BadInbounds` at Vellvm's `le.size ≤ k.size`
  (`size_le_block`, `gepInObject_mono`).

Named premises (no `sorry`): `StackAlignPos` (LLVM2Lean's stack blocks have a positive alignment),
`LogAlignPos` (`Corr.alignOk_pos`), `LogAligned` (`RunHypF3.reach_logAligned`).
-/

namespace Equiv.Whole.RelF3Excused

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory
open Equiv.Whole.RunHypF3 (VPos Bad BadAccess BadRange BadAllocEnd BadAlign BadBound BadInbounds
  headAccess EvalTo ptrOf LogE)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

mutual
/-- `memTyD` is stricter than `LayoutMemTy.byteTy`. -/
theorem byteTy_of_memTyD : (dt : dtyp) → Equiv.Corr.memTyD dt = true →
    Equiv.Ops.LayoutMemTy.byteTy dt = true
  | .DTYPE_Base b, h => by
      cases b <;> simp_all [Equiv.Corr.memTyD, Equiv.Ops.LayoutMemTy.byteTy]
  | .DTYPE_Array true n t, h => by
      cases t with
      | DTYPE_Base b =>
        cases b <;> simp_all [Equiv.Corr.memTyD, Equiv.Ops.LayoutMemTy.byteTy]
        omega
      | _ => simp [Equiv.Corr.memTyD] at h
  | .DTYPE_Array false n t, h => by
      simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h
      simp only [Equiv.Ops.LayoutMemTy.byteTy]
      exact byteTy_of_memTyD t h.2
  | .DTYPE_Struct false ts, h => by
      simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h
      simp only [Equiv.Ops.LayoutMemTy.byteTy]
      exact byteTyL_of_memTyDL ts h.2
  | .DTYPE_Struct true _, h => by simp [Equiv.Corr.memTyD] at h
theorem byteTyL_of_memTyDL : (ts : List dtyp) → Equiv.Corr.memTyDL ts = true →
    Equiv.Ops.LayoutMemTy.byteTyL ts = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Equiv.Corr.memTyDL, Bool.and_eq_true] at h
      simp only [Equiv.Ops.LayoutMemTy.byteTyL, Bool.and_eq_true]
      exact ⟨byteTy_of_memTyD t h.1, byteTyL_of_memTyDL ts h.2⟩
end

/-- An F3 memory type (`memTyD`) has a positive store size. -/
theorem memTyD_storeSize_pos {dt : dtyp} (h : Equiv.Corr.memTyD dt = true) :
    0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by
  have hb := byteTy_of_memTyD dt h
  obtain ⟨t, h1, h2, -, -, -⟩ := Equiv.Ops.LayoutMemTy.good dt hb
  have ht : TyRel dt t := Equiv.Bridge.toTy?_eq_some_iff.mp h1
  rw [h2.1]
  exact Equiv.Corr.memTyL_storeSize_pos (Equiv.Corr.tyRel_memTyL ht h)

/-- **`MemBoundFails` is `BadBound`** (same request, same alignment, at the state before the
allocation): F3's `alloca` has no `num_elements` (`allocaAnnD`), so the count is `1` on both. -/
theorem memBoundFails_bad (F : Equiv.Whole.RunHypF3.FTab) {y : VPos} {vi post} {defs ha}
    (hc : y.top.code = vi :: post) (hF : Equiv.Corr.instrOkD3 false defs ha vi.1 = true)
    (hE : Equiv.Sim.InstrF3.MemBoundFails y.st.1 (Equiv.Sim.VInstr.locals y.st) vi) : BadBound F y := by
  obtain ⟨⟨iid, i⟩, md⟩ := vi
  cases iid <;> cases i <;> simp only [Equiv.Sim.InstrF3.MemBoundFails] at hE
  rename_i id t anns
  simp only [Equiv.Corr.instrOkD3, Bool.and_eq_true] at hF
  have hnone := Equiv.Corr.count_none_of_allocaAnnD hF.2
  obtain ⟨n, hn, hfail⟩ := hE
  simp only [Equiv.Sim.InstrF3.allocaCountV, hnone, Option.some.injEq] at hn
  subst hn
  refine ⟨id, t, anns, md, post, 1, hc, ?_, ?_⟩
  · simp only [Equiv.Whole.RunHypF3.AllocaCount, hnone]
  · intro hok
    obtain ⟨_, h2, h3, h4⟩ := hok
    simp only [Equiv.Whole.RunHypF3.nextAddr, Equiv.Bridge.Num.N_ofNat_toNat] at h4
    have e1 : ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat =
        (1 : N).toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat :=
      Equiv.Bridge.Num.N_mul_toNat _ _
    rw [e1] at h2 h4
    have e2 : Equiv.Ops.LiveBound.VLive y.st.1 = Equiv.Whole.RunHypF3.vlive y.st.1 := rfl
    have e3 : Equiv.Ops.LiveBound.BV = Equiv.Whole.RunHypF3.BV := rfl
    rw [e2, e3] at hfail
    rcases hfail with h | h | h <;> omega

theorem canon_ne_ptr (dt : dtyp) (vs : List dvalue) (p : Equiv.Bridge.VPtr) :
    canonicalize_agg dt vs ≠ Equiv.Ops.vptr p := by
  unfold canonicalize_agg
  split
  · simp [Equiv.Ops.vptr]
  · split <;> simp [Equiv.Ops.vptr]

/-- **An F3 atom whose value is a pointer is a local or has the empty provenance** (`atomD3`:
`null` and `zeroinitializer` at `ptr` are `(0, some [])`; the other atoms are not pointers). -/
theorem atom_ptr_cases {l : local_env} {e : exp dtyp} {p : Equiv.Bridge.VPtr}
    (h : Equiv.Sim.InstrF3.atomVal3 l (some Equiv.Ops.ptrT) e = some (Equiv.Ops.vptr p)) :
    (∃ x, e = EXP_Ident (ID_Local x) ∧ Maps.lookup x l = some (Equiv.Ops.vptr p)) ∨
      p.2 = some [] := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Local x => exact Or.inl ⟨x, rfl, h⟩
    | ID_Global g => simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] at h
  | EXP_Null =>
    simp only [Equiv.Sim.InstrF3.atomVal3, Option.some.injEq, Equiv.Ops.vptr] at h
    cases h; right; simp [Vellvm.Semantics.Interfaces.Pointer.null,
      Vellvm.Semantics.Interfaces.Provenance.nil_prov]
  | EXP_Zero_initializer =>
    simp only [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Ops.ptrT,
      default_dvalue_of_dtyp, default_dvalue_base_of_dtyp_base] at h
    change some (Equiv.Ops.vptr null) = some (Equiv.Ops.vptr p) at h
    simp only [Option.some.injEq, Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq,
      dvalue_base.DVALUE_Pointer.injEq] at h
    subst h; right; simp [Vellvm.Semantics.Interfaces.Pointer.null,
      Vellvm.Semantics.Interfaces.Provenance.nil_prov]
  | EXP_Struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs =>
    simp only [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Option.map_eq_some_iff] at h
    obtain ⟨a, -, h⟩ := h
    first
    | exact absurd h (canon_ne_ptr _ _ _)
    | simp [Equiv.Ops.vptr] at h
  | EXP_Integer n =>
    simp only [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal,
      denote_int_syntax_as_int] at h
    simp at h
  | EXP_Bool b =>
    cases b <;> simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] at h
  | EXP_Undef | EXP_Poison =>
    simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal,
      poison_of_dtyp, dtyp_is_empty, Equiv.Ops.ptrT] at h
  | _ =>
    simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] at h

/-- **An F3 atom whose value is a pointer with one allocation is a local.** -/
theorem atom_ptr_local {l : local_env} {e : exp dtyp} {p : Equiv.Bridge.VPtr} {aid : N}
    (h : Equiv.Sim.InstrF3.atomVal3 l (some Equiv.Ops.ptrT) e = some (Equiv.Ops.vptr p))
    (hp : p.2 = some [aid]) :
    ∃ x, e = EXP_Ident (ID_Local x) ∧ Maps.lookup x l = some (Equiv.Ops.vptr p) := by
  rcases atom_ptr_cases h with h | h
  · exact h
  · rw [hp] at h; simp at h

/-- An F3 atom evaluates to its `atomVal3` value (`InstrF3.VRun_atom3`). -/
theorem evalTo_atom3 {F : Equiv.Whole.RunHypF3.FTab} {t : Option dtyp} {e : exp dtyp}
    {s : FusedS} {v : dvalue}
    (h : Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals s) t e = some v) : EvalTo F t e s v :=
  fun r _ k => Equiv.Sim.InstrF3.VRun_atom3 r t e k s v h

/-- `mapM` of atoms: one value per index, each the index's `atomVal3`. -/
theorem mapM_atoms {l : local_env} :
    ∀ {idxs : List (dtyp × exp dtyp)} {vs : List dvalue},
      idxs.mapM (fun (t, x) => Equiv.Sim.InstrF3.atomVal3 l (some t) x) = some vs →
      idxs.length = vs.length ∧
        ∀ ie w, (ie, w) ∈ idxs.zip vs → Equiv.Sim.InstrF3.atomVal3 l (some ie.1) ie.2 = some w
  | [], vs, h => by simp at h; subst h; simp
  | (t, x) :: r, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_atoms hws
    refine ⟨by simp [h1], fun ie w' hm => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact hw
    · exact h2 ie w' hm

/-- `mapM` of F3 argument atoms gives `CallPin`'s per-argument `EvalTo`. -/
theorem forall2_evalTo_args {F : Equiv.Whole.RunHypF3.FTab} {s : FusedS} :
    ∀ {args : List ((dtyp × exp dtyp) × List param_attr)} {dvs : List dvalue},
      args.mapM (fun p => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals s) (some p.1.1) p.1.2) = some dvs →
      Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        EvalTo F (some p.1.1) p.1.2 s dv) args dvs
  | [], dvs, h => by simp at h; subst h; exact .nil
  | p :: r, dvs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, rfl⟩ := h
    exact .cons (evalTo_atom3 hw) (forall2_evalTo_args hws)

/-- F3's access alignment (`accessAnnOkD`: an explicit `align` in `{1, 2, 4, 8}`). -/
theorem accAlign_mem {t : dtyp} {anns : List (annotation dtyp)}
    (hok : Equiv.Corr.accessAnnOkD anns = true) :
    Equiv.Sim.InstrF3.accAlign t anns ∈ [1, 2, 4, 8] := by
  obtain ⟨x, hx, hc⟩ := Equiv.Sim.InstrF3.find_align_of_okS hok
  simp only [Equiv.FragX.litInt] at hc
  simp only [Equiv.Sim.InstrF3.accAlign, Equiv.Whole.RunHypF3.accAlign,
    Vellvm.Semantics.Attributes.explicit_alignment, hx, Vellvm.Numeric.Rocqlib.option_map,
    Option.getD_some, Equiv.Bridge.Num.Z_to_N_toNat, Vellvm.Semantics.Attributes.denote_int_syntax]
  simp at hc
  simp
  omega

/-- **An excused access into a live logged stack block is `Bad`** (the `AccessExcused` disjuncts
of `ExcusedRest`, one by one): an offset out of `[0, 2^64)` is `BadRange` (above, the base being
positive) or `BadAllocEnd` (below); an access misaligned for LLVM2Lean's block is `BadAlign`
(`LogMatch`: the block's alignment is a multiple of every `al ∈ {1,2,4,8}` dividing the logged
one); an access ending past Vellvm's size (D-0026) is `BadAllocEnd`. A dead, hidden, read-only or
function block contradicts the live stack block, and a zero-byte access contradicts `hn`. -/
theorem access_bad {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem} {t du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)}
    {addr : Z} {aid : N} {le : LogE} {b : LLVM2Lean.IR.BlockId} {k : LLVM2Lean.IR.BlockMeta}
    {w : Bool}
    (hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, du, e))
    (hv : EvalTo F (some du) e y.st (Equiv.Ops.vptr (addr, some [aid])))
    (hlog : y.log aid = some le) (_hbo : μ.ι.blockOf aid = some (b, le.base))
    (_hk : m.meta? b = some k) (hal : k.live = .alive) (hhid : k.hidden = false)
    (hro : k.readOnly = false) (hst : k.kind = .stack)
    (hsz : le.size.toNat = μ.size aid)
    (hla : ∀ al ∈ [1, 2, 4, 8], al ∣ le.align.toNat → al ∣ k.align)
    (hbase : 0 < le.base.toInt)
    (hacc : Equiv.Sim.InstrF3.accAlign t anns ∈ [1, 2, 4, 8])
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    (hkpos : 0 < k.align)
    (hE : Equiv.Sim.InstrF3.BlockExcused μ aid k (addr.toInt - le.base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
      (Equiv.Sim.InstrF3.accAlign t anns) w) :
    Bad F y := by
  have hp : ptrOf (Equiv.Ops.vptr (addr, some [aid])) = some (addr, aid) := by
    simp [ptrOf, Equiv.Bridge.VPtr.aid?]
  generalize hoff : addr.toInt - le.base.toInt = off at hE
  -- the two range cases
  have hrange : ¬ (0 ≤ off ∧ off < 2 ^ 64) → Bad F y := by
    intro hr
    by_cases h0 : 0 ≤ off
    · refine Or.inl (Or.inl ⟨t, _, du, e, _, addr, aid, hh, hv, hp, ?_⟩)
      intro ⟨_, h2⟩; apply hr; omega
    · refine Or.inl (Or.inr ⟨t, _, du, e, _, addr, aid, le, hh, hv, hp, hlog, ?_⟩)
      simp only [Equiv.Whole.RunHypF3.inAlloc, hoff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inl h0
  rcases hE with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | h | h
  · exact hrange h
  · rw [hal] at h; cases h
  · rw [hhid] at h; cases h
  · by_cases hr : 0 ≤ off ∧ off < 2 ^ 64
    · refine Or.inr (Or.inr (Or.inl ⟨t, _, du, e, _, addr, aid, le, hh, hv, hp, hlog, ?_⟩))
      intro ⟨h1, h2⟩
      apply h
      have hk1 : Equiv.Sim.InstrF3.accAlign t anns ∣ k.align := hla _ hacc h1
      refine ⟨hkpos, Nat.mod_eq_zero_of_dvd hk1, ?_⟩
      rw [BitVec.toNat_ofInt]
      have hoffn : ((off.toNat : Nat) : Int) = off := Int.toNat_of_nonneg hr.1
      have e1 : (off % ((2 ^ 64 : Nat) : Int)).toNat = off.toNat := by
        rw [Int.emod_eq_of_lt hr.1 (by simpa using hr.2)]
      rw [e1]
      apply Nat.mod_eq_zero_of_dvd
      have : (Equiv.Sim.InstrF3.accAlign t anns : Int) ∣ (off.toNat : Int) := by
        rw [hoffn, ← hoff]; exact h2
      exact Int.natCast_dvd_natCast.mp this
    · exact hrange hr
  · rw [hro] at h; cases h
  · refine Or.inl (Or.inr ⟨t, _, du, e, _, addr, aid, le, hh, hv, hp, hlog, ?_⟩)
    simp only [Equiv.Whole.RunHypF3.inAlloc, hoff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  · rw [hst] at h; cases h
  · omega

/-- **A local pointer with one allocation is to a live logged stack block**: `RelF3.LocalsLive`'s
L1/L3 give the log entry or `GlobalAid`; `InstrF3.LocalsLive` (the local is not `argv`) makes the
block a stack block, which excludes `GlobalAid`. -/
theorem live_logged {μ : MemMap} {y : VPos} {ρ ρ' : LLVM2Lean.IR.Env} {m : LLVM2Lean.IR.Mem}
    {ex : Option local_id} {x : local_id} {addr : Z} {aid : N}
    (hLL : Equiv.Whole.RelF3.LocalsLive μ y ρ m)
    (hL : Equiv.Sim.InstrF3.LocalsLive μ m ex (Equiv.Sim.VInstr.locals y.st) ρ')
    (hx : Maps.lookup x (Equiv.Sim.VInstr.locals y.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hne : ex ≠ some x) :
    ∃ le b k, y.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ m.meta? b = some k ∧
      k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack := by
  have hmem : aid ∈ Equiv.Whole.RelF3.dvAids (Equiv.Ops.vptr (addr, some [aid])) := by
    simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]
  rcases hLL.2.2.1 x _ hx aid hmem with ⟨b, r, k, hb, hk, hg⟩ | ⟨le, b, k, hl, hb, hk, ha, hh, hr, hs, -⟩
  · exfalso
    rcases hL.1 x _ hx hne _ .base with ⟨a', aid', b', base', k', hp, hb', hk', hs', -⟩ | h
    · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at hp
      obtain ⟨-, rfl⟩ := hp
      rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, -⟩ := hb'
      rw [hk] at hk'; cases hk'
      rw [hs'] at hg; cases hg
    · simp at h
  · exact ⟨le, b, k, hl, hb, hk, ha, hh, hr, hs⟩

/-- **Vellvm's size of a live mapped stack allocation is at most LLVM2Lean's block size**
(`MemRel.bytesL`/`bytesV`: Vellvm's last byte is in the block, since a byte past `k.size` is only
allowed in a function block). -/
theorem size_le_block {μ : MemMap} {σ : Equiv.Bridge.VState} {m : LLVM2Lean.IR.Mem} {aid : N}
    {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta}
    (hR : Equiv.Bridge.MemRel μ σ m) (hb : μ.ι.blockOf aid = some (b, base))
    (hk : m.meta? b = some k) (ha : k.live = .alive) (hs : k.kind = .stack) :
    μ.size aid ≤ k.size := by
  rcases Nat.eq_zero_or_pos (μ.size aid) with h0 | hpos
  · omega
  obtain ⟨mb, hrd⟩ := hR.bytesL aid b base k (μ.size aid - 1) hb hk ha (by omega)
  rcases hR.bytesV _ mb _ hrd with ⟨aid0, h1, h2⟩ | ⟨aid0, b0, base0, k0, h1, hb0, hk0, -, -, hc, -⟩
  · cases h1; exact absurd h2 (Equiv.Bridge.VOnly.not_mapped hb)
  · cases h1
    rw [hb] at hb0; simp only [Option.some.injEq, Prod.mk.injEq] at hb0
    obtain ⟨rfl, rfl⟩ := hb0
    rw [hk] at hk0; cases hk0
    have he : (Z.ofInt (base.toInt + ((μ.size aid - 1 : Nat) : Int))).toInt - base.toInt =
        ((μ.size aid - 1 : Nat) : Int) := by rw [Z.toInt_ofInt]; omega
    have hc := hc ha
    rw [he, Int.toNat_natCast] at hc
    split at hc
    · omega
    · rw [hs] at hc; cases hc

/-- `gepInObject` is monotone in the object's size. -/
theorem gepInObject_mono {nuw z : Bool} {off : Int} {s s' : Nat} {steps : List (Z × Z)}
    (hs : s ≤ s') (h : Equiv.Whole.RunHypF3.gepInObject nuw z off s steps = true) :
    Equiv.Whole.RunHypF3.gepInObject nuw z off s' steps = true := by
  unfold Equiv.Whole.RunHypF3.gepInObject at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.or_eq_true] at *
  rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact Or.inl h
  · refine Or.inr ⟨⟨⟨h1, by omega⟩, fun x hx => ⟨(h3 x hx).1, by have := (h3 x hx).2; omega⟩⟩, ?_⟩
    rcases h4 with h4 | h4
    · exact Or.inl h4
    · exact Or.inr fun x hx => ⟨(h4 x hx).1, by have := (h4 x hx).2; omega⟩

/-- **Stack blocks have a positive alignment**: the one definition is `GlueF3.StackAlignPos`
(AlignInv's); this name is used below. -/
abbrev StackAlignPos : MemMap → LLVM2Lean.IR.Mem → Prop := Equiv.Whole.GlueF3.StackAlignPos

/-- **The log's alignments are positive**: the one definition is `GlueF3.LogAlignPos`
(`Corr.alignOk_pos`); this is an abbrev. -/
abbrev LogAlignPos : (N → Option LogE) → Prop := Equiv.Whole.GlueF3.LogAlignPos

/-- **The address operand `e`'s allocation, when it is a local's, is a live logged stack block**:
what `access_case_of`/`gep_case_of` read from the walk's invariants. F3 gives it for every
non-`argv` local (`live_logged`); F4 at a local holding a stack pointer (`RelF4Walk`). -/
def StackAt (μ : MemMap) (y : VPos) (m : LLVM2Lean.IR.Mem) (e : exp dtyp) : Prop :=
  ∀ x addr aid, e = EXP_Ident (ID_Local x) →
    Maps.lookup x (Equiv.Sim.VInstr.locals y.st) = some (Equiv.Ops.vptr (addr, some [aid])) →
    ∃ le b k, y.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ m.meta? b = some k ∧
      k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack

theorem stackAt_of_live {μ : MemMap} {y : VPos} {ρ ρ' : LLVM2Lean.IR.Env} {m : LLVM2Lean.IR.Mem}
    {ex : Option local_id} {e : exp dtyp}
    (hLL : Equiv.Whole.RelF3.LocalsLive μ y ρ m)
    (hL : Equiv.Sim.InstrF3.LocalsLive μ m ex (Equiv.Sim.VInstr.locals y.st) ρ')
    (hxa : Equiv.Sim.InstrF3.NotArgv ex e) : StackAt μ y m e :=
  fun x _ _ hx hlx => live_logged hLL hL hlx (fun h => hxa x h hx)

/-- **An excused `load`/`store` is `Bad`**: `ExcusedRest`'s access disjuncts at the head access of
`y`. An empty-provenance pointer is not `VAlignFails` (its `p.2 ≠ some []`, R2): that case is UB on
both sides, in `CodeSim3`'s UB-both alternative. -/
theorem access_case_of {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem}
    {t : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {w : Bool}
    (hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e))
    (hmt : Equiv.Corr.memTyD t = true) (hok : Equiv.Corr.accessAnnOkD anns = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m)
    (hP0 : ∀ i v, Maps.lookup i (Equiv.Sim.VInstr.locals y.st) = some v →
      ∀ p ∈ Equiv.Whole.RelF3.dvPtrs v, (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hLM : Equiv.Whole.RelF3.LogMatch μ y m) (hS : StackAt μ y m e)
    (hkpos : StackAlignPos μ m) (hlpos : LogAlignPos y.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned y.log)
    (hE : ∃ a, Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = 0 ∨
          Equiv.Sim.InstrF3.AccessExcused μ m a
            (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
            (Equiv.Sim.InstrF3.accAlign t anns) w ∨
          Equiv.Sim.InstrF3.VAlignFails a anns)) :
    Bad F y := by
  have hn := memTyD_storeSize_pos hmt
  obtain ⟨a, ha, hE⟩ := hE
  -- the logged live stack block of a one-allocation pointer
  have hblk : ∀ addr aid, a = Equiv.Ops.vptr (addr, some [aid]) →
      ∃ le b k, y.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ m.meta? b = some k ∧
        k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack := by
    intro addr aid hav
    subst hav
    obtain ⟨x, hx, hlx⟩ := atom_ptr_local ha rfl
    exact hS x addr aid hx hlx
  rcases hE with h0 | ⟨addr, aid, b, base, k, rfl, hb, hk, hBE⟩ | ⟨al, p, hal, hap, hfail, hpe⟩
  · omega
  · obtain ⟨le, b', k', hl, hb', hk', hal', hhid, hro, hst⟩ := hblk addr aid rfl
    rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hk] at hk'; cases hk'
    obtain ⟨b2, k2, hb2, hk2, hsz, hla⟩ := hLM aid le hl
    rw [hb] at hb2; simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, -⟩ := hb2
    rw [hk] at hk2; cases hk2
    exact access_bad hh (evalTo_atom3 ha) hl hb hk hal' hhid hro hst hsz hla
      (hM.vab.base aid b le.base k hb hk).1 (accAlign_mem hok) hn (hkpos aid b le.base k hb hk hst) hBE
  · -- Vellvm's `align` check fails: by the provenance
    subst hap
    rcases atom_ptr_cases ha with ⟨x, hx, hlx⟩ | hnil
    · rcases hP0 x _ hlx p (by simp [Equiv.Whole.RelF3.dvPtrs]) with hp1 | hp2
      · obtain ⟨aid, hpa⟩ := hp1
        obtain ⟨le, -, -, hl, -⟩ := hblk p.1 aid (by cases p; simp_all [Equiv.Ops.vptr])
        refine Or.inr (Or.inr (Or.inl ?_))
        refine ⟨t, _, _, e, _, p.1, aid, le, hh, evalTo_atom3 ha, ?_, hl, ?_⟩
        · obtain ⟨pa, pp⟩ := p
          simp only at hpa; subst hpa
          simp [ptrOf, Equiv.Bridge.VPtr.aid?]
        · intro hc
          have hk : Equiv.Whole.RunHypF3.accAlign t anns =
              Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al) := by
            simp [Equiv.Whole.RunHypF3.accAlign, Vellvm.Semantics.Attributes.explicit_alignment, hal,
              Vellvm.Numeric.Rocqlib.option_map]
          have := Equiv.Whole.RunHypF3.ptrAligned_of_log p _ le (hLA aid le hl) (hlpos aid le hl) hc
          rw [hk, hfail] at this; cases this
      · exact absurd hp2 hpe
    · exact absurd hnil hpe

/-- **An excused flagged `getelementptr` is `BadInbounds`**: `GepExcused`'s base-bound disjunct
contradicts `VAddrBound`, and LLVM2Lean's object condition failing at the block size `k.size` fails
at Vellvm's smaller size `le.size` (`size_le_block`, `gepInObject_mono`): `BadInboundsLog`.
G3's disjunct (`inbounds` off a nonzero null-provenance address) is `BadInboundsNull` as is. -/
theorem gep_case_of {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem}
    {id : raw_id} {fl : gep_flags} {t : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : y.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (Equiv.Ops.ptrT, e) idxs)), md) :: c)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m)
    (hLM : Equiv.Whole.RelF3.LogMatch μ y m) (hS : StackAt μ y m e)
    (hE : ∃ a vs, Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some Equiv.Ops.ptrT) e = some a ∧
        idxs.mapM (fun (t, x) => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some t) x) = some vs ∧
        Equiv.Sim.InstrF3.GepExcused μ m fl t a vs) :
    BadInbounds F y := by
  obtain ⟨a, vs, ha, hvs, hGE⟩ := hE
  rcases hGE with ⟨hfl, addr, aid, b, base, k, steps, rfl, hb, hk, hst, hG⟩ |
    ⟨hin, hz, addr, steps, rfl, hne, hst⟩
  rotate_left
  · -- G3: `inbounds` off a nonzero null-provenance address is `BadInboundsNull`.
    obtain ⟨hlen, hzip⟩ := mapM_atoms hvs
    exact Or.inr ⟨id, fl, t, Equiv.Ops.ptrT, e, idxs, md, c, addr, vs, steps, hc, hin,
      evalTo_atom3 ha, hne, hlen, fun ie w hm => evalTo_atom3 (hzip ie w hm), hst, hz⟩
  obtain ⟨x, hx, hlx⟩ := atom_ptr_local ha rfl
  obtain ⟨le, b', k', hl, hb', hk', hal, -, -, hstk⟩ := hS x addr aid hx hlx
  rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [hk] at hk'; cases hk'
  obtain ⟨b2, k2, hb2, hk2, hsz, -⟩ := hLM aid le hl
  have hle := size_le_block hM.inv.rel hb hk hal hstk
  obtain ⟨hlen, hzip⟩ := mapM_atoms hvs
  refine Or.inl ⟨id, fl, t, Equiv.Ops.ptrT, e, idxs, md, c, _, vs, addr, aid, le, steps, hc, hfl,
    evalTo_atom3 ha, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hl, hlen,
    fun ie w hm => evalTo_atom3 (hzip ie w hm), hst, ?_⟩
  rcases hG with hG | hG
  · exact absurd (hM.vab.base aid b le.base k hb hk) hG
  · cases hio : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw
        (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
        (addr.toInt - le.base.toInt) le.size.toNat steps
    · rfl
    · rw [gepInObject_mono (by omega) hio] at hG; cases hG

theorem access_case {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem} {ρ ρ' : LLVM2Lean.IR.Env} {ex : Option local_id}
    {t : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {w : Bool}
    (hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e))
    (hmt : Equiv.Corr.memTyD t = true) (hok : Equiv.Corr.accessAnnOkD anns = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m) (hLL : Equiv.Whole.RelF3.LocalsLive μ y ρ m)
    (hL : Equiv.Sim.InstrF3.LocalsLive μ m ex (Equiv.Sim.VInstr.locals y.st) ρ')
    (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hkpos : StackAlignPos μ m) (hlpos : LogAlignPos y.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned y.log)
    (hE : ∃ a, Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = 0 ∨
          Equiv.Sim.InstrF3.AccessExcused μ m a
            (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
            (Equiv.Sim.InstrF3.accAlign t anns) w ∨
          Equiv.Sim.InstrF3.VAlignFails a anns)) :
    Bad F y :=
  access_case_of hh hmt hok hM hLL.1 hLL.2.2.2 (stackAt_of_live hLL hL hxa) hkpos hlpos hLA hE

theorem gep_case {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem} {ρ ρ' : LLVM2Lean.IR.Env} {ex : Option local_id}
    {id : raw_id} {fl : gep_flags} {t : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : y.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (Equiv.Ops.ptrT, e) idxs)), md) :: c)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m) (hLL : Equiv.Whole.RelF3.LocalsLive μ y ρ m)
    (hL : Equiv.Sim.InstrF3.LocalsLive μ m ex (Equiv.Sim.VInstr.locals y.st) ρ')
    (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hE : ∃ a vs, Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some Equiv.Ops.ptrT) e = some a ∧
        idxs.mapM (fun (t, x) => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some t) x) = some vs ∧
        Equiv.Sim.InstrF3.GepExcused μ m fl t a vs) :
    BadInbounds F y :=
  gep_case_of hc hM hLL.2.2.2 (stackAt_of_live hLL hL hxa) hE

/-- **`excusedI3_bad`: an excused F3 instruction is a `Bad` position** (alternative 3 of
`instr_sim3`, G4: `ExcusedI3 μ σ s.mem l vi` at the input state): at a position `y` whose head is
the F3 instruction `vi`, under the walk's invariants (`MemF3`, `RelF3.LocalsLive`,
`InstrF3.LocalsLive`, `argv` unmentioned), `ExcusedI3` gives `Bad F y`, so `RunHypF3` excludes it
along the run. (An empty-provenance misaligned access is not excused: R2, `VAlignFails`'s
`p.2 ≠ some []`; it is UB on both sides.) Named premises:
`StackAlignPos` (LLVM2Lean's stack blocks have `0 < align`), `LogAlignPos` (`Corr.alignOk_pos`)
and `LogAligned` (`RunHypF3.reach_logAligned` at a `Reach` position). -/
theorem excusedI3_bad {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem} {ρ ρ' : LLVM2Lean.IR.Env} {ex : Option local_id}
    {defs : List function_id} {ha : Bool} {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd}
    {post : code dtyp}
    (hc : y.top.code = vi :: post) (hF : Equiv.Corr.instrOkD3 false defs ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m) (hLL : Equiv.Whole.RelF3.LocalsLive μ y ρ m)
    (hL : Equiv.Sim.InstrF3.LocalsLive μ m ex (Equiv.Sim.VInstr.locals y.st) ρ')
    (hxa : ∀ x, ex = some x → Equiv.Corr.instrMentionsD x vi.1.2 = false)
    (hkpos : StackAlignPos μ m) (hlpos : LogAlignPos y.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned y.log)
    (hE : Equiv.Sim.InstrF3.ExcusedI3 μ y.st.1 m (Equiv.Sim.VInstr.locals y.st) vi) :
    Bad F y := by
  rcases hE with hE | hE
  · exact Or.inr (Or.inr (Or.inr (memBoundFails_bad F hc hF hE)))
  obtain ⟨⟨iid, i⟩, md⟩ := vi
  have nargv : ∀ e : exp dtyp, (∀ x, ex = some x → Equiv.Corr.mentionsD x e = false) →
      Equiv.Sim.InstrF3.NotArgv ex e := fun e h => Equiv.Sim.InstrF3.NotArgv.of_not_mentions h
  cases i with
  | INSTR_Load t pe anns =>
    obtain ⟨pt, e⟩ := pe
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD3] at hF
    | IId id =>
      simp only [Equiv.Corr.instrOkD3, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨hmt, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := by
          simp [headAccess, hc, Equiv.Ops.ptrT]
        exact access_case (F := F) (w := false) hh hmt hok hM hLL hL
          (nargv e fun x hx => by simpa [Equiv.Corr.instrMentionsD] using hxa x hx)
          hkpos hlpos hLA hE
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Store tv pe anns =>
    obtain ⟨t, v⟩ := tv
    obtain ⟨pt, e⟩ := pe
    cases iid with
    | IId _ => simp [Equiv.Corr.instrOkD3] at hF
    | IVoid id =>
      simp only [Equiv.Corr.instrOkD3, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨⟨hmt, -⟩, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := by
          simp [headAccess, hc, Equiv.Ops.ptrT]
        exact access_case (F := F) (w := true) hh hmt hok hM hLL hL
          (nargv e fun x hx => by
            have := hxa x hx
            simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
            exact this.2)
          hkpos hlpos hLA hE
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Op op =>
    cases op with
    | OP_GetElementPtr fl t pe idxs =>
      obtain ⟨pt, e⟩ := pe
      cases iid with
      | IVoid _ => simp [Equiv.Corr.instrOkD3] at hF
      | IId id =>
        simp only [Equiv.Corr.instrOkD3, Equiv.Corr.opOkD3, Bool.or_eq_true, Bool.and_eq_true] at hF
        have hpt : Equiv.Corr.ptrD pt = true := by
          rcases hF with hF | hF
          · simp [Equiv.Corr.opOkD] at hF
          · exact hF.1.1.1.1.2
        cases pt with
        | DTYPE_Base b =>
          cases b <;> simp [Equiv.Corr.ptrD] at hpt
          exact Or.inr (Or.inl (gep_case (F := F) hc hM hLL hL
            (nargv e fun x hx => by
              have := hxa x hx
              simp only [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at this
              exact this.1) hE))
        | _ => simp [Equiv.Corr.ptrD] at hpt
    | _ => simp [Equiv.Sim.InstrF3.ExcusedRest] at hE
  | _ => simp [Equiv.Sim.InstrF3.ExcusedRest] at hE

/-- **`excusedI3_bad` as `walk_step3`'s excused alternative**:
an `ExcusedI3` instruction at the walk position `x` gives `RunHypF3.ExcusedV q F x cv` with `y := x`
(`VSteps.refl`, the segment's `SegAt` at `x`). The alignment premises come from `R_F3`'s
`LiveF3` at `x` (its `AlignInv`: `StackAlignPos`, `LogAlignPos`, `LogAligned`; kept by
`alignInv_step3`), and so does `RelF3.LocalsLive`. `StackAlignPos` is not derivable from
`StackLogged` and `LogMatch`: `LogMatch` relates the alignments only by divisibility
(`al ∣ le.align → al ∣ k.align`), which `k.align = 0` satisfies, so it stays `AlignInv`'s field. -/
theorem excusedI3_excusedV {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {cv : Equiv.Whole.GlueF1.SegV} {x : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem} {ρ ρ' : LLVM2Lean.IR.Env} {ex ex0 : Option local_id}
    {defs : List function_id} {ha : Bool} {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd}
    {post : code dtyp}
    (hS : Equiv.Whole.RunHypF3.SegAt F cv x)
    (hc : x.top.code = vi :: post) (hF : Equiv.Corr.instrOkD3 false defs ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 m) (hI : Equiv.Whole.RelF3.LiveF3 μ ex0 x ρ m)
    (hL : Equiv.Sim.InstrF3.LocalsLive μ m ex (Equiv.Sim.VInstr.locals x.st) ρ')
    (hxa : ∀ x, ex = some x → Equiv.Corr.instrMentionsD x vi.1.2 = false)
    (hE : Equiv.Sim.InstrF3.ExcusedI3 μ x.st.1 m (Equiv.Sim.VInstr.locals x.st) vi) :
    Equiv.Whole.RunHypF3.ExcusedV q F x cv := by
  obtain ⟨hLL, -, -, -, hkpos, hlpos, hLA⟩ := hI
  exact ⟨x, .refl x, hS, excusedI3_bad hc hF hM hLL hL hxa hkpos hlpos hLA hE⟩

end Equiv.Whole.RelF3Excused
