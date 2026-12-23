import Equiv.Whole.PtrOpI2PProofF6

/-!
# `I2PSim6` (G1) proved

`PtrOpI2PF6.I2PSim6` is the `inttoptr` head at `wild := true`. Vellvm computes `(unsigned x, none)`
(a wildcard pointer), LLVM2Lean the stamped `noprov` at the same address; `PtrRel.noprovWild … st`
relates them, and two poisons are related as poison. The state is unchanged and
neither side raises, so the UB arm of `CodeSim6A` is never used. The new local is a `LivePtr6 … true`
leaf (`NullOrWild6 true`'s `p.2 = none`), and `NoprovOk6 true` admits the `noprov` value.

| name | kind | content |
|------|------|---------|
| `run_mapM_fixedOf`, `provPick_noprov`, `provRes_noprov_run`, `castVal_inttoptr_run`, `ofInt_unsigned` | theorems | LLVM2Lean's `inttoptr` execution pieces |
| `inttoptr_exec` | theorem | from the operand's `ValRel (I sz)`: Vellvm's `convert_impure` result, LLVM2Lean's run, their `ValRel ptr`, that every Vellvm pointer in the result has `p.2 = none`, and their `WildPairV` |
| `VRun_instr_inttoptr` | theorem | Vellvm's denotation of the `inttoptr` instruction |
| `i2p_facts6` | theorem | an `inttoptr` in an F6 program has an integer source type, `ptr` destination type and an atomic operand |
| `LocalsLive6.addWild`, `CodeLeaf6.addWild` | theorems | adding a wildcard local preserves `LocalsLive6 … true` and the code leaf |
| `ptrRes_sim6W` | theorem | `CodeSim6A … true` for a pointer-result instruction with an unchanged state (`EnvRel6 true` in; the result pair meets `WildPairV`) |
| `stepSide6_wildRes` | theorem | the walk-side step facts for such a result |
| `i2pSim6` | theorem | `I2PSim6`, with `ptrOpSimNI6`'s premises |
| `ptrOpSimW6` | theorem | `CodeStep6 … (cls6 = ptrOp) true`: `ptrOpSimF6` with `PtrOpI2PProofF6.ptrOpSimNIW6` (G6) and `i2pSim6` (G1) |
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.PtrOpI2PSimF6

section LSide

theorem run_mapM_fixedOf (w : Who) : ∀ (qs : List Ptr) (o : Orc) (s : St),
    (qs.mapM (fun q => LHeap.access (H := Mem) w (.fixedOf q.blk)) : M _).run o s =
      .ret [] (.ok (qs.map fun q => s.mem.fixedOf q.blk), s)
  | [], _, _ => rfl
  | q :: qs, o, s => by
    rw [List.mapM_cons, run_bind_ret (run_access_fixedOf _ _ _),
      run_bind_ret (run_mapM_fixedOf w qs o s)]
    rfl

theorem provPick_noprov (a : BitVec 64) (whole : Bool) (cs : List (Option Ptr × Bool))
    (ks : List (Ptr × Option Fixed)) (st : Option I2PStamp) :
    ∃ res sole, provPick a whole cs ks st = .noprov a res sole st := by
  simp only [provPick]
  generalize List.filterMap _ ks = holds
  cases holds with
  | nil => exact ⟨_, _, rfl⟩
  | cons q qs => dsimp only; split <;> exact ⟨_, _, rfl⟩

theorem provRes_noprov_run [w : Who] (ρ : Env) (sl : I2PSlice) (a : BitVec 64)
    (st : Option I2PStamp) (o : Orc) (s : St) :
    ∃ res sole, (provRes ρ sl (.ptr (.noprov a none false st)) : M Val).run o s =
      .ret [] (.ok (.ptr (.noprov a res sole st)), s) := by
  cases hc : sl.ctr with
  | nil => exact ⟨none, false, by simp only [provRes, hc]; rfl⟩
  | cons c cs =>
    simp only [provRes, hc]
    rw [run_bind_ret (show (getAddrs : M Addrs).run o s = .ret [] (.ok s.addrs, s) from rfl),
      run_bind_ret (run_mapM_fixedOf w _ o s)]
    obtain ⟨res, sole, h⟩ := provPick_noprov a sl.whole ((c :: cs).map (ctrIn s.addrs ρ))
      ((((c :: cs).map (ctrIn s.addrs ρ)).filterMap (·.1)).zip
        ((((c :: cs).map (ctrIn s.addrs ρ)).filterMap (·.1)).map fun q => s.mem.fixedOf q.blk)) st
    exact ⟨res, sole, by rw [← h]; rfl⟩

theorem castVal_inttoptr_run [Who] (fl : CastFlags) (n : Nat) (x : PVal n) (o : Orc) (s : St) :
    (castVal .inttoptr fl (.int n) .ptr (.int n x) : M Val).run o s =
      .ret [] (.ok (.ptr (x.toPtr.stampIn s)), s) := by
  simp only [castVal, Val.asInt_int, pure_bind]; rfl

open Vellvm.Numeric in
theorem ofInt_unsigned (sz : positive) (x : Integers.bit_int sz) :
    BitVec.ofInt 64 (Integers.unsigned sz x).toInt = (Equiv.Bridge.Int.toBV sz x).setWidth 64 := by
  rw [Equiv.Bridge.Int.unsigned_toInt]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

open Equiv.Sim.InstrF4Mem (EvalsTo) in
/-- **LLVM2Lean's `inttoptr` on an operand related to a Vellvm integer**: it ends `ok` at the same
state, related to `convert_impure Inttoptr`'s result (a wildcard pointer `(a, none)` through
`PtrRel.noprovWild` at the stamp `inttoptr` writes, or poison). -/
theorem inttoptr_exec [Who] {ι : Equiv.Bridge.PtrMap} (sz : positive) (fl : CastFlags)
    {dv : dvalue} {w : Val} (ρ : Env) (a : Opd) (fp : FpCfg) (sl : I2PSlice) (o : Orc) (s : St)
    (he : EvalsTo ρ a o s w) (hv : Equiv.Bridge.ValRel ι (DTYPE_Base (DTYPE_I sz)) dv w) :
    ∃ vres w', convert_impure Inttoptr (DTYPE_Base (DTYPE_I sz)) dv (DTYPE_Base DTYPE_Pointer) =
        pure vres ∧
      (Inst.exec ρ (.cast .inttoptr fl (.int sz.toNat) .ptr a) [] fp sl : M Val).run o s =
        .ret [] (.ok w', s) ∧
      Equiv.Bridge.ValRel ι (DTYPE_Base DTYPE_Pointer) vres w' ∧
      (∀ p, Equiv.Sim.InstrF3.PtrIn p vres → p.2 = none) ∧
      Equiv.Whole.WildPairsF6.WildPairV vres w' := by
  generalize hd : (DTYPE_Base (DTYPE_I sz) : dtyp) = d at hv
  cases hv with
  | int sz' x =>
    cases hd
    obtain ⟨res, sole, hr⟩ := provRes_noprov_run ρ sl ((Equiv.Bridge.Int.toBV sz x).setWidth 64)
      (s.i2pStamp ((Equiv.Bridge.Int.toBV sz x).setWidth 64)) o s
    refine ⟨_, .ptr (.noprov ((Equiv.Bridge.Int.toBV sz x).setWidth 64) res sole
      (s.i2pStamp ((Equiv.Bridge.Int.toBV sz x).setWidth 64))), rfl, ?_, ?_, ?_, ?_⟩
    · simp only [Inst.exec]
      rw [he, run_bind_ret (castVal_inttoptr_run _ _ _ o s)]
      exact hr
    · have h := Equiv.Bridge.PtrRel.noprovWild (ι := ι) (Vellvm.Numeric.Integers.unsigned sz x) res sole
        (s.i2pStamp ((Equiv.Bridge.Int.toBV sz x).setWidth 64))
      rw [ofInt_unsigned] at h
      exact .ptr _ _ h
    · intro p hp; cases hp; rfl
    · simp only [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]
      exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => rfl⟩
  | poison dt t ht =>
    subst hd
    simp [Equiv.Bridge.toTy?] at ht
    subst ht
    refine ⟨_, .ptr .poison, rfl, ?_, .poison _ (.ptr 0) rfl, (fun p hp => by cases hp), trivial⟩
    simp only [Inst.exec]
    rw [he]
    show ((castVal .inttoptr fl (.int sz.toNat) .ptr (.int sz.toNat .poison) : M Val) >>= _).run o s = _
    rw [run_bind_ret (castVal_inttoptr_run _ _ _ o s)]
    show (provRes ρ sl (.ptr .poison) : M Val).run o s = _
    unfold LLVM2Lean.IR.provRes
    split <;> first | rfl | simp_all
  | _ => cases hd

end LSide

section VSide
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Handlers.Local
open Equiv.Sim.OpdF5 (atomVal5 VRun_atom5)

/-- **Vellvm's `%id = inttoptr`**: the atom's value, `convert_impure`, the write of `%id`
(`InstrF6Ptr.VRun_instr_ptrtoint` at `Inttoptr`). -/
theorem VRun_instr_inttoptr {R O : Type} (r : Runner R O) (id : raw_id) (dt dt' : dtyp)
    (e : exp dtyp) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS)
    (v vres : dvalue)
    (ha : atomVal5 (locals s) (globals s) (some dt) e = some v)
    (hc : convert_impure Inttoptr dt v dt' = pure vres) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) dt e dt')), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add id vres (locals s)))) := by
  rw [denote_instr_op, bind_bind, Equiv.Sim.InstrF6Ptr.denote_exp'_convImpure, bind_bind]
  refine (VRun_atom5 r _ _ _ s v ha).trans ?_
  have hi : memM_interp (E := MCFGEbot) (handle_memoryM (Conv Inttoptr dt v dt')) s.1 =
      Ret (s.1, vres) := by
    show memM_interp (convert_impure Inttoptr dt v dt') s.1 = _
    rw [hc]; rfl
  rw [bind_vis]
  refine (r.mem _ _ s _ _ hi).trans ?_
  simp only [bind_ret_l, lwrite_eq, bind_vis]
  refine (r.write _ _ _ (s.1, s.2)).trans (.of_eq ?_)
  rfl

end VSide

section Facts
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX

/-- **The facts of an F6 `inttoptr`** in a block of `lower p` (`ptrOp_facts6`'s `ptrtoint` half at
`opF6`'s `inttoptr` arm, `intTy t && ptrTy t' && atomX 6`): the source is an `i_sz`, the target
`ptr`, and the operand an F5 atom. -/
theorem i2p_facts6 {p : Prog} (hp : InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {x : raw_id} {op : exp dtyp} {md}
    (hi : ((IId x, INSTR_Op op), md) ∈ b.blk_code) :
    ∀ dt e dt', op = OP_Conversion (CONV_Impure Inttoptr) dt e dt' →
      (∃ sz, dt = DTYPE_Base (DTYPE_I sz)) ∧ dt' = DTYPE_Base DTYPE_Pointer ∧
      Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e = true := by
  obtain ⟨ha, id0, i0, hx, he⟩ := Equiv.Corr.FactsF6.instrX6_of_mem hp hd hb hi
  rw [Equiv.Corr.LowerF4.globNamesD_lower]
  generalize (resolve_module_refs p).flatMap type_defs_of = env at *
  cases i0 <;> simp [resolve_instr, tfmap] at he
  rename_i op0
  subst he
  have hop : opX 6 false (Equiv.Corr.FactsF6.envOf p).gl op0 = true := by
    cases id0 with
    | IVoid _ => simp [instrX, instrOk, instrF3] at hx
    | IId _ =>
      simp only [instrX, Bool.or_eq_true] at hx
      rcases hx with (h | h) | h
      · simp only [instrOk] at h; simp [opX, h]
      · simpa using h
      · simp [instrF3] at h
  have hat : ∀ a, atomX 6 (Equiv.Corr.FactsF6.envOf p).gl a = true →
      Equiv.Corr.atomD5 ((globals p).map (·.g_ident)) (ft_exp (typ_to_dtyp env) a) = true :=
    fun a h => Equiv.Corr.LowerF5.atomD5_ft _ _ a (Equiv.Corr.FactsF6.atomX_six _ _ h)
  intro dt e dt' h
  cases op0 <;> simp [tfmap, ft_exp] at h
  obtain ⟨rfl, hdt, rfl, hdt'⟩ := h
  rename_i t0 a0 t1
  subst hdt hdt'
  simp [opX, opOk, opF2, opF3, opF5, opF6] at hop
  obtain ⟨⟨h1, h2⟩, h3⟩ := hop
  cases t0 <;> simp [intTy] at h1
  cases t1 <;> simp [ptrTy] at h2
  exact ⟨⟨_, Equiv.Corr.typ_to_dtyp_I _ _⟩, Equiv.Corr.typ_to_dtyp_Pointer _ _, hat _ h3⟩

end Facts

/-! ## A wildcard-pointer result at `wild := true` -/

section PtrRes
open Vellvm.Semantics.Handlers.Local (local_env)
open Equiv.Sim.InstrF3
open Equiv.Bridge (VState ValRel TyRel MemMap)
open Equiv.Whole.WalkOkF6 (LocalsLive6 LivePtr6 CodeSim6A CodeLeaf6)
open Equiv.Whole.RelF6 (MemF6)

/-- A new local whose pointer leaves are all wildcards `(a, none)` keeps `LocalsLive6 … true`
(`NullOrWild6 true`'s `p.2 = none` disjunct; the `noprov` clause is `True` at `true`). -/
theorem LocalsLive6.addWild {μ : MemMap} {m : Mem} {ex : Option local_id} {l : local_env}
    {ρ : Env} {x : local_id} {v : dvalue} {w : Val}
    (h : LocalsLive6 μ m ex l ρ true) (hv : ∀ p, PtrIn p v → p.2 = none) :
    LocalsLive6 μ m ex (Maps.add x v l) (ρ.push w) true := by
  refine ⟨fun y u hy hey p hp => ?_, trivial⟩
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy
    exact .inr (.inr (.inr (.inr (hv p hp))))
  · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp

/-- `CodeLeaf6` of a new local with only wildcard pointer leaves: it holds no `(addr, some [aid])`
leaf. -/
theorem CodeLeaf6.addWild {m : Module} {μ : MemMap} {s s' : St} {ex} {l : local_env}
    {x : local_id} {v : dvalue} (hv : ∀ p, PtrIn p v → p.2 = none) :
    CodeLeaf6 m μ μ s s' ex l (Maps.add x v l) := by
  intro y u hy hey addr aid hu
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; cases hv _ hu
  · simp only [hxy, ite_false] at hy
    exact .inl ⟨y, u, addr, hy, hey, hu⟩

variable [Who]

/-- **A wildcard-pointer-result step at `wild := true`** (`PtrOpWildF6.intRes_sim6W` at a `ptr`
result whose leaves are `(a, none)`, the state unchanged). -/
theorem ptrRes_sim6W {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St}
    {x : local_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {Side : MemMap → local_env → Env → VState → St → Prop}
    {ex : Option local_id} {vres : dvalue} {w : Val}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 true μ.ι sc Γ l ρ) (hx : x ∉ sc.filterMap id)
    (hty : TyRel (.DTYPE_Base .DTYPE_Pointer) i.resultTy)
    (hok : ValRel μ.ι (.DTYPE_Base .DTYPE_Pointer) vres w)
    (hwv : ∀ p, PtrIn p vres → p.2 = none) (hwp : Equiv.Whole.WildPairsF6.WildPairV vres w)
    (hL : LocalsLive6 μ s.mem ex l ρ true) (hfr : s.mem.frames ≠ [])
    (hna : ∀ t anns, ins ≠ INSTR_Alloca t anns) (hM : MemF6 μ σ s.mem true Ad)
    (hV : ∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → globals st = genv →
      TauTo (r.run (ITree.bind (denote_code [((IId x, ins), md)] va) kv) st)
        (r.run (kv ()) (withLocals st (Maps.add x vres l))))
    (hstep : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (FVM.blockStep (instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (FVM.blockStep (instsB cfg m call f fn lb t (ρ.push w) rest)).run o s)
    (hpost : Side μ (Maps.add x vres l) (ρ.push w) σ s) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((IId x, ins), md)] [i] true Ad := by
  have hE2 := Equiv.Whole.WildPairsF6.EnvRel6.push hE hx hty hok (fun _ => hwp)
  refine .inl ⟨μ, Maps.add x vres l, ρ.push w, σ, s,
    ⟨MemMap.Le.refl _, ?_, hM, LocalsLive6.addWild hL hwv, AllocaNew.refl _ _ _ _,
      AllocaFresh.single hna, ?_, fun fs fr h => ⟨fr, h⟩, LFrameStep.refl hfr, ?_, hstep,
      CodeLeaf6.addWild hwv⟩, rfl, hpost⟩
  · simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf] using hE2
  · exact Equiv.Whole.GlueF6Step.CodeKeep6.of4 (Equiv.Sim.CodeSim4.CodeKeep4.of3
      (CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩)
        (fun _ fr h b hb => ⟨fr, h, hb⟩)))
  · intro T O r va kv st h1 h2 h3
    have := hV r va kv st h1 h2 h3
    subst h1
    exact this

end PtrRes

section StepSide
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Bridge (ValRel MemMap)

/-- **`StepSide6` of an operation head whose result has only wildcard pointer leaves**
(`PtrOpStepF6.stepSide6_intRes` at the unchanged state): `hroot` by `notRoot_of_code` (an
operation head is not a malloc root), `hleaf` vacuous (a `(a, none)` leaf has no allocation id). -/
theorem stepSide6_wildRes {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) {x : VPos} {w : FnWit} {d : VDef}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (hH : Equiv.Whole.RelF1.HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {x0 : local_id} {op : exp dtyp} {md : Equiv.Corr.VMd}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((IId x0, INSTR_Op op), md) :: c)
    (hns : ∀ fm cnd t1 a t2 b0, INSTR_Op op ≠ INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a))
        (t2, EXP_Ident (ID_Local b0))))
    {μ : MemMap} {Γ : Ctx} {ρ : Env} {s : St} {vres : dvalue} {wv : Val}
    (hE : EnvRel μ.ι (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      (sc0 ++ Equiv.Corr.codeSlots pre)) Γ (Equiv.Sim.VInstr.locals x.st) ρ)
    (hRt : Equiv.Whole.RelF4.RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (Equiv.Sim.VInstr.locals x.st) ρ s)
    (hwv : ∀ q, Equiv.Sim.InstrF3.PtrIn q vres → q.2 = none) :
    Equiv.Whole.WalkOkF6.StepSide6 (Equiv.Corr.lower p) F x ((IId x0, INSTR_Op op), md)
      (Equiv.Corr.argvOf d) d (sc0 ++ Equiv.Corr.codeSlots (pre ++ [((IId x0, INSTR_Op op), md)])) μ
      (Maps.add x0 vres (Equiv.Sim.VInstr.locals x.st)) (ρ.push wv) x.st.1 s := by
  have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
    simpa only [Equiv.Whole.RelF4.maskSc_length] using hE.1
  exact Equiv.Whole.StepSideF6.stepSide6_fresh hC hH hb hvb hsc hcodeV (fun t a h => by cases h) hRt hlen
    (Equiv.Bridge.MemMap.Le.refl _) (Equiv.Whole.GlueF6Step.RecKeep6.refl _) rfl
    (fun hx => absurd hx (Equiv.Whole.StepSideF6.notRoot_of_code hH hvb hcodeV
      (fun _ _ _ _ _ h => by cases h) hns))
    (fun aid ha => by
      have h := hwv _ (Equiv.Whole.RelF3.ptrIn_of_mem_dvAids ha).choose_spec
      cases h)

end StepSide

/-! ## `I2PSim6` proved -/

section
open Equiv.Corr (CorrWith CorrP FnWit VDef VBlock)
open Equiv.Whole.F6 (RunHypF6)
open Equiv.Whole.WalkStepF6 (cls6)
open Equiv.Whole.PtrOpStepF6 (PtrToIntRange6 ArgvSealedOpd isI2P)
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **G1: `I2PSim6` proved** (the `inttoptr` heads at `wild := true`). Both sides compute the
wildcard pointer at the operand's address, Vellvm's `(unsigned x, none)` and LLVM2Lean's stamped
`noprov`, related by `PtrRel.noprovWild` (or both poison). The state is unchanged, the new local is
a `LivePtr6 … true` leaf (`NullOrWild6 true`'s `p.2 = none`), and no step raises, so the UB arm is
never used. Premises as `ptrOpSimNIW6`'s, so `ptrOpSimF6` takes both from the same hypotheses. -/
theorem i2pSim6_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (_hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (_hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (_hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o (fun i => isI2P i.1.2 = true) true Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hPI
  cases hI with
  | op hX =>
    rename_i x0 e0
    cases hX with
    | icmp hty hO₁ hO₂ => simp [isI2P] at hPI
    | cast hconv hts htd hO =>
      rename_i conv dt dt' e0' cop fl src dst a
      obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
      cases conv with
      | CONV_Pure c => simp [isI2P] at hPI
      | CONV_Bitcast => simp [Equiv.Corr.convTr] at hconv
      | CONV_Impure c =>
      cases c with
      | Ptrtoint => simp [isI2P] at hPI
      | Ptrtoaddr => simp [Equiv.Corr.convTr] at hconv
      | Addrspacecast => simp [Equiv.Corr.convTr] at hconv
      | Inttoptr =>
      simp only [Equiv.Corr.convTr, Option.some.injEq, Prod.mk.injEq] at hconv
      obtain ⟨rfl, rfl⟩ := hconv
      obtain ⟨⟨sz, rfl⟩, rfl, ha⟩ := i2p_facts6 hp hdm hbm him _ _ _ rfl
      cases hts; cases htd
      have hRq : Equiv.Whole.F6.Rq6 x = [] := by
        simp [Equiv.Whole.F6.Rq6, Equiv.Whole.F6.opReqs, hcode]
      rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
      have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
          Equiv.Corr.instrMentionsD y (.INSTR_Op (.OP_Conversion (.CONV_Impure .Inttoptr)
            (DTYPE_Base (DTYPE_I sz)) e0' (DTYPE_Base DTYPE_Pointer))) = false := by
        intro y hy
        have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
        simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
        have := h0.1.2 _ him
        simpa using this
      have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
        (Equiv.Corr.InstRel.op (x := x0) (md := md)
          (Equiv.Corr.ExpInstRel.cast (conv := .CONV_Impure .Inttoptr) (fl := {}) rfl
            (Equiv.Bridge.TyRel.int sz) Equiv.Bridge.TyRel.ptr hO))
      cases hIm with
      | op hX' =>
      cases hX' with
      | cast _ _ _ hO' =>
      subst hst
      letI : Who := Who.main
      have hX' := Equiv.Corr.ExpInstRel.cast (conv := .CONV_Impure .Inttoptr) (fl := {}) rfl
        (Equiv.Bridge.TyRel.int sz) Equiv.Bridge.TyRel.ptr hO'
      have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
      have hNd : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
          [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
        refine hN0.sublist ?_
        rw [List.filterMap_append, List.filterMap_append]
        exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
      have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
        rw [List.filterMap_append] at hNd
        intro hm
        exact (List.nodup_append.1 hNd).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
      have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
      have hfr : s.mem.frames ≠ [] := by
        obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
      have hL := Equiv.Whole.PtrOpWildF6.localsLive6_of_liveF6W hinv.1
      obtain ⟨sl, hstI⟩ := Equiv.Sim.CodeCall.stepI_op' hX' {} cl.f cl.fn lb ρ
      have hgv : Equiv.Sim.VInstr.globals x.st = genv := hFV.2.1
      obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
      have hck := hops (a, .int sz.toNat) (by simp [Inst.opdTys])
      obtain ⟨dv, wv, hdv, hev, hrel⟩ := Equiv.Sim.OpdF5.opd_sim5_pf (H := Mem) (genv := genv)
        (gl := Equiv.Corr.globNamesD (Equiv.Corr.lower p)) hE.toEnvRel hO'
        (by simp [Equiv.Corr.tatomD5, Equiv.Corr.tyD5, ha]) rfl (Equiv.Bridge.TyRel.int sz) hck
      obtain ⟨vres, w', hcv, hrun', hok, hwv, hwp⟩ := inttoptr_exec (ι := μ.ι) sz {} ρ a
        ({} : SemCfg).fp sl o s (Equiv.Sim.InstrF4Mem.EvalsTo.of_pure hev) hrel
      refine ptrRes_sim6W {} cl.f cl.fn lb o genv hE hx Equiv.Bridge.TyRel.ptr hok hwv hwp hL hfr
        (fun _ _ h => by cases h) hMF ?_ ?_ ?_
      · intro T O r va kv st h1 h2 h3
        rw [denote_code_cons, bind_bind]
        simp only [denote_code_nil, bind_ret_l]
        have := VRun_instr_inttoptr r x0 _ _ e0' md va (fun _ => kv ()) st dv vres
          (by rw [h2, h3]; exact hdv) hcv
        rw [h2] at this
        exact this
      · intro call tm rest
        simp only [List.singleton_append, LLVM2Lean.IR.instsB, hstI, LLVM2Lean.IR.execK,
          FVM.blockStep_lift_bind]
        exact LLVM2Lean.IR.run_bind_ret hrun'
      · exact stepSide6_wildRes hC hH hb hvb hsc hcodeV (fun _ _ _ _ _ _ h => by cases h) hE.toEnvRel hRt hwv
    | _ => simp_all [isI2P]
  | call _ => simp [isI2P] at hPI
  | alloca => simp [isI2P] at hPI
  | load => simp [isI2P] at hPI
  | store => simp [isI2P] at hPI

/-- **`i2pSim6` at `Rq6`** (`i2pSim6_rq` at `F6.rqStd_rq6`). -/
theorem i2pSim6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (_hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (_hrun : RunHypF6 p)
    (_hr : PtrToIntRange6 p) (_hAS : ArgvSealedOpd p F) :
    Equiv.Whole.PtrOpI2PF6.I2PSim6 p ws m F genv o :=
  i2pSim6_rq p ws m F genv o hC _hc hp _hrun _hr Equiv.Whole.F6.rqStd_rq6

/-- **The address operations on full F6** (`cls6 = ptrOp` at `wild := true`): `ptrOpSimF6` with
both of its premises proved, `PtrOpI2PProofF6.ptrOpSimNIW6` (G6) and `i2pSim6` (G1). -/
theorem ptrOpSimW6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hr : PtrToIntRange6 p) (hAS : ArgvSealedOpd p F) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .ptrOp) true :=
  Equiv.Whole.PtrOpI2PF6.ptrOpSimF6 p ws m F genv o
    (Equiv.Whole.PtrOpI2PProofF6.ptrOpSimNIW6 p ws m F genv o hC hc hp hrun hr hAS)
    (i2pSim6 p ws m F genv o hC hc hp hrun hr hAS)

/-- **`PtrOpStep6 … true`** (the `ptrOp` field of `GlueF6Full.StepParts6F`): `ptrOpSimW6` through
`WalkOkF6.walkStep6On_of_simW`, whose `MemPtrsCode6 … true`/`StoreNoBVR6 … true` premises are
the ones `opStep6` takes at `false`. -/
theorem ptrOpStep6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hr : PtrToIntRange6 p) (hAS : ArgvSealedOpd p F)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true) :
    Equiv.Whole.WalkStepF6.PtrOpStep6 p ws m F genv o true :=
  Equiv.Whole.WalkOkF6.walkStep6On_of_simW p ws m F genv o hC hc hp hrun hMPS hSBR
    (fun _ h => Equiv.Whole.WalkOkF6.libIntr_none_of_cls h (by decide))
    (ptrOpSimW6 p ws m F genv o hC hc hp hrun hr hAS)

/-- **`PtrOpStep6 … true` with `hr` discharged** (`PtrOpStepF6.ptrOpStep6'` at `true`):
`ptrOpStep6W` at `PtrOpStepF6.ptrToIntRange6_of_runHyp hrun`, so the `StepParts6F.ptrOp` discharge
needs only the shared premises. -/
theorem ptrOpStep6W' (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p) (hAS : ArgvSealedOpd p F)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true) :
    Equiv.Whole.WalkStepF6.PtrOpStep6 p ws m F genv o true :=
  ptrOpStep6W p ws m F genv o hC hc hp hrun
    (Equiv.Whole.PtrOpStepF6.ptrToIntRange6_of_runHyp hrun) hAS hMPS hSBR

/-- **`ptrOpSimW6` at any `Rq`, `Ad` and `Bx`**:
`PtrOpI2PF6.ptrOpSimF6` of `ptrOpSimNIW6_rq` and `i2pSim6_rq`, with `hrun : RunHypF6X Adm` and the
operand premise at the exemption `E` of `AdCarry Ad E New` (`ExemptSealedOpd E`; at `AddrAgreeNoArgv`
it is `ArgvSealedOpd`). `ptrOpSimW6` is it at `Rq6`, `AddrAgreeNoArgv` and `Bad6`.
At the head form `AARelocSink.ExemptHeadOpd E` (L4's interface). -/
theorem ptrOpSimW6_hd (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hAS : Equiv.Whole.AARelocSink.ExemptHeadOpd E p F) {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .ptrOp) true Rq Ad Bx :=
  Equiv.Whole.PtrOpI2PF6.ptrOpSimF6 p ws m F genv o
    (Equiv.Whole.PtrOpI2PProofF6.ptrOpSimNIW6_hd p ws m F genv o hC hc hp hrun hr hRqN hAS)
    (i2pSim6_rq p ws m F genv o hC hc hp hrun hr hRqN)

/-- **`ptrOpSimW6_rq`**: `ptrOpSimW6_hd` at `ExemptSealedOpd E` (`PtrOpStepF6.exemptHeadOpd_of_exemptSealed`). -/
theorem ptrOpSimW6_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hAS : Equiv.Whole.PtrOpStepF6.ExemptSealedOpd E p F) {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .ptrOp) true Rq Ad Bx :=
  ptrOpSimW6_hd p ws m F genv o hC hc hp hrun hr hRqN (Equiv.Whole.PtrOpStepF6.exemptHeadOpd_of_exemptSealed hAS)

/-- **`ptrOpStep6W` at any `Rq`, `Ad` and `Bx`**: `ptrOpSimW6_rq` through `walkStep6On_of_simW`.
`ptrOpStep6W` is it at the defaults.
At the head form `AARelocSink.ExemptHeadOpd E` (L4's interface). -/
theorem ptrOpStep6W_hd (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hAS : Equiv.Whole.AARelocSink.ExemptHeadOpd E p F) {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := Ad)) :
    Equiv.Whole.WalkStepF6.PtrOpStep6 p ws m F genv o true Rq Ad Bx :=
  Equiv.Whole.WalkOkF6.walkStep6On_of_simW p ws m F genv o hC hc hp hrun hMPS hSBR
    (fun _ h => Equiv.Whole.WalkOkF6.libIntr_none_of_cls h (by decide))
    (ptrOpSimW6_hd p ws m F genv o hC hc hp hrun hr hRqN hAS)

/-- **`ptrOpStep6W_rq`**: `ptrOpStep6W_hd` at `ExemptSealedOpd E` (`PtrOpStepF6.exemptHeadOpd_of_exemptSealed`). -/
theorem ptrOpStep6W_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hAS : Equiv.Whole.PtrOpStepF6.ExemptSealedOpd E p F) {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := Ad)) :
    Equiv.Whole.WalkStepF6.PtrOpStep6 p ws m F genv o true Rq Ad Bx :=
  ptrOpStep6W_hd p ws m F genv o hC hc hp hrun hr hRqN (Equiv.Whole.PtrOpStepF6.exemptHeadOpd_of_exemptSealed hAS) hMPS hSBR

/-- **`ptrOpStep6W'` at any `Rq`, `Ad` and `Bx`**: `ptrOpStep6W_rq` with `hr` from
`PtrOpStepF6.ptrToIntRange6_of_runHyp hrun` (which reads `RunHypF6X Adm`'s `StoreInRange`).
At the head form `AARelocSink.ExemptHeadOpd E` (L4's interface). -/
theorem ptrOpStep6W'_hd (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hAS : Equiv.Whole.AARelocSink.ExemptHeadOpd E p F) {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := Ad)) :
    Equiv.Whole.WalkStepF6.PtrOpStep6 p ws m F genv o true Rq Ad Bx :=
  ptrOpStep6W_hd p ws m F genv o hC hc hp hrun
    (Equiv.Whole.PtrOpStepF6.ptrToIntRange6_of_runHyp hrun) hRqN hAS hMPS hSBR

/-- **`ptrOpStep6W'_rq`**: `ptrOpStep6W'_hd` at `ExemptSealedOpd E` (`PtrOpStepF6.exemptHeadOpd_of_exemptSealed`). -/
theorem ptrOpStep6W'_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hAS : Equiv.Whole.PtrOpStepF6.ExemptSealedOpd E p F) {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := Ad)) :
    Equiv.Whole.WalkStepF6.PtrOpStep6 p ws m F genv o true Rq Ad Bx :=
  ptrOpStep6W'_hd p ws m F genv o hC hc hp hrun hRqN (Equiv.Whole.PtrOpStepF6.exemptHeadOpd_of_exemptSealed hAS) hMPS hSBR

end

end Equiv.Whole.PtrOpI2PSimF6
