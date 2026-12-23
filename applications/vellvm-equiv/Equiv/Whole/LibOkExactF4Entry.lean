import Equiv.Whole.LibOkExactF4Stmt
import Equiv.Whole.LibOkExactReach
import Equiv.Whole.RelF4CalleeEntryAt

/-!
# The pinned entry of the locks at `LibOk'`

`LibOkExactF4Stmt.PinF4` asks, beside `R_F4`, for LLVM2Lean's pinned cursor `CurL` at the same
witnesses as `R_F4`'s `AtBlockF4`/`MidBlockF4`. At a lock's entry (the call of `main` above
`rootStack`, which `ReachL` reaches by its start rule) the cursor is block 0 of `main`, with
`enterFn`'s environment and state.

* `curL_start`: from a reached call of a defined function `g` and `enterFn`'s run, the cursor at
  `g`'s block 0 (`reachL_init`, as `LibOkExactReach.cursorL_enter`);
* `curL_start_a`: `enterFn`'s run from `entryOKa` and `NorecOK` (`L.run_enterFn_norecA`);
* `curL_start_argc`: `enterFn`'s run for `main(i32 1, ptr argv)` (`L.run_call_main_argv`'s `he`);
* `pinF4_entry_argc`: `R_F4 ∧ PinF4` at `lock_main_argc_F4`'s entry (`R_F4_entry_argc_a`'s proof,
  ending in `R_F4_callee_entry_at`).
-/

namespace Equiv.Whole.LibOkExactF4Entry

open Equiv.Whole.RelF4
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.LibOkExactF4Stmt (CurL PinF4 AtBlockF4At)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The cursor at a reached entry -/

/-- **The cursor at a reached call's entry**: at a reached call of a defined function `g` with
arguments `vs` (no types, site `{}`), whose `enterFn` returns `vs.toArray` in `enterSt`, LLVM2Lean's
cursor is at `g`'s block 0 with the whole block to run, for `entryL4`'s segment (`f = g`, `fn = fn`). -/
theorem curL_start {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {g : FnId} {fn : Func}
    {vs : List Val} {stk : List CallFrame} {s1 : St} {b : Block} (n : Nat)
    (hR : ReachL m f args o (.call ⟨.fn g, vs, [], {}⟩ stk, s1))
    (he : (haveI : Who := Who.main; (enterFn {} m g vs {} : M Env)).run o s1
      = .ret [] (.ok vs.toArray, haveI : Who := Who.main; enterSt {} g (fn.attrs.meet {}) s1))
    (hb : fn.blocks[0]? = some b) :
    CurL m f args o (GlueF4.entryL4 m o g fn vs s1 n) 0 b vs.toArray b.insts
      (haveI : Who := Who.main; enterSt {} g (fn.attrs.meet {}) s1) := by
  refine ⟨hb, { fn := g, blk := 0, pc := 0, env := vs.toArray }, stk, rfl, rfl, rfl, rfl,
    LibOkExactReach.reachL_init hR (l := []) ?_⟩
  letI : Who := Who.main
  show (init {} m ⟨.fn g, vs, [], {}⟩ : M CallFrame).run o s1 = _
  rw [init_eq, SemM.run_bind_ok he]
  simp [T.prepend]

/-- `curL_start` with `enterFn`'s run from `entryOKa` and `NorecOK` (`L.run_enterFn_norecA`). -/
theorem curL_start_a {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {g : FnId} {fn : Func}
    {vs : List Val} {stk : List CallFrame} {s1 : St} {b : Block} (n : Nat)
    (hR : ReachL m f args o (.call ⟨.fn g, vs, [], {}⟩ stk, s1))
    (hg : m.funcs[g]? = some fn) (hok : Equiv.Sim.L.entryOKa m fn vs {} = true)
    (hnr : (haveI : Who := Who.main; NorecOK m g s1)) (hb : fn.blocks[0]? = some b) :
    CurL m f args o (GlueF4.entryL4 m o g fn vs s1 n) 0 b vs.toArray b.insts
      (haveI : Who := Who.main; enterSt {} g (fn.attrs.meet {}) s1) :=
  curL_start n hR (haveI : Who := Who.main
    Equiv.Sim.L.run_enterFn_norecA hg hok hnr (by simp [FrameRoom])) hb

open Std.WP FVM.SemM in
/-- **`main(i32 1, ptr argv)`'s `enterFn` run** (`L.run_call_main_argv`'s `he`): no parameter
attributes, no `norecurse`, inert attributes, nothing active, and the `argv` block exists. -/
theorem enterFn_main_argc {m : Module} {o : Orc} {f : FnId} {fn : Func} {p : Ptr} {s : St}
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hfa : Equiv.Corr.inertAttrsL fn.attrs = true)
    (ha : s.active = []) (hp : (s.mem.meta? p.blk).isSome = true) :
    (haveI : Who := Who.main; (enterFn {} m f [.int 32 (.val 1), .ptr (.val p)] {} : M Env)).run o s
      = .ret [] (.ok [Val.int 32 (.val 1), .ptr (.val p)].toArray,
          haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s) := by
  letI : Who := Who.main
  obtain ⟨x, y, z, n', o', hfa'⟩ := (Equiv.Corr.inertAttrsL_iff _).1 hfa
  have hna : fn.paramAttrs.all (!·.noalias) = true :=
    List.all_eq_true.2 fun a h => by
      have := List.all_eq_true.1 hpa a h; simp only [beq_iff_eq] at this; subst this; rfl
  have hun : (fn.attrs.meet {}).unchecked = none := by
    rw [hfa']; rfl
  have hmem : (fn.attrs.meet {}).mem.argKinds = false := by
    rw [hfa']; rfl
  have hok : entryOKp {} m fn [.int 32 (.val 1), .ptr (.val p)] {} = true := by
    -- `entryOKp` (llvm2lean IR/Spec/Call.lean:455-459)
    simp only [entryOKp, hnr, hun, hty, hmem, hna, Bool.not_false, Bool.and_true, Bool.true_and,
      Bool.not_true, Bool.or_true]
    rfl
  have hargs : ArgsOK s.mem ([Val.int 32 (.val 1), .ptr (.val p)].zip
      (fn.paramAttrs ++ List.replicate 2 ({} : ParamAttrs))) := by
    intro x hx
    have ha : x.2 = {} := by
      rcases List.mem_append.1 (List.of_mem_zip hx).2 with h | h
      · simpa using List.all_eq_true.1 hpa _ h
      · exact List.eq_of_mem_replicate h
    obtain ⟨v, a⟩ := x
    simp only at ha; subst ha
    have hv : v = .int 32 (.val 1) ∨ v = .ptr (.val p) := by
      have := (List.of_mem_zip hx).1; simpa using this
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, p, rfl, PtrArgOK.of_meta hp rfl rfl rfl rfl⟩
  apply Equiv.Sim.L.run_of_wp'
  refine (Spec.enterFn_args hf hok _ ET).le_wp o s [] ⟨?_, hargs, by simp [FrameRoom], rfl, rfl, rfl⟩
  intro g hg; rw [ha] at hg; cases hg

/-- `curL_start` at `main(i32 1, ptr argv)` (`enterFn_main_argc`). -/
theorem curL_start_argc {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {g : FnId}
    {fn : Func} {p : Ptr} {stk : List CallFrame} {s1 : St} {b : Block} (n : Nat)
    (hR : ReachL m f args o (.call ⟨.fn g, [.int 32 (.val 1), .ptr (.val p)], [], {}⟩ stk, s1))
    (hg : m.funcs[g]? = some fn) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hfa : Equiv.Corr.inertAttrsL fn.attrs = true)
    (ha : s1.active = []) (hp : (s1.mem.meta? p.blk).isSome = true) (hb : fn.blocks[0]? = some b) :
    CurL m f args o (GlueF4.entryL4 m o g fn [.int 32 (.val 1), .ptr (.val p)] s1 n) 0 b
      [Val.int 32 (.val 1), .ptr (.val p)].toArray b.insts
      (haveI : Who := Who.main; enterSt {} g (fn.attrs.meet {}) s1) :=
  curL_start n hR (enterFn_main_argc hg hty hpa hnr hfa ha hp) hb

/-! ## The argc lock's pinned entry -/

/-- **`lock_main_argc_F4`'s entry, pinned** (`R_F4_entry_argc_a`, whose proof this is, ending in
`R_F4_callee_entry_at` instead of `R_F4_callee_entry`): at `main(i32 1, ptr argv)`'s reached call
(`ReachL` from any start `(fL, argsL)`), `R_F4` and `PinF4` hold at the entry, with the cursor at
`main`'s block 0, `enterFn`'s environment and state (`curL_start_argc`). -/
theorem pinF4_entry_argc (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (_hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      (∀ o, μ0.pad pl.blk o = false) →
      PtrRel μ0.ι pv (.val pl) →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPosArgc df b0 s0 pv) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      ∀ (fL : FnId) (argsL : M (List Val)),
      ReachL m fL argsL o (.call ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ rootStack, s1) →
      ∃ n, R_F4 q ws m F s0.2.2 o μ0 (mainPosArgc df b0 s0 pv)
        (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
        (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n) ∧
        PinF4 q ws m F s0.2.2 o fL argsL μ0 (mainPosArgc df b0 s0 pv)
        (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
        (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n) := by
  intro o F s0 pv pl s1 μ0 hT _ _ _ hact hacts hos hmeta hkind hlive ⟨a, aid, hpv⟩ _ hM hAF hNS hNH hPG hpad hpr
    hLib hG hGL hGLog hMLG hCG hNFG hBK hPd fL argsL hR
  have hret : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by rw [hty]; exact TyRel.int 32
  have hA : ArgsRel μ0.ι (mainArgs pv) fn.ty.params [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨rfl, by rw [hty]; rfl, ?_⟩
    intro j x v t hx hv ht
    rw [hty] at hv
    match j, hx, hv, ht with
    | 0, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.int 32, Equiv.Whole.RelInit.valRel_argc μ0.ι⟩
    | 1, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.ptr, .ptr _ _ hpr⟩
    | n+2, _, hv, _ => simp at hv
  -- argv's block: global, alive, visible and unpadded (`ArgsLiveF4`'s (L1) and its `GlobalConstAid`
  -- clause)
  have hgl : ∃ b r k, μ0.ι.blockOf aid = some (b, r) ∧ s1.mem.meta? b = some k ∧ k.kind = .global ∧
      k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ0.pad b o = false := by
    subst hpv
    cases hpr with
    | alloc _ _ b base hb =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hmeta
      obtain ⟨hl, hh⟩ := hlive k hk
      exact ⟨b, base, k, hb, hk, hkind k hk, hl, hh, hpad⟩
  have hAL : ArgsLiveF4 μ0 (mainPosArgc df b0 s0 pv) s1.mem (mainArgs pv)
      [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨fun x hx p hp => ?_, fun w hw => ?_, fun x hx aid' ha => ?_⟩
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [RelF3.dvPtrs] at hp
      · simp only [RelF3.dvPtrs, List.mem_singleton] at hp; subst hp hpv; exact Or.inl ⟨aid, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rfl
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [RelF3.dvAids] at ha
      · subst hpv
        simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha
        subst ha
        obtain ⟨b, r, k, hb, hk, hg, hl, hh, hp⟩ := hgl
        exact ⟨fun _ => ⟨b, r, k, hb, hk, hl, hh, hp⟩, Or.inl ⟨b, r, k, hb, hk, Or.inl hg⟩⟩
  -- `ArgvOnly`: the locals are `argc` (no allocation) and `argv`, which is `argvOf df`
  obtain ⟨x0, x1, hxs⟩ : ∃ x0 x1, df_args df = [x0, x1] := by
    match h : df_args df, hlen with
    | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
  have hex : Equiv.Corr.argvOf df = some x1 := by
    simp [Equiv.Corr.argvOf, hxs, hn, Equiv.Fragment.isMain]; decide +kernel
  have hAO : ArgvOnly4 μ0 (Equiv.Corr.argvOf df) (mainPosArgc df b0 s0 pv) s1.mem := by
    intro i v hv hne aid' ha
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; simp [RelF3.dvAids] at ha
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  -- `LocalsInLogG` at the entry: `argc` carries no allocation, and `argv` is the excepted `argvOf df`
  have hLG : LocalsInLogG q (mainPosArgc df b0 s0 pv) (Equiv.Corr.argvOf df) := by
    intro i v hv hne aid' ha
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; simp [RelF3.dvAids] at ha
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  -- `NoFrag4` at the entry: the globals' clause is `NoFragG`; the locals are `argc` (no pointer)
  -- and `argv`, which is the excepted `argvOf df`
  have hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ0 s1 (Equiv.Corr.argvOf df)
      (locals (mainPosArgc df b0 s0 pv).st) := by
    refine fun b o q j as hfr => ⟨hNFG b o q j as hfr, fun i v hv hne p hp => ?_⟩
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; cases hp
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  obtain ⟨n, d, w, b, hH, hb, hAt, hRF4⟩ :=
    R_F4_callee_entry_at q ws m F s0.2.2 o μ0 hC hT hf hdf hb0 _ hret _ _ hA s0 rfl s1
    (fun x hx => by rw [hact] at hx; exact absurd hx List.not_mem_nil) hM
    (inF4L_attrs_a hL hf) hAF hG hGLog hLib _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim)
    (fun _ b _ k fam _ hk hs => (hNH b k fam hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [mainPosArgc] at h,
      fun _ _ h => by simp [mainPosArgc] at h⟩ hGL hPd hLG hMLG hCG hNF (actsF4_nil hacts) hBK hos
  exact ⟨n, hRF4, d, w, hH, Or.inl ⟨0, b, _, _, hAt,
    curL_start_argc n hR hf hty (hM_of_InF4L_a hL f fn hf).1 (inF4L_norec_a hL)
      (inF4L_attrs_a hL hf) hact hmeta hb, hos⟩⟩


end Equiv.Whole.LibOkExactF4Entry
