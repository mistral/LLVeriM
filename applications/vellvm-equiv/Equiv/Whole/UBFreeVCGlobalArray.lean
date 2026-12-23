import Equiv.Whole.UBFreeVCGADefs
import Equiv.Whole.UBFreeVCProofs
import Equiv.Sim.InstrF4Mem
import Equiv.Sim.LCfg

/-!
# `vc_global_array`, the call half and the assembly

`global_array.ll`'s `@main` (block 0): `%0 = gep inbounds [3 x i32], ptr @a, i64 0, i64 1`, `load i32
%0, align 4` (`20`), `load [3 x i32] @a, align 4` (`[10,20,30]`), `extractvalue … 2` (`30`), `add`,
`ret i32 50`. From any state satisfying `GAInit` (`UBFreeVCGADefs`, the interface with the
`initModule` half) and at every oracle, LLVM2Lean's call of `@main` returns `i32 50` (`ga_call`),
by symbolic execution of the block: the `gep` by `gep_step` (block size 12 from `GAInit`), the two
loads by `load1`/`load2` (bytes from `GAInit`'s contents, `Mem.loadU_eq`, `Mem.check_eq_ok_iff`).
`ga_call_triple` is its `noUB` triple, the call premise of `vc_of_call_nodecls`.

`vc_global_array_of_init` assembles `VC` from the `initModule` triple `InitGA` (the other half,
stated here as a `Prop`); with it, `vc_global_array` and `ubfree_global_array` follow
(`ubfree_global_array_of_vc`).
-/

namespace Equiv.Whole.UBFreeVC.GA

open Std.WP LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.InstrF4Mem Equiv.Whole.UBFreeVC

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

section
variable [Who]

abbrev fn0 : Func := gaM.funcs[0]
abbrev s1 (s : St) : St := enterSt {} 0 (fn0.attrs.meet {}) s

theorem s1_accessFree (s : St) (ht : s.tagged = false) (ha : s.acts = []) : (s1 s).accessFree = true := by
  simp [enterSt, StG.accessFree, ht, ha, FnAttrs.act]
  -- accessFree's errno conjunct (llvm2lean IR/Sem/State.lean:1365-1367); fn0's memory
  -- effects are the default `{}`, whose `errnomem` is `readwrite`
  exact ⟨rfl, .inr rfl⟩

theorem gep_step (s : St) (h : GAInit s) (o : Orc) : 
  Equiv.Ops.runMG o (gep { inbounds := true, nusw := false, nuw := false } (Ty.arr 3 (Ty.int 32)) (.val p1) [⟨64, .val 0#64⟩, ⟨64, .val 1#64⟩] 0) (s1 s) = .ok (.val ⟨1, 4, []⟩) := by
  obtain ⟨k, hk, hsz, -⟩ := h.block
  have hk' : (s1 s).mem.meta? 1 = some k := hk
  have i0 : idx64 (0#64) = (0, true, true) := by decide
  have i1 : idx64 (1#64) = (1, true, true) := by decide
  simp [gep, blockSize?_mem, Equiv.Ops.runMG, i0, i1, gepTerms, gepWalk, Ty.allocSize, gepNoOverflow, partialSums, inI64]
  have h4 : (Ty.int 32).layout.allocSize = 4 := by decide
  simp [h4, getMem, M.run_get_bind, hk', hsz]
  done

theorem byte_eq (s : St) (h : GAInit s) (o : Nat) (ho : o < 12) : (s1 s).mem.byteAt 1 o = bytes0[o]! := by
  have hc : (s1 s).mem.contents = Mem.writeList ∅ 1 0 bytes0 := h.contents
  have hlen : bytes0.length = 12 := by decide
  have := Mem.getD_writeList_inside ∅ 1 0 bytes0 o (by rw [hlen]; exact ho)
  simp only [Nat.zero_add] at this
  simp only [Mem.byteAt, hc, this]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact ho)]

theorem bytes0_nofrag_all : (bytes0.all fun b => match b with | .frag .. => false | _ => true) = true := by
  decide

theorem bytes0_nofrag (o : Nat) (p : Ptr) (i : Fin 8) (as : AddrSpace) : bytes0[o]! ≠ .frag p i as := by
  intro h
  by_cases ho : o < bytes0.length
  · have := List.all_eq_true.mp bytes0_nofrag_all (bytes0[o]) (List.getElem_mem ho)
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ho] at h
    simp only [Option.getD_some] at h
    rw [h] at this; simp at this
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
    simp [default, Byte.poison] at h

/-- v0.3.1's `IntReadOK` for a read inside `@a`: its bytes are `bytes0`'s, which hold no pointer
fragment (`InstrF3LoadGep.intReadOK_of_noFrag`). -/
theorem ga_intReadOK (s : St) (h : GAInit s) (t : Ty) (q : Ptr) (a : Nat) (hq : q.blk = 1)
    (hin : q.off.toNat + t.storeSize ≤ 12) : IntReadOK (s1 s) t (.val q) a := by
  refine Equiv.Sim.InstrF3.intReadOK_of_noFrag fun p i as hm => ?_
  simp only [Mem.readBytes, List.mem_map, List.mem_range] at hm
  obtain ⟨j, hj, he⟩ := hm
  rw [hq, byte_eq s h _ (by omega)] at he
  exact bytes0_nofrag _ p i as he

theorem load1 (s : St) (h : GAInit s) :
    (s1 s).mem.loadU (.int 32) (.val ⟨1, 4#64, []⟩) (alignOr (.int 32) 4) = .ok (.int 32 (.val 20#32)) := by
  have hb := byte_eq s h
  obtain ⟨k, hk, hsz, hal, hkd, hlv, hhd, had⟩ := h.block
  have hk' : (s1 s).mem.meta? 1 = some k := hk
  have hcheck : (s1 s).mem.check ⟨1, 4#64, []⟩ (Ty.int 32).storeSize (alignOr (.int 32) 4) .read = .ok k := by
    rw [Mem.check_eq_ok_iff]
    refine ⟨by decide, hk', by rw [hlv]; decide, hhd, ?_⟩
    simp [hsz, hal, alignOr, hlv, Mem.reused]
    done
  rw [Mem.loadU_eq rfl hcheck]
  have hst : (Ty.int 32).storeSize = 4 := rfl
  have hl : (k.live = Live.dead) = False := by rw [hlv]; simp
  simp only [Mem.bytesOf, hl, ite_false, Mem.readBytes, hst, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil]
  rw [hb _ (by decide), hb _ (by decide), hb _ (by decide), hb _ (by decide)]
  rfl

theorem load2 (s : St) (h : GAInit s) :
    (s1 s).mem.loadU (.arr 3 (.int 32)) (.val p1) (alignOr (.arr 3 (.int 32)) 4) = .ok V0 := by
  have hb := byte_eq s h
  obtain ⟨k, hk, hsz, hal, hkd, hlv, hhd, had⟩ := h.block
  have hk' : (s1 s).mem.meta? 1 = some k := hk
  have hst : (Ty.arr 3 (Ty.int 32)).storeSize = 12 := by decide
  have hcheck : (s1 s).mem.check p1 (Ty.arr 3 (Ty.int 32)).storeSize (alignOr (.arr 3 (.int 32)) 4) .read = .ok k := by
    rw [Mem.check_eq_ok_iff]
    refine ⟨by decide, hk', by rw [hlv]; decide, hhd, ?_⟩
    simp [hsz, hal, alignOr, hlv, Mem.reused, hst]
  rw [Mem.loadU_eq rfl hcheck]
  have hl : (k.live = Live.dead) = False := by rw [hlv]; simp
  simp only [Mem.bytesOf, hl, ite_false, Mem.readBytes, hst, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil]
  have hb' : ∀ o, o < 12 → (s1 s).mem.byteAt 1 (BitVec.toNat (0 : BitVec 64) + o) = bytes0[o]! := fun o ho => by
    simpa using hb o ho
  rw [hb' 0 (by decide), hb' 1 (by decide), hb' 2 (by decide), hb' 3 (by decide), hb' 4 (by decide), hb' 5 (by decide),
    hb' 6 (by decide), hb' 7 (by decide), hb' 8 (by decide), hb' 9 (by decide), hb' 10 (by decide), hb' 11 (by decide)]
  rfl

theorem ga_insts : fn0.blocks[0].insts =
    [.gep { inbounds := true, nusw := false, nuw := false } (.arr 3 (.int 32)) (.const (.global 0 0))
        [(64, .const (.int 64 0#64)), (64, .const (.int 64 1#64))] 0,
      .load (.int 32) (.loc 0) 4 false {} none {},
      .load (.arr 3 (.int 32)) (.const (.global 0 0)) 4 false {} none {},
      .extractValue (.arr 3 (.int 32)) (.loc 2) [2],
      .bin .add {} 32 (.loc 1) (.loc 3) none] := rfl

theorem ga_term : fn0.blocks[0].term = .ret (some (.loc 4)) := rfl

abbrev ρ5 (q : Ptr) : Env := #[.ptr (.val q), .int 32 (.val 20#32), V0, .int 32 (.val 30#32), .int 32 (.val 50#32)]

theorem tail_eq (cfg : SemCfg) (call : CallTarget → M Ret) (q : Ptr) :
    instsB cfg gaM call 0 fn0 0 (.ret (some (.loc 4))) (((#[] : Env).push (.ptr (.val q))).push (.int 32 (.val 20#32)) |>.push V0)
      [.extractValue (.arr 3 (.int 32)) (.loc 2) [2], .bin .add {} 32 (.loc 1) (.loc 3) none] =
    termB cfg gaM call 0 fn0 (ρ5 q) (.ret (some (.loc 4))) := by
  simp [instsB, stepI, IR.execK, Inst.exec, liftM, monadLift, MonadLift.monadLift, IBinOp.run,
    IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, PVal.poisonIf,
    Opd.eval, Val.extractValue, Val.binOp, Val.asAgg, Val.asInt, IBinOp.eval, V0, ρ5]

theorem body_run (o : Orc) (s s₂ : St) (h : GAInit s)
    (hl : (leaveU fn0 (ρ5 ⟨1, 4#64, []⟩) (.ret (.int 32 (.val 50#32)))).run o (s1 s) = .ret [] (.ok (), s₂)) :
    (runBM (fnBody {} gaM (Module.call {} gaM) 0 fn0) (0, (([] : List Val).toArray))).run o (s1 s) =
      .ret [] (.ok (.ret (.int 32 (.val 50#32))), s₂) := by
  have hg : (s1 s).addrs.globals[0]? = some p1 := by
    have : (s1 s).addrs.globals = #[p1] := h.globals
    rw [this]; rfl
  refine run_runBM_ret ?_
  rw [fnBody_insts (b := fn0.blocks[0]) rfl, ga_insts, ga_term]
  rw [blockStep_gep4 (hp := run_eval_global _ 0 p1 o _ hg) (js := [⟨64, .val 0#64⟩, ⟨64, .val 1#64⟩]) (his := by rfl)]
  rw [gep_step s h o]
  dsimp only
  have haf : (s1 s).accessFree = true := s1_accessFree s h.tagged h.acts
  rw [blockStep_load4 (hA := haf) (hp := EvalsTo.of_pure rfl) (hR := ga_intReadOK s h _ _ _ rfl (by decide)) (hv := load1 s h) (hmd := rfl)]
  rw [blockStep_load4 (hA := haf) (hp := run_eval_global _ 0 p1 o _ hg) (hR := ga_intReadOK s h _ _ _ rfl (by decide)) (hv := load2 s h) (hmd := rfl)]
  rw [tail_eq]
  exact run_blockStep_ret rfl hl


theorem ga_call (o : Orc) (s : St) (h : GAInit s) :
    ∃ s₂, (Module.call {} gaM ⟨.fn 0, [], [], {}⟩).run o s =
      .ret [] (.ok (.ret (.int 32 (.val 50#32))), s₂) ∧ s₂.atexit = s.atexit := by
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := enterSt_frame (cfg := {}) (f := 0) (fn0.attrs.meet {}) s
  obtain ⟨s₂, hl, -, -, -, -, h4⟩ := leaveU_ret_F1 (o := o) (ρ := ρ5 ⟨1, 4#64, []⟩)
    (v := .int 32 (.val 50#32)) (fn := fn0) rfl rfl rfl rfl hfr hac hxs
  have ha : activeOK gaM s := by intro g hg; rw [h.active] at hg; cases hg
  exact ⟨s₂, run_call_ret (fn := fn0) rfl rfl (NorecOK.of_module rfl ha) (by simp [FrameRoom]) (body_run o s s₂ h hl),
    h4.trans hat⟩

end

theorem ga_call_triple :
    haveI : Who := Who.main
    Triple (Module.call {} gaM ⟨.fn 0, [], [], {}⟩ : M Ret) (fun _ s _ => GAInit s)
      (fun r _ _ _ => ∃ v, r = .ret v) noUB := by
  haveI : Who := Who.main
  refine (SemM.triple_iff _ _ _ _).2 fun o s _ hs => ?_
  obtain ⟨s₂, hr, -⟩ := @ga_call Who.main o s hs
  rw [SemM.wp_eq, hr]
  exact ⟨_, rfl⟩

/-- **The `initModule` half** (statement): `initModule gaM` from `StartPre` ends, without UB, in
`GAInit` with no exit handler. Its proof is the other half of `vc_global_array`. -/
def InitGA : Prop :=
  haveI : Who := Who.main
  Triple (initModule gaM : M Unit) (StartPre gaM "global_array.ll")
    (fun _ _ s _ => GAInit s ∧ s.atexit.handlers = []) noUB

/-- **Assembly**: the `initModule` half gives `VC` on `global_array.ll`, through
`vc_of_call_nodecls` (`global_array.ll` declares nothing) and `ga_call_triple`. -/
theorem vc_global_array_of_init (hi : InitGA) : vc_global_array_stmt :=
  vc_of_call_nodecls gaM "global_array.ll" 0 [] (fun _ s _ => GAInit s) rfl
    ExamplesRunF4.start_F4_global_array hi ga_call_triple

/-- With soundness: the instance `UBFreeF4Examples.ubfree_global_array_stmt`. -/
theorem ubfree_global_array_of_init (hi : InitGA) : UBFreeF4Examples.ubfree_global_array_stmt :=
  ubfree_global_array_of_vc vcgen_sound (vc_global_array_of_init hi)

end Equiv.Whole.UBFreeVC.GA
