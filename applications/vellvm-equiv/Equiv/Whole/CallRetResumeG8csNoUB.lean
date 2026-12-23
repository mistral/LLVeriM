import Equiv.Whole.CallRetResumeG8csUncond
import Equiv.Whole.ReachRF6G7NoUB
import Equiv.Whole.FnF4PtrLocalProof
import Equiv.Sim.HeapCallSim4

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Whole.RunHypG8csF6 (csM inF6_cs corrP_cs)
open Equiv.Whole.UBFreeF4AlignLUBFree (alloca_err_ne_ub blockStep_alloca1_err)
open Equiv.Whole.ReachRF6G7NoUB (cast_ok cast_ok_err exec_ptrtoint exec_inttoptr)

/-!
# g8_callee_store: the resume into @main with no LLVM2Lean UB or `ok`

`CallRetResumeG8csUncond.g8cs_resume_rf6_reached_full` concludes the reached resume into @main at
`wild := true`, or one of the disclosed LLVM2Lean alternatives: UB or `ok` of @main's segment
(before or at the `call`), or UB or `ok` of @put's segment at a related callee position. This file
refutes them all on g8_callee_store's module (`csM`), from any state that `initModule` reaches, and
states the success disjunct alone (`g8cs_resume_rf6_reached_noub`). The route is the one for g7
(`ReachRF6G7NoUB`), whose cast lemmas it uses.

* `put_body`: @put's entry block (`inttoptr i64 %x`, `store ptr %p, ptr %s`, `ret void`) returns
  `ok (.inr (.ret .unit))` from any state with no pending access in which `%s` is an alive, writable,
  8-byte, 8-aligned block at offset 0, at every call oracle.
* `main_prefix`: @main's entry block through `alloca i32`, `alloca ptr`, `ptrtoint %a` either ends in
  a non-UB error at every call oracle, or reaches the `call void @put(ptr %s, i64 %x)`
  (`CallF4.blockStep_call4`) from a state where `%s` is such a block.
* `main_err`: so at the oracle that throws `unsupported` at every call, @main's segment ends in a
  non-UB error. That refutes both @main disjuncts (UB, `ok`) and the UB disjunct of the prefix.
* `g8cs_resume_seg`: `CallRetResumeG8csF6.g8cs_resume`, with the call alternative's
  LLVM2Lean data (target, arguments, call-time state, `thenL` factorization) exposed in the callee
  disjunct. Its statement in `CallRetResumeG8csF6` is used by `.resume.pin`.
* `callee_ret`: the target is @put's (`FnF4PtrLocalProof.target_pin` against `main_prefix`), so the
  callee's entry segment is `put_body`'s run and returns `ok (.inr …)`. That refutes the callee's UB
  and jump disjuncts.

Rule 6: the reached instance is `g8cs_resume_rf6_reached_noub` itself (real `initModule`, real
@main run, at `oracleOf6 csP csM file`). Mutation: `CallRetWildReachedF6.g8cs_ret_wild` (at
`wild := false`, @put's `ret void` is not related). Out of scope: pinning `x2`'s code to
`csMainB0.blk_code.drop 4`.
-/

set_option autoImplicit false

namespace Equiv.Whole.CallRetResumeG8csNoUB

/-- **@put's entry block returns `ok`**: from a state with no pending access where `q2`'s block is
alive, writable, 8 bytes, 8-aligned and `q2` is at offset 0, `inttoptr`, `store` and `ret void` run
to `ok (.inr (.ret .unit))` at every call oracle `Y`. -/
theorem put_body (o : Orc) (sC : St) (q2 : Ptr) (x : BitVec 64) (k : BlockMeta) (Y : CallTarget → M Ret)
    (hA : sC.accessFree = true) (hk : sC.mem.meta? q2.blk = some k) (hks : k.size = 8)
    (hka : k.align = 8) (hkl : k.live = .alive) (hkh : k.hidden = false) (hkk : k.readOnly = false)
    (hq0 : q2.blk ≠ 0) (hqo : q2.off = 0) :
    ∃ s', (letI : Who := Who.main; (blockStep (fnBody {} csM Y 0 csM.funcs[0]
      (0, [Val.ptr (.val q2), .int 64 (.val x)].toArray))).run o
        (enterSt {} 0 (csM.funcs[0].attrs.meet {}) sC)) = .ret [] (.ok (.inr (.ret .unit)), s') := by
  letI : Who := Who.main
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 csM.funcs[0] sC (by decide +kernel) hA
  have hkE : (enterSt {} 0 (csM.funcs[0].attrs.meet {}) sC).mem.meta? q2.blk = some k := by
    simpa [enterSt, pushMem, Mem.pushFrame, Mem.meta?] using hk
  have hfr : (enterSt {} 0 (csM.funcs[0].attrs.meet {}) sC).mem.frames ≠ [] := by
    simp [enterSt, pushMem, Mem.pushFrame]
  generalize enterSt {} 0 (csM.funcs[0].attrs.meet {}) sC = s at hAs hkE hfr
  rw [fnBody_insts (b := csM.funcs[0].blocks[0]) rfl]
  have hterm : csM.funcs[0].blocks[0].term = .ret none := rfl
  rw [show csM.funcs[0].blocks[0].insts =
      [.cast .inttoptr {} (.int 64) (.ptr 0) (.loc 1),
       .store (.ptr 0) (.loc 2) (.loc 0) 8 false none {}] from rfl]
  obtain ⟨res, sole, hi2p⟩ := exec_inttoptr ([Val.ptr (.val q2), .int 64 (.val x)].toArray) (.loc 1)
      ({} : SemCfg).fp ((Inst.cast .inttoptr {} (.int 64) .ptr (.loc 1)).i2pSlice csM.funcs[0] 0) o s x
      (Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp))
  rw [cast_ok (o := o) (s := s) (h := hi2p)]
  have hchk : s.mem.check q2 Ty.ptr.storeSize (alignOr Ty.ptr 8) .write = .ok k := by
    rw [Mem.check_eq_ok_iff]
    refine ⟨hq0, hkE, by simp [hkl], hkh, fun _ => ⟨hkl, hkk⟩, ?_, ?_, ?_, by simp⟩
    · rw [hqo, hks]; decide
    · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
    · rw [hqo]; exact .inl (by decide)
  have hst : s.mem.store Ty.ptr (.val q2) (.ptr (.noprov x res sole (s.i2pStamp x)))
      (alignOr Ty.ptr 8) = .ok (s.mem.writeBytes q2.blk q2.off.toNat (Bytes.ofRaw 8 x.toNat 0)) := by
    simp only [Mem.store, Mem.deref]
    rw [show Ty.ptr.storable = true from rfl,
      show Ty.ptr.admits (Val.ptr (PPtr.noprov x res sole (s.i2pStamp x))) = true from rfl]
    simp only [bind, Except.bind, hchk, ite_true]; rfl
  rw [Equiv.Sim.InstrF6Mem.blockStep_store6 (pp := .val q2) (hA := hAs)
    (hv := Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp))
    (hp := Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp))
    (hpp := .inr (.inl ⟨q2, rfl⟩)) (hst := hst)]
  obtain ⟨m'', hpop⟩ : ∃ m'', (s.setMem (s.mem.writeBytes q2.blk q2.off.toNat
      (Bytes.ofRaw 8 x.toNat 0))).mem.popFrame = .ok m'' := by
    unfold Mem.popFrame
    split
    · rename_i h; simp [Mem.writeBytes] at h; exact absurd h hfr
    · exact ⟨_, rfl⟩
  have hpa : csM.funcs[0].paramAttrs = [{}, {}] := by decide +kernel
  have hra : csM.funcs[0].retAttrs = {} := by decide +kernel
  have hl := run_leaveU_ret (fn := csM.funcs[0])
    (ρ := ((#[Val.ptr (PPtr.val q2), Val.int 64 (PVal.val x)].push
      (Val.ptr (PPtr.noprov x res sole (StG.i2pStamp s x)))).push Val.unit)) (v := .unit) (o := o)
    (by decide +kernel) (by decide +kernel)
    (by rw [hpa]; rfl) (by simp [Func.outerWhy?, hpa, hra, retViol])
    (by rw [show Val.unit.argRooted = false from rfl, Bool.and_false]) hpop
  rw [instsB_nil, hterm]
  simp only [termB, leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
  rw [run_bind_ret hl]
  exact ⟨_, rfl⟩

/-- `@put(ptr %s, i64 %x)`, the call of @main's entry block. -/
def putCall : LLVM2Lean.IR.Call :=
  { callee := .defined 0, fty := ⟨[.ptr 0, .int 64], .void, false⟩,
    args := [⟨.ptr 0, .loc 1, {}⟩, ⟨.int 64, .loc 2, {}⟩] }

/-- @main's entry block's instructions. -/
theorem main_insts : csM.funcs[1].blocks[0].insts =
    [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false,
     .alloca (.ptr 0) 32 (.const (.int 32 1)) 8 false,
     .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 0),
     .call putCall,
     .load (.ptr 0) (.loc 1) 8 false {} none {},
     .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 4),
     .icmp .eq false (.int 64) (.loc 5) (.loc 2)] := rfl

/-- **@main's entry block up to the call**: from any state `initModule` reaches, either the block
ends in a non-UB error at every call oracle (an `alloca` or the `ptrtoint` fails), or there is a
call-time state `sC` where `%s`'s pointer `q2` satisfies `put_body`'s premises, and at every call
oracle `Y` the block's run is `Y`'s run of `@put(q2, x)` from `sC`, then a continuation `kL`. -/
theorem main_prefix (o : Orc) (s1 : St)
    (hrun : (letI : Who := Who.main; (initModule csM : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), s1)) :
    (∀ Y : CallTarget → M Ret, ∃ (e : Outcome) (s' : St), (∀ w, e ≠ .ub w) ∧
      (letI : Who := Who.main; (blockStep (fnBody {} csM Y 1 csM.funcs[1] (0, #[]))).run o
        (enterSt {} 1 (csM.funcs[1].attrs.meet {}) s1)) = .ret [] (.error e, s')) ∨
    ∃ (q2 : Ptr) (x : BitVec 64) (k : BlockMeta) (sC : St),
      sC.accessFree = true ∧ sC.mem.meta? q2.blk = some k ∧ k.size = 8 ∧ k.align = 8 ∧
      k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ q2.blk ≠ 0 ∧ q2.off = 0 ∧
      ∀ Y : CallTarget → M Ret, ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
        (letI : Who := Who.main; (blockStep (fnBody {} csM Y 1 csM.funcs[1] (0, #[]))).run o
          (enterSt {} 1 (csM.funcs[1].attrs.meet {}) s1)) =
        Equiv.Sim.Call.thenK ((Y ⟨.fn 0, [.ptr (.val q2), .int 64 (.val x)], [.ptr 0, .int 64], {}⟩).run o sC) kL := by
  letI : Who := Who.main
  have hA := Equiv.Whole.EntryF6LSet.initModule_accessFree6 inF6_cs corrP_cs hrun
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 1 csM.funcs[1] s1 (by decide +kernel) hA
  generalize hs : enterSt {} 1 (csM.funcs[1].attrs.meet {}) s1 = s at hAs
  have hfb : ∀ Y : CallTarget → M Ret, fnBody {} csM Y 1 csM.funcs[1] (0, #[]) =
      instsB {} csM Y 1 csM.funcs[1] 0 csM.funcs[1].blocks[0].term #[]
      [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false,
       .alloca (.ptr 0) 32 (.const (.int 32 1)) 8 false,
       .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 0),
       .call putCall,
       .load (.ptr 0) (.loc 1) 8 false {} none {},
       .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 4),
       .icmp .eq false (.int 64) (.loc 5) (.loc 2)] := fun Y => by
    rw [fnBody_insts (b := csM.funcs[1].blocks[0]) rfl, main_insts]
  simp only [hfb]
  cases hal : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).alloca (Ty.int 32).allocSize
      (alignOr (.int 32) 4) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) with
  | error e =>
    left; intro Y
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} csM Y 1 csM.funcs[1] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) e hal
    exact ⟨e, s', alloca_err_ne_ub hal (by decide +kernel), h⟩
  | ok r =>
  obtain ⟨q, m2⟩ := r
  generalize hs2 : ((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
      (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.int 32).allocSize))).setMem m2 = s2
  have hA2 : s2.accessFree = true := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hAs
  have hst1 : ∀ Y : CallTarget → M Ret, ∀ rest : List Inst,
      (blockStep (instsB {} csM Y 1 csM.funcs[1] 0 csM.funcs[1].blocks[0].term #[]
        (.alloca (.int 32) 32 (.const (.int 32 1)) 4 false :: rest))).run o s =
      (blockStep (instsB {} csM Y 1 csM.funcs[1] 0 csM.funcs[1].blocks[0].term
        ((#[] : Env).push (.ptr (.val q))) rest)).run o s2 := fun Y rest => by
    rw [← hs2]; exact Equiv.Sim.InstrF3.blockStep_alloca1 {} csM Y 1 csM.funcs[1] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) q m2 hal
  simp only [hst1]
  cases hal2 : (MemInst.charged s2.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.ptr 0).allocSize)).alloca (Ty.ptr 0).allocSize
      (alignOr (.ptr 0) 8) false (o.int (FVM.HasTicks.tick s2 FVM.ChoiceKind.int)) with
  | error e =>
    left; intro Y
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} csM Y 1 csM.funcs[1] 0 _ _ _ o s2 _ 8
      rfl (by decide +kernel) e hal2
    exact ⟨e, s', alloca_err_ne_ub hal2 (by decide +kernel), h⟩
  | ok r =>
  obtain ⟨q2, m3⟩ := r
  generalize hs3 : ((FVM.HasTicks.bump s2 FVM.ChoiceKind.int).setMem
      (MemInst.charged s2.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.ptr 0).allocSize))).setMem m3 = s3
  have hA3 : s3.accessFree = true := by rw [← hs3]; simpa [FVM.HasTicks.bump] using hA2
  have hst2 : ∀ Y : CallTarget → M Ret, ∀ rest : List Inst,
      (blockStep (instsB {} csM Y 1 csM.funcs[1] 0 csM.funcs[1].blocks[0].term ((#[] : Env).push (.ptr (.val q)))
        (.alloca (.ptr 0) 32 (.const (.int 32 1)) 8 false :: rest))).run o s2 =
      (blockStep (instsB {} csM Y 1 csM.funcs[1] 0 csM.funcs[1].blocks[0].term
        (((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q2))) rest)).run o s3 := fun Y rest => by
    rw [← hs3]; exact Equiv.Sim.InstrF3.blockStep_alloca1 {} csM Y 1 csM.funcs[1] 0 _ _ _ o s2 _ 8
      rfl (by decide +kernel) q2 m3 hal2
  simp only [hst2]
  -- `%x = ptrtoint ptr %a to i64`
  rcases exec_ptrtoint (((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q2))) (.loc 0) ({} : SemCfg).fp
      o s3 q (Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp)) with h | ⟨e, he, h⟩
  case inr =>
    left; intro Y
    exact ⟨e, s3, he, by rw [cast_ok_err (o := o) (s := s3) (e := e) (h := h)]⟩
  have hst3 : ∀ Y : CallTarget → M Ret, ∀ rest : List Inst,
      (blockStep (instsB {} csM Y 1 csM.funcs[1] 0 csM.funcs[1].blocks[0].term
        (((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q2)))
        (.cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 0) :: rest))).run o s3 =
      (blockStep (instsB {} csM Y 1 csM.funcs[1] 0 csM.funcs[1].blocks[0].term
        ((((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q2))).push
          (.int 64 ((PPtr.val q).toInt s3.mem 64))) rest)).run o (s3.expose q) :=
    fun Y rest => cast_ok {} csM Y 1 csM.funcs[1] 0 _ _ rest _ _ _ _ _ o s3 _ _ (h _)
  simp only [hst3]
  have hA4 : (s3.expose q).accessFree = true := by
    simpa [StG.expose, StG.noteHeld, StG.accessFree] using hA3
  have hm2s : m2.blocks.size = s.mem.blocks.size + 1 := by
    obtain ⟨_, _, _, _, _, _, _, hm⟩ := Mem.alloca_eq_ok hal
    rw [hm]; simp
  have hqb : q.blk ≠ q2.blk := by
    obtain ⟨_, _, _, _, _, _, hq, _⟩ := Mem.alloca_eq_ok hal
    obtain ⟨_, _, _, _, _, _, hq2, _⟩ := Mem.alloca_eq_ok hal2
    rw [hq, hq2]
    have : s2.mem = m2 := by rw [← hs2]; rfl
    show s.mem.blocks.size ≠ s2.mem.blocks.size
    rw [this, hm2s]; omega
  obtain ⟨x, hx⟩ : ∃ x : BitVec 64, (PPtr.val q).toInt s3.mem 64 = .val x := by
    have hs3m : s3.mem = m3 := by rw [← hs3]; rfl
    have hs2m : s2.mem = m2 := by rw [← hs2]; rfl
    obtain ⟨_, _, _, _, _, _, hq, hm⟩ := Mem.alloca_eq_ok hal
    have hk : m3.meta? q.blk ≠ none := by
      rw [Mem.meta?_alloca hal2 hqb]
      show s2.mem.meta? q.blk ≠ none
      rw [hs2m, hm, hq]; simp [Mem.meta?]
    obtain ⟨k, hk'⟩ := Option.ne_none_iff_exists'.mp hk
    have hqt : q.inrFree = true := by rw [hq]; rfl
    refine ⟨(k.addr + q.off).setWidth 64, ?_⟩
    simp only [PPtr.toInt, PPtr.addr?, Mem.addrOf, hs3m, hk', Option.map_some, PPtr.inrFree, hqt,
      ite_true]
  rw [hx]
  generalize hs4 : s3.expose q = s4 at hA4
  have hs3m : s3.mem = m3 := by rw [← hs3]; rfl
  obtain ⟨k, hk, hks, hka, hkl, hkh, hkk⟩ : ∃ k, s4.mem.meta? q2.blk = some k ∧ k.size = 8 ∧
      k.align = 8 ∧ k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false := by
    obtain ⟨_, _, _, _, _, _, hq2, hm⟩ := Mem.alloca_eq_ok hal2
    rw [← hs4, St.mem_expose, Equiv.Sim.MemEscapeF6.meta?_escape, hs3m, hm, hq2]
    simp [Mem.meta?]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hq2z : q2.blk ≠ 0 ∧ q2.off = 0 := by
    obtain ⟨_, _, _, _, _, _, hq2, _⟩ := Mem.alloca_eq_ok hal2
    have : s2.mem = m2 := by rw [← hs2]; rfl
    rw [hq2]; refine ⟨?_, rfl⟩; show s2.mem.blocks.size ≠ 0
    rw [this, hm2s]; omega
  right
  refine ⟨q2, x, k, s4, hA4, hk, hks, hka, hkl, hkh, hkk, hq2z.1, hq2z.2, fun Y => ?_⟩
  -- `call void @put(ptr %s, i64 %x)`
  have hC : Equiv.Sim.CallF4.CallF4 (o := o) csM
      ((((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q2))).push (.int 64 (.val x))) putCall 0
      csM.funcs[0] [.ptr (.val q2), .int 64 (.val x)] s4 :=
    { callee := rfl, func := rfl, fty := by decide +kernel, varargs := rfl, argAttrs := rfl,
      attrs := rfl, retAttrs := rfl, md := rfl, cc := rfl, fnParams := by decide +kernel,
      fnRet := by decide +kernel, len := rfl,
      eval := by
        intro j a w ha hw
        match j, ha, hw with
        | 0, ha, hw =>
          simp [putCall] at ha hw; subst ha hw
          have h : Equiv.Sim.InstrF4Mem.EvalsTo
              ((((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q2))).push (.int 64 (.val x)))
              (.loc 1) o s4 (.ptr (.val q2)) := Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp)
          exact @h
        | 1, ha, hw =>
          simp [putCall] at ha hw; subst ha hw
          have h : Equiv.Sim.InstrF4Mem.EvalsTo
              ((((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q2))).push (.int 64 (.val x)))
              (.loc 2) o s4 (.int 64 (.val x)) := Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp)
          exact @h
      plain := by
        intro w hw
        simp at hw
        rcases hw with rfl | rfl
        · exact Equiv.Sim.CallF3.plainVS_ptr hk
        · exact Equiv.Sim.CallF3.plainVS_of_plainV (Equiv.Sim.HeapCallSim4.plainV_int x) }
  obtain ⟨kL, hcall, -⟩ := Equiv.Sim.CallF4.blockStep_call4 (cfg := {}) (call := Y) (f := 1)
    (caller := csM.funcs[1]) (lb := 0)
    (k := fun v => instsB {} csM Y 1 csM.funcs[1] 0 csM.funcs[1].blocks[0].term
      (((((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q2))).push (.int 64 (.val x))).push v)
      [.load (.ptr 0) (.loc 1) 8 false {} none {},
       .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 4),
       .icmp .eq false (.int 64) (.loc 5) (.loc 2)])
    hC (by decide) (by decide)
  exact ⟨kL, hcall⟩

/-- **@main's segment ends in a non-UB error at some oracle**: either its prefix fails without UB at
every call oracle (`main_prefix`), or the call to @put is reached, and the oracle that throws
`unsupported` at every call stops it there (`thenK_err`). -/
theorem main_err (o : Orc) (s1 : St) (n : Nat)
    (hrun : (letI : Who := Who.main; (initModule csM : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), s1)) :
    ∃ (X : CallTarget → M Ret) (e : Outcome) (s' : St), (∀ w, e ≠ .ub w) ∧
      (GlueF4.entryL4 csM o 1 csM.funcs[1] [] s1 n).run X = .ret [] (.error e, s') := by
  letI : Who := Who.main
  let X : CallTarget → M Ret := fun _ => throw (Outcome.unsupported "probe")
  show ∃ (X : CallTarget → M Ret) (e : Outcome) (s' : St), (∀ w, e ≠ .ub w) ∧
    (blockStep (fnBody {} csM (GlueF4.declFix csM X) 1 csM.funcs[1] (0, #[]))).run o
      (enterSt {} 1 (csM.funcs[1].attrs.meet {}) s1) = .ret [] (.error e, s')
  rcases main_prefix o s1 hrun with h | ⟨q2, x, k, sC, -, -, -, -, -, -, -, -, -, h⟩
  · obtain ⟨e, s', he, h⟩ := h (GlueF4.declFix csM X)
    exact ⟨X, e, s', he, h⟩
  · obtain ⟨kL, h⟩ := h (GlueF4.declFix csM X)
    refine ⟨X, .unsupported "probe", sC, ⟨fun w hw => (by cases hw), ?_⟩⟩
    rw [h, GlueF4.declFix_fn]
    simp only [X, FVM.SemM.run_throw]
    unfold Equiv.Sim.Call.thenK; simp

/-- **The call of @main's segment is @put's, and @put's entry segment returns**: a factorization of
@main's segment through a call `thenL` (the lock's call alternative) has @put's target, and from its
call-time state @put's entry block runs `inttoptr`, `store`, `ret void` to an `ok` return
(`main_prefix`, `FnF4PtrLocalProof.target_pin`, `put_body`). -/
theorem callee_ret (o : Orc) (s1 : St) (n : Nat)
    (hrun : (letI : Who := Who.main; (initModule csM : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), s1))
    {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {sC : St}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (hg : csM.funcs[g]? = some fng)
    (hcl : ∀ X, (GlueF4.entryL4 csM o 1 csM.funcs[1] [] s1 n).run X =
      Equiv.Whole.GlueF1.thenL ((X ⟨.fn g, vs, tys, {}⟩).run o sC) (kL X)) (n' : Nat)
    (X : CallTarget → M Ret) :
    ∃ s', (GlueF4.entryL4 csM o g fng vs sC n').run X = .ret [] (.ok (.inr (.ret .unit)), s') := by
  letI : Who := Who.main
  have hcl' : ∀ X, (GlueF4.entryL4 csM o 1 csM.funcs[1] [] s1 n).run X =
      (blockStep (fnBody {} csM (GlueF4.declFix csM X) 1 csM.funcs[1] (0, #[]))).run o
        (enterSt {} 1 (csM.funcs[1].attrs.meet {}) s1) := fun _ => rfl
  rcases main_prefix o s1 hrun with h | ⟨q2, x, k, sC', hA, hk, hks, hka, hkl, hkh, hkk, hq0, hqo, h⟩
  · exfalso
    let X0 : CallTarget → M Ret := fun _ => throw (Outcome.ub "probe")
    obtain ⟨e, s', he, h0⟩ := h (GlueF4.declFix csM X0)
    have e1 := (hcl X0).symm.trans ((hcl' X0).trans h0)
    simp only [X0, FVM.SemM.run_throw, Equiv.Whole.GlueF1.thenL, FVM.T.ret_bind,
      FVM.T.prepend_nil] at e1
    simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.error.injEq] at e1
    exact he _ e1.2.1.symm
  · have h' : ∀ X, (GlueF4.entryL4 csM o 1 csM.funcs[1] [] s1 n).run X =
        Equiv.Whole.GlueF1.thenL ((X ⟨.fn 0, [.ptr (.val q2), .int 64 (.val x)], [.ptr 0, .int 64], {}⟩).run o sC')
          (Classical.choose (h (GlueF4.declFix csM X))) := fun X => by
      exact (hcl' X).trans (Classical.choose_spec (h (GlueF4.declFix csM X)))
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Equiv.Whole.FnF4PtrLocalProof.target_pin hcl h'
    have hfng : fng = csM.funcs[0] := by
      have : csM.funcs[0]? = some csM.funcs[0] := rfl
      rw [this] at hg; exact (Option.some.inj hg).symm
    subst hfng
    exact put_body o sC q2 x k (GlueF4.declFix csM X) hA hk hks hka hkl hkh hkk hq0 hqo

section Resume
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith CorrP FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL entryV thenL)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (oracleOf6 Reach6 RunHypF6 VStep6 VSteps6)
open Equiv.Whole.GlueF6Step (StepF6 R_F6R)
open Equiv.Whole.RunHypG8csF6 (csP csV csM csPutDf csMainDf csPutB0 csMainB0 inF6_cs lower_cs corrP_cs
  cs_facts G8csFacts runHypF6_g8cs_of)
open Equiv.Whole.CallRetResumeG8csF6 (walkStep6W_of_parts g8cs_call_rf6_reached)
open Equiv.Whole.CallRetResumeG8csUncond (g8csFacts_of_reach)
open Vellvm.Semantics.DynamicValues (dvalue)

/-- **`CallRetResumeG8csF6.g8cs_resume` with the call alternative's LLVM2Lean data exposed.** The
proof is `g8cs_resume`'s, copied. Only the last disjunct differs: instead of "UB or `ok` of @put's
segment at a related callee position", it gives the call alternative's target `g`, callee `fng`,
arguments `vs`, types `tys`, call-time state `s1` and continuation `kL` (the factorization of
`cl.run` through `thenL`), and states UB or a jump (`ok (.inl j)`) of the callee's entry segment
`entryL4 csM o g fng vs s1 n`. That is what lets `g8cs_resume_rf6_reached_noub` pin the callee to
@put (`FnF4PtrLocalProof.target_pin`) and refute both by `put_body`. -/
theorem g8cs_resume_seg (file : String) {ws : List FnWit} {F : FTab} {genv : rmap dvalue} {μ : MemMap}
    {x : VPos} {cv : SegV} {cl : SegL} (hC : CorrWith ws (Equiv.Corr.lower csP) csM)
    (hrun : RunHypF6 csP) (hx : x.callers = [])
    (hR : R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ x cv cl true) :
    (∃ (μ2 : MemMap) (x1 x2 : VPos) (cv2 : SegV) (cl2 : SegL),
      VSteps6 (Equiv.Corr.lower csP) F x x1 ∧ x1.callers.length = 1 ∧
      VSteps6 (Equiv.Corr.lower csP) F x1 x2 ∧ x2.callers = [] ∧
      R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ2 x2 cv2 cl2 true) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) ∨
    (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X, cl.run X = .ret [] (.ok r, s')) ∨
    (∃ (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St) (n : Nat)
        (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
      csM.funcs[g]? = some fng ∧
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run (oracleOf6 csP csM file) s1) (kL X)) ∧
      ((∃ (msg' : String) (s' : St), ∀ X,
          (GlueF4.entryL4 csM (oracleOf6 csP csM file) g fng vs s1 n).run X = .ret [] (.error (.ub msg'), s')) ∨
       (∃ (j : Label × Env) (s' : St), ∀ X,
          (GlueF4.entryL4 csM (oracleOf6 csP csM file) g fng vs s1 n).run X = .ret [] (.ok (.inl j), s')))) := by
  have hp := inF6_cs
  have hc := corrP_cs
  have hLib := Equiv.Whole.GlueF6OracleParts.libOk6Stmt csP csM file hp hrun.2.1
  have hlock := Equiv.Whole.GlueF6FullParts.blockLock6F_of_F6W hp hc hC hrun F genv
    (oracleOf6 csP csM file) hLib.1
  have hS := hlock μ x cv cl hR
  have hnb : ∀ z, VSteps6 (Equiv.Corr.lower csP) F x z → ¬ GlueF6Step.Bad6 (Equiv.Corr.lower csP) F z :=
    fun z hz => GlueF6Step.runHypF6_not_bad6 hrun (Equiv.Whole.F6Mutations.Reach6.steps hR.2 hz)
  rcases hS with (h1 | h2 | h3 | h4 | h5) | h6 | h7 | h8 | h9
  · obtain ⟨v, w, st', s', μ', -, -, -, hL, -⟩ := h1
    exact .inr (.inr (.inl ⟨_, s', hL⟩))
  · obtain ⟨-, msg', s', -, hL⟩ := h2
    exact .inr (.inl ⟨msg', s', hL⟩)
  · obtain ⟨-, -, -, j', s', -, -, -, hL, -⟩ := h3
    exact .inr (.inr (.inl ⟨_, s', hL⟩))
  · obtain ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, -, -, -, -, -, -, -, -, -,
      hg, -, -, -, -, hcl, hle1, x1, hxx1, hl1, -, ⟨n0, hent⟩, hres⟩ := h4
    have hl : x1.callers.length = 1 := by rw [hl1, hx]; rfl
    have hx1 : x1.callers ≠ [] := fun h0 => by rw [h0] at hl; simp at hl
    -- @put's walk to its terminator
    have hp' := inF6_cs
    have hLO := hLib.1
    have hW : Equiv.Whole.RelF6Lock.WalkStep6 csP ws csM F genv (oracleOf6 csP csM file) true :=
      walkStep6W_of_parts (Equiv.Whole.GlueF6FullParts.stepParts6F_of_F6W hp' hc hC hrun) F genv _ hLO
    have hG : Equiv.Whole.ReachTwoFrameF6.InDef csPutDf x1.top := by
      rcases Equiv.Whole.RunHypG8csF6.cs_twoFrame hent.2 with ⟨h0, -⟩ |
        ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · exact absurd h0 hx1
      · exact hG
    obtain ⟨b, hb, k, hk⟩ := Equiv.Whole.ReachTwoFrameF6.inDef_drop hG
    obtain ⟨-, -, -, -, -, -, -, -, hgb, -, -, -, ⟨mdI, mdS, hpb⟩, -⟩ := cs_facts
    rw [hgb] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    have hnc : Equiv.Whole.RelF4.nUCalls x1.top.code = 0 := by
      rw [hk, hpb]
      rcases k with _ | _ | _ | k <;>
        simp [Equiv.Whole.RelF4.nUCalls, Equiv.Whole.RelF4.isUCall]
    rcases Equiv.Whole.ReachDriverF6.walkSteps6_R csP ws csM F genv (oracleOf6 csP csM file) hent
        x1.top.code [] (Equiv.Whole.ReachDriverF6.preSteps6_of_walkStep6 csP ws csM F genv _ hW hnc)
        (List.append_nil _).symm with
      ⟨μ2, y, hle2, hxy, hcy, hlogy, hyt, hR2⟩ | ⟨-, msg', s', -, hL⟩ | ⟨z, hz, -, hb⟩
    · -- the lock at @put's `ret void`
      have hnb2 : ∀ z, VSteps6 (Equiv.Corr.lower csP) F y z →
          ¬ GlueF6Step.Bad6 (Equiv.Corr.lower csP) F z :=
        fun z hz => GlueF6Step.runHypF6_not_bad6 hrun (Equiv.Whole.F6Mutations.Reach6.steps hR2.2 hz)
      rcases hlock μ2 y _ _ hR2 with (g1 | g2 | g3 | g4 | g5) | g6 | g7 | g8 | g9
      · obtain ⟨v, w, st', s', μ', hV, ⟨⟨fm, hfm⟩, hls⟩, hgl, hL, hFB, hle, hval, hwk, hMI, hSK, hFK, hKG,
          hAF, y', hyy', hy'c, hy't, hrt, hLE, hLM, hSL, hAI, hLK⟩ := g1
        obtain ⟨x2, hx2, hx2c, -, n', -, hR3⟩ :=
          hres μ' v w st' fm s' y' (hle2.trans hle) hval hwk
            (Equiv.Whole.F6Mutations.vsteps6_trans hxy hyy') (hy'c.trans hcy) hy't hrt hfm hls hgl hFB hAF
            (hMI fm hfm) hSK hFK hKG (hlogy.trans hLE) hLM hSL hAI hLK
        refine .inl ⟨μ', x1, x2, _, _, hxx1, hl, ?_, hx2c.trans hx, hR3⟩
        exact Equiv.Whole.F6Mutations.vsteps6_trans hxy
          (Equiv.Whole.F6Mutations.vsteps6_trans hyy' (.step hx2 (.refl _)))
      · obtain ⟨-, msg', s', -, hL⟩ := g2
        exact .inr (.inr (.inr ⟨g, fng, vs, tys, s1, n0, kL, hg, hcl, .inl ⟨msg', s', hL⟩⟩))
      · obtain ⟨-, -, -, j', s', -, -, -, hL, -⟩ := g3
        exact .inr (.inr (.inr ⟨g, fng, vs, tys, s1, n0, kL, hg, hcl, .inr ⟨_, s', hL⟩⟩))
      · exfalso
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, x3, _, hl3, _, ⟨_, hR3⟩, _⟩ := g4
        rcases Equiv.Whole.RunHypG8csF6.cs_twoFrame hR3.2 with ⟨h0, -⟩ |
          ⟨cl3, -, -, -, -, -, -, -, -, h0, -⟩
        · rw [h0, hcy] at hl3; rw [hl] at hl3; simp at hl3
        · rw [h0, hcy, hl] at hl3; simp at hl3
      · obtain ⟨z, hz, -, hb⟩ := Equiv.Whole.EndsF6.excusedVG_excusedV6 g5
        exact absurd hb (hnb2 z hz)
      · obtain ⟨z, hz, -, hb⟩ := g6
        exact absurd hb (hnb2 z hz)
      · exfalso
        obtain ⟨-, -, -, -, -, -, -, -, -, -, d, dc, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := g7
        obtain ⟨vd, hvd, -⟩ := hC.decl_at hd
        obtain ⟨-, -, hnd, -⟩ := cs_facts
        rw [lower_cs, hnd] at hvd
        simp [Equiv.Corr.keptDecls] at hvd
      · exact absurd g8 (Equiv.Whole.GlueF4.libOk_not_excusedL4 hLib _)
      · obtain ⟨-, msg', s', -, hL⟩ := g9
        exact .inr (.inr (.inr ⟨g, fng, vs, tys, s1, n0, kL, hg, hcl, .inl ⟨msg', s', hL⟩⟩))
    · exact .inr (.inr (.inr ⟨g, fng, vs, tys, s1, n0, kL, hg, hcl, .inl ⟨msg', s', hL⟩⟩))
    · exfalso
      exact GlueF6Step.runHypF6_not_bad6 hrun
        (Equiv.Whole.F6Mutations.Reach6.steps hent.2 hz) hb
  · obtain ⟨z, hz, -, hb⟩ := Equiv.Whole.EndsF6.excusedVG_excusedV6 h5
    exact absurd hb (hnb z hz)
  · obtain ⟨z, hz, -, hb⟩ := h6
    exact absurd hb (hnb z hz)
  · exfalso
    obtain ⟨-, -, -, -, -, -, -, -, -, -, d, dc, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := h7
    obtain ⟨vd, hvd, -⟩ := hC.decl_at hd
    obtain ⟨-, -, hnd, -⟩ := cs_facts
    rw [lower_cs, hnd] at hvd
    simp [Equiv.Corr.keptDecls] at hvd
  · exact absurd h8 (Equiv.Whole.GlueF4.libOk_not_excusedL4 hLib cl)
  · obtain ⟨-, msg', s', -, hL⟩ := h9
    exact .inr (.inl ⟨msg', s', hL⟩)

/-- g8_callee_store's `main` is its function 1. -/
theorem mainIdx_cs {f : FnId} (h : mainIdx csM = some f) : f = 1 := by
  have : mainIdx csM = some 1 := by decide +kernel
  rw [this] at h; exact (Option.some.inj h).symm

/-- **The resume into @main, reached at `wild := true` with no LLVM2Lean UB or `ok`; no premise**
`g8cs_resume_rf6_reached_full`'s
success disjunct alone: on g8_callee_store, from `@main`'s entry pair, both sides' real runs
(`initModule` at `oracleOf6 csP csM file`, then @main's entry block) reach the call position `y`
(`csMainB0.blk_code.drop 3`), step from it to a position `x1` one frame deep (@put), and from `x1`
to a position `x2` back in @main (`callers = []`) after @put's `ret void`, with `R_F6R … true` at
`x2`. The disjuncts of `g8cs_resume_rf6_reached` are refuted on LLVM2Lean's side:
* UB or `ok` of @main's segment (before or at the call): at the oracle that throws `unsupported` at
  every call, the segment ends in a non-UB error (`main_err`);
* UB or a jump of the callee's entry segment: the callee is @put (`callee_ret`, by
  `FnF4PtrLocalProof.target_pin` against `main_prefix`), whose entry block returns `ok`
  (`put_body`).
Mutation: at `wild := false`, @put's `ret void` is not related (`CallRetWildReachedF6.g8cs_ret_wild`,
cited in `CallRetResumeG8csF6`). The position of `x2` in @main's block (the `drop 4` pin) is not
stated here. -/
theorem g8cs_resume_rf6_reached_noub (file : String) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St),
      mainIdx csM = some f ∧ csM.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule csM : M Unit)).run (oracleOf6 csP csM file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ∃ (μ2 : MemMap) (y x1 x2 : VPos) (cv2 : SegV) (cl2 : SegL),
        y.callers = [] ∧ y.top.code = csMainB0.blk_code.drop 3 ∧
        VSteps6 (Equiv.Corr.lower csP) F y x1 ∧ x1.callers.length = 1 ∧
        VSteps6 (Equiv.Corr.lower csP) F x1 x2 ∧ x2.callers = [] ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ2 x2 cv2 cl2 true := by
  obtain ⟨ws, F, genv, f, fn, s1, n, _cv, hC, hmi, hf, hi, h⟩ :=
    g8cs_call_rf6_reached file g8csFacts_of_reach
  have hrun := runHypF6_g8cs_of g8csFacts_of_reach
  refine ⟨ws, F, genv, f, fn, s1, hmi, hf, hi, ?_⟩
  have hf1 := mainIdx_cs hmi
  subst hf1
  obtain ⟨_, hfn⟩ := Array.getElem?_eq_some_iff.mp hf
  subst hfn
  obtain ⟨X0, e0, s0, he0, h0⟩ := main_err (oracleOf6 csP csM file) s1 n hi
  rcases h with ⟨μ, y, hy, hyc, hR⟩ | ⟨msg, s', hub⟩
  · rcases g8cs_resume_seg file hC hrun hy hR with
      ⟨μ2, x1, x2, cv2, cl2, hyx1, hl1, hx12, hx2, hR2⟩ | ⟨msg, s', hub⟩ | ⟨r, s', hok⟩ |
      ⟨g, fng, vs, tys, sC, n', kL, hg, hcl, hcal⟩
    · exact ⟨μ2, y, x1, x2, cv2, cl2, hy, hyc, hyx1, hl1, hx12, hx2, hR2⟩
    · exfalso
      have := (hub X0).symm.trans h0
      simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.error.injEq] at this
      exact he0 _ this.2.1.symm
    · exfalso
      have := (hok X0).symm.trans h0
      simp at this
    · exfalso
      obtain ⟨sR, hR'⟩ := callee_ret (oracleOf6 csP csM file) s1 n hi hg hcl n' X0
      rcases hcal with ⟨msg, s', hub⟩ | ⟨j, s', hj⟩
      · have := (hub X0).symm.trans hR'
        simp at this
      · have := (hj X0).symm.trans hR'
        simp at this
  · exfalso
    have := (hub X0).symm.trans h0
    simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.error.injEq] at this
    exact he0 _ this.2.1.symm

end Resume

end Equiv.Whole.CallRetResumeG8csNoUB
