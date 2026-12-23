import Equiv.Whole.FnF4PtrLocalSiteExamples
import Equiv.Whole.UBFreeF4AlignLUBFree
import Equiv.Sim.CallF4
import Equiv.Whole.GlueF3

/-!
# `fn_call_ptr_local.ll` is UB-free in LLVM2Lean at every `LibOk` oracle

`ubfreeL_local : UBFreeF4.UBFreeL localM "fn_call_ptr_local.ll"`.

The program: `@main` allocas `%p` (`i32`, align 4), stores 5, calls `@wr9(ptr %p)` (which stores 9
through `%p`, loads it back and returns it), loads `%p` again, adds and returns. The proof is
symbolic over the oracle (alloca placement varies):

* `initModule` returns (`InitModuleNoOomF4.initModule_ret_F4`) leaving a quiet, access-free state
  whose block table already has the null block (`local_blocks`).
* `main_call`: the `alloca` either fails with a non-`.ub` outcome (`alloca_err_ne_ub`) or yields a
  fresh live 4-byte stack block; the `store`'s write check passes; the call to `@wr9` goes through
  `CallF4.blockStep_call4`, then
* `wr9_call`: the callee's entry (`wr9_enter`), store (check passes), load (`Mem.loadU_cases`: value,
  `addrBarredRead`, `unspecRead`/`addrRead` — none `.ub`) and `ret` (`wr9_tail`); on return the
  block table, frames, `atexit` and active stack are the caller's.
* back in `@main`, the second load is handled the same way and `add`/`ret` return (`main_tail`).
* `runL` then ends in `.ok (.ret v)` (`ExamplesRun.runL_of_call`) or in the call's non-`.ub` error
  (`Glue.runAt_of_call_err`).

Standard axioms only.
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L
open Equiv.Whole.FnF4PtrLocalExamples
open Equiv.Sim.InstrF4Mem (blockStep_load4 blockStep_load4_err EvalsTo)

namespace Equiv.Whole.FnF4PtrLocalUBFree

theorem wr9_ty : localM.funcs[0].ty = ⟨[.ptr 0], .int 32, false⟩ := by decide +kernel
theorem wr9_attrs : localM.funcs[0].attrs = {} := by decide +kernel
theorem wr9_pa : localM.funcs[0].paramAttrs = [{}] := by decide +kernel
theorem wr9_ra : localM.funcs[0].retAttrs = {} := by decide +kernel

theorem wr9_enter [Who] (o : Orc) (s : St) (q : Ptr) (k : BlockMeta)
    (hk : s.mem.meta? q.blk = some k) (hact : 0 ∉ s.active) :
    (enterFn {} localM 0 [.ptr (.val q)] {}).run o s =
      .ret [] (.ok #[.ptr (.val q)], enterSt {} 0 (localM.funcs[0].attrs.meet {}) s) := by
  refine Equiv.Whole.GlueF3.enterFn_run_rP rfl ?_ ?_ ?_ (NorecOK.of_not_mem hact)
  · simp only [entryOKr, wr9_attrs, wr9_ty]; rfl
  · -- `rootsNeeded` asks `MemEffects.argKinds` (`LLVM2Lean/IR/Spec/Call.lean:1256-1258`),
    -- which also compares `argmem ⊔ errnomem` with `errnomem`; both are `false` for the default rights
    have h1 : (({} : FnAttrs).meet {}).mem.argKinds = false := by decide
    have h2 : ParamAttrs.rooted {} ({} : ParamAttrs) = false := by decide
    simp only [rootsNeeded, wr9_attrs, wr9_pa, argPairs, h1, List.length_cons, List.length_nil,
      List.replicate, List.cons_append, List.zip_cons_cons, List.zip_nil_left, List.any_cons, List.any_nil,
      needsRoot, h2, Bool.or_false, Bool.false_or, Bool.and_false]
  · intro x hx
    simp only [argPairs, wr9_pa] at hx
    simp at hx
    subst hx
    left
    refine ArgOK.forEntry_ptr rfl rfl ⟨⟨k.addr + q.off, by simp [Mem.addrOf, hk], by simp, by simp⟩, .inl rfl⟩

theorem main_tail [Who] (o : Orc) (s : St) (q : Val) (x y : PVal 32) (m' : Mem) (hp : s.mem.popFrame = .ok m') :
    (blockStep (instsB {} localM (Module.call {} localM) 2 localM.funcs[2] 0 (.ret (some (.loc 4)))
      ((((#[q] : Env).push .unit).push (.int 32 x)).push (.int 32 y))
      [.bin .add {} 32 (.loc 2) (.loc 3) none])).run o s =
      .ret [] (.ok (.inr (.ret (.int 32 (IBinOp.add.eval {} x y)))), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  simp only [instsB, stepI, IR.execK, Inst.exec]
  simp [IBinOp.run, IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv]
  refine run_blockStep_ret ?_ (run_leaveU_ret rfl rfl rfl rfl rfl hp)
  have : localM.funcs[2].retAttrs = {} := by decide +kernel
  simp only [this]
  simp [Equiv.Sim.Term.checkAttrs_empty_int]

theorem wr9_tail [Who] (o : Orc) (s : St) (q : Val) (x : PVal 32) (m' : Mem) (hp : s.mem.popFrame = .ok m') :
    (blockStep (instsB {} localM (Module.call {} localM) 0 localM.funcs[0] 0 (.ret (some (.loc 2)))
      #[q, .unit, .int 32 x] [])).run o s =
      .ret [] (.ok (.inr (.ret (.int 32 x))), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  simp only [instsB]
  refine run_blockStep_ret ?_ (run_leaveU_ret rfl rfl rfl rfl rfl hp)
  simp only [wr9_ra]
  simp [Equiv.Sim.Term.checkAttrs_empty_int]


/-- The pushed frame of the callee owns no block and pops back to the caller's frames. -/
theorem wr9_call [Who] (o : Orc) (s : St) (q : Ptr) (k : BlockMeta)
    (hk : s.mem.meta? q.blk = some k) (hq0 : q.blk ≠ 0) (hqo : q.off = 0) (hks : k.size = 4)
    (hka : k.align = 4) (hkl : k.live = .alive) (hkh : k.hidden = false) (hkk : k.kind = .stack)
    (hA : s.accessFree = true) (hact : 0 ∉ s.active) :
    (∃ l x s₂, (Module.call {} localM ⟨.fn 0, [.ptr (.val q)], [.ptr 0], {}⟩).run o s =
        .ret l (.ok (.ret (.int 32 x)), s₂) ∧ s₂.mem.blocks = s.mem.blocks ∧
        s₂.mem.frames = s.mem.frames ∧ s₂.accessFree = true ∧ s₂.atexit = s.atexit ∧
        s₂.active = s.active) ∨
    (∃ l e s₂, (Module.call {} localM ⟨.fn 0, [.ptr (.val q)], [.ptr 0], {}⟩).run o s =
        .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w) := by
  rw [Module.call_fn {} localM rfl, run_bind_ret (wr9_enter o s q k hk hact)]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 localM.funcs[0] s (by decide +kernel) hA
  generalize hs : enterSt {} 0 (localM.funcs[0].attrs.meet {}) s = s1 at hAs
  have hb' : (blockStep (fnBody {} localM (Module.call {} localM) 0 localM.funcs[0] (0, [Val.ptr (.val q)].toArray))).run o s1 =
      (blockStep (instsB {} localM (Module.call {} localM) 0 localM.funcs[0] 0 (.ret (some (.loc 2))) #[.ptr (.val q)]
        [.store (.int 32) (.const (.int 32 9#32)) (.loc 0) 4 false none {},
         .load (.int 32) (.loc 0) 4 false {} none {}])).run o s1 := by
    rw [fnBody_insts (b := localM.funcs[0].blocks[0]) rfl]; rfl
  have hfin : ∀ l e s', (blockStep (fnBody {} localM (Module.call {} localM) 0 localM.funcs[0] (0, [Val.ptr (.val q)].toArray))).run o s1 =
      .ret l (.error e, s') → (runBM (fnBody {} localM (Module.call {} localM) 0 localM.funcs[0]) (0, [Val.ptr (.val q)].toArray)).run o s1 =
      .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := localM.funcs[0].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := localM.funcs[0].blocks[0]) rfl]; rfl
  have hk1 : s1.mem.meta? q.blk = some k := by rw [← hs]; exact hk
  have hcw : s1.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .write = .ok k := by
    rw [Mem.check_eq_ok_iff]
    refine ⟨hq0, hk1, by rw [hkl]; decide, hkh, fun _ => ⟨hkl, by simp [BlockMeta.readOnly, hkk]⟩, ?_, ?_, ?_,
      fun h => by cases h⟩
    · rw [hqo, hks]; decide
    · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
    · rw [hqo]; exact .inl (by decide)
  have hst : s1.mem.store (.int 32) (.val q) (.int 32 (.val 9#32)) (alignOr (.int 32) 4) =
      .ok (s1.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 9#32)))) := by
    have hcw' : s1.mem.check q 4 (alignOr (.int 32) 4) .write = .ok k := hcw
    have h1 : (Ty.int 32).storable = true := by decide
    have h2 : (Ty.int 32).admits (Val.int 32 (PVal.val 9#32)) = true := by decide
    simp [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure, h1, h2, hcw']
  rw [Equiv.Sim.InstrF3.blockStep_store {} localM (Module.call {} localM) 0 localM.funcs[0] 0 _ _ _ (.int 32) _ _ 4
    (.val q) (.int 32 (.val 9#32)) o s1 hAs (by simp) (by simp) (.inr (.inl ⟨q, rfl⟩)) _ hst] at hb'
  generalize hs3 : s1.setMem (s1.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 9#32)))) = s3 at hb'
  have hA3 : s3.accessFree = true := by rw [← hs3]; simpa using hAs
  have hk3 : s3.mem.meta? q.blk = some k := by rw [← hs3]; exact hk1
  have hcr : s3.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .read = .ok k := by
    rw [Mem.check_eq_ok_iff]
    refine ⟨hq0, hk3, (by rw [hkl]; decide), hkh, (fun h => by cases h), ?_, ?_, ?_,
      fun _ => Mem.reused_of_live_ne (by rw [hkl]; decide)⟩
    · rw [hqo, hks]; decide
    · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
    · rw [hqo]; exact .inl (by decide)
  obtain ⟨m', hpop, hmb, hmf⟩ : ∃ m', s3.mem.popFrame = .ok m' ∧ m'.blocks = s.mem.blocks ∧
      m'.frames = s.mem.frames := by
    rw [← hs3, ← hs]
    exact ⟨_, rfl, rfl, rfl⟩
  have hp : EvalsTo ((#[Val.ptr (.val q)] : Env).push .unit) (.loc 0) o s3 (.ptr (.val q)) := EvalsTo.of_pure (by simp)
  have hs3a : s3.active = 0 :: s.active := by rw [← hs3, ← hs]; rfl
  have hs3c : s3.acts.tail = s.acts := by rw [← hs3, ← hs]; rfl
  have hs3t : s3.tagged = s.tagged := by rw [← hs3, ← hs]; rfl
  have hs3x : s3.atexit = s.atexit := by rw [← hs3, ← hs]; rfl
  have hs3e : s3.addrs.errno = s.addrs.errno := by rw [← hs3, ← hs]; rfl
  rcases Mem.loadU_cases s3.mem (.int 32) (.val q) (alignOr (.int 32) 4) with hl | ⟨hl, -⟩
  · rw [Mem.load_eq (by decide) hcr] at hl
    rcases Equiv.Sim.InstrF4Mem.intReadOK_or_barred s3 (.int 32) (.val q) (alignOr (.int 32) 4) with hR | hR
    · rw [blockStep_load4 _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ hR hl
        (Equiv.Sim.InstrF3.apply_empty _ trivial)] at hb'
      left
      refine ⟨_, _, _, run_runBM_ret (hb'.trans (wr9_tail o s3 _ _ m' hpop)), hmb, hmf, ?_, ?_, ?_⟩
      · have := hA
        simp only [StG.accessFree] at this
        simp [hs3c, hs3t, hs3e]
        simp at this
        simpa using this
      · simp [hs3x]
      · simp [hs3a]
    · right
      rw [Equiv.Sim.InstrF4Mem.blockStep_load4_barred _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ rfl hR] at hb'
      exact ⟨_, _, _, hfin _ _ _ hb', fun w h => by simp [Mem.addrBarredRead, capBreachOut] at h⟩
  · right
    have herr : ∀ e, (e = Mem.unspecRead ∨ e = Mem.addrRead) →
        s3.mem.loadU (.int 32) (.val q) (alignOr (.int 32) 4) = .error e →
        ∃ l e s₂, (runBM (fnBody {} localM (Module.call {} localM) 0 localM.funcs[0]) (0, [Val.ptr (.val q)].toArray)).run o s1 =
          .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
      intro e he hl
      rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ hl] at hb'
      refine ⟨_, e, _, hfin _ _ _ hb', ?_⟩
      intro w h; subst h; rcases he with he | he <;> simp [Mem.unspecRead, Mem.addrRead] at he
    rcases hl with hl | hl
    · exact herr _ (.inl rfl) hl
    · exact herr _ (.inr rfl) hl

def theCall : Call := {callee := .defined 0, fty := ⟨[.ptr 0], .int 32, false⟩, args := [{ty := .ptr 0, val := .loc 0, attrs := {}}], attrs := {}, retAttrs := {}, tail := .none, md := {}, cc := none}

theorem main_body [Who] : fnBody {} localM (Module.call {} localM) 2 localM.funcs[2] (0, #[]) =
    instsB {} localM (Module.call {} localM) 2 localM.funcs[2] 0 (.ret (some (.loc 4))) #[]
      [.alloca (Ty.int 32) 32 (.const (.int 32 1)) 4 false,
       .store (.int 32) (.const (.int 32 5#32)) (.loc 0) 4 false none {}, .call theCall,
       .load (.int 32) (.loc 0) 4 false {} none {}, .bin .add {} 32 (.loc 2) (.loc 3) none] := by
  rw [fnBody_insts (b := localM.funcs[2].blocks[0]) rfl]; rfl

theorem thenK_ret [Who] {α : Type} (l : List Event) (r : Ret) (s₂ : St)
    (kL : Ret → St → FVM.T Event (Except Outcome α × St)) :
    Equiv.Sim.Call.thenK (.ret l (.ok r, s₂)) kL = T.prepend l (kL r s₂) := by
  unfold Equiv.Sim.Call.thenK; simp

theorem thenK_err [Who] {α : Type} (l : List Event) (e : Outcome) (s₂ : St)
    (kL : Ret → St → FVM.T Event (Except Outcome α × St)) :
    Equiv.Sim.Call.thenK (.ret l (.error e, s₂)) kL = .ret l (.error e, s₂) := by
  unfold Equiv.Sim.Call.thenK; simp

theorem modF4_local : Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower localP) localM :=
  Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_local corrP_local

theorem local_blocks (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule localM : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    0 < s₁.mem.blocks.size := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := Equiv.Ops.MemInvInitF4.initModule_run_inv (Equiv.Ops.MemInvInitF4.heval_of modF4_local) hrun
  obtain ⟨-, hsz, -, -⟩ := hG.blocks
  have h1 := hF.meta?_old.1
  letI : Who := Who.main
  rw [hI.blocks_eq]
  have : St.init.mem.blocks.size = 1 := rfl
  omega

theorem main_call (o : Orc) (s₁ : St) (hrun : (letI : Who := Who.main; (IR.initModule localM : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    (∃ l v s₂, (haveI : Who := Who.main; (Module.call {} localM ⟨.fn 2, [], [], {}⟩).run o s₁) =
        .ret l (.ok (.ret v), s₂) ∧ s₂.atexit.handlers = []) ∨
    (∃ l e s₂, (haveI : Who := Who.main; (Module.call {} localM ⟨.fn 2, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (Equiv.Ops.MemInvInitF4.heval_of modF4_local) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (Equiv.Ops.MemInvInitF4.heval_of modF4_local) hrun
  have hsz0 := local_blocks o s₁ hrun
  rw [run_call_fn (fn := localM.funcs[2]) rfl (by decide +kernel) (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 2 localM.funcs[2] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 2 (localM.funcs[2].attrs.meet {}) s₁ = s at hAs
  have hhs : s.atexit.handlers = [] := by rw [← hs]; exact hQ.2.1
  have hbs : 0 < s.mem.blocks.size := by rw [← hs]; exact hsz0
  have hact : s.active = [2] := by rw [← hs]; simp [enterSt, hQ.1]
  have hfin : ∀ l e s', (blockStep (fnBody {} localM (Module.call {} localM) 2 localM.funcs[2] (0, #[]))).run o s =
      .ret l (.error e, s') → (runBM (fnBody {} localM (Module.call {} localM) 2 localM.funcs[2]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := localM.funcs[2].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := localM.funcs[2].blocks[0]) rfl]; rfl
  have hb' : (blockStep (fnBody {} localM (Module.call {} localM) 2 localM.funcs[2] (0, #[]))).run o s =
      (blockStep (instsB {} localM (Module.call {} localM) 2 localM.funcs[2] 0 (.ret (some (.loc 4))) #[]
      [.alloca (Ty.int 32) 32 (.const (.int 32 1)) 4 false,
       .store (.int 32) (.const (.int 32 5#32)) (.loc 0) 4 false none {}, .call theCall,
       .load (.int 32) (.loc 0) 4 false {} none {}, .bin .add {} 32 (.loc 2) (.loc 3) none])).run o s := by
    rw [main_body]
  cases hal : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).alloca (Ty.int 32).allocSize
      (alignOr (.int 32) 4) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := Equiv.Whole.UBFreeF4AlignLUBFree.blockStep_alloca1_err {} localM (Module.call {} localM) 2 localM.funcs[2] 0 _ #[] _ o s _ 4
      rfl (by decide) e hal
    right; exact ⟨_, _, _, hfin _ _ _ (hb'.trans h), Equiv.Whole.UBFreeF4AlignLUBFree.alloca_err_ne_ub hal (by decide)⟩
  | ok r =>
    obtain ⟨q, m2⟩ := r
    rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} localM (Module.call {} localM) 2 localM.funcs[2] 0 _ #[] _ o s _ 4
      rfl (by decide) q m2 hal] at hb'
    obtain ⟨fr, frs, x, -, -, -, hq, hm2⟩ := Mem.alloca_eq_ok hal
    have hmcb : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).blocks = s.mem.blocks := rfl
    rw [hmcb] at hq hm2
    generalize hs2 : ((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
      (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.int 32).allocSize))).setMem m2 = s2 at hb'
    have hm2' : s2.mem = m2 := by rw [← hs2]; rfl
    have hA2 : s2.accessFree = true := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hAs
    have hh2 : s2.atexit.handlers = [] := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hhs
    have ha2 : s2.active = [2] := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hact
    have hfr2 : s2.mem.frames ≠ [] := by rw [hm2', hm2]; simp
    obtain ⟨k, hk, hks, hka, hkl, hkh, hkk⟩ : ∃ k, s2.mem.meta? q.blk = some k ∧ k.size = 4 ∧ k.align = 4 ∧
        k.live = .alive ∧ k.hidden = false ∧ k.kind = .stack := by
      rw [hm2', hm2, hq]; simp [Mem.meta?]; decide
    have hq0 : q.blk ≠ 0 := by rw [hq]; exact Nat.pos_iff_ne_zero.mp hbs
    have hqo : q.off = 0 := by rw [hq]
    have hcw : s2.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .write = .ok k := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq0, hk, by rw [hkl]; decide, hkh, fun _ => ⟨hkl, by simp [BlockMeta.readOnly, hkk]⟩, ?_, ?_, ?_,
        fun h => by cases h⟩
      · rw [hqo, hks]; decide
      · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hqo]; exact .inl (by decide)
    have hst : s2.mem.store (.int 32) (.val q) (.int 32 (.val 5#32)) (alignOr (.int 32) 4) =
        .ok (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 5#32)))) := by
      have hcw' : s2.mem.check q 4 (alignOr (.int 32) 4) .write = .ok k := hcw
      have h1 : (Ty.int 32).storable = true := by decide
      have h2 : (Ty.int 32).admits (Val.int 32 (PVal.val 5#32)) = true := by decide
      simp [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure, h1, h2, hcw']
    rw [Equiv.Sim.InstrF3.blockStep_store {} localM (Module.call {} localM) 2 localM.funcs[2] 0 _ _ _ (.int 32) _ _ 4
      (.val q) (.int 32 (.val 5#32)) o s2 hA2 (by simp) (by simp) (.inr (.inl ⟨q, rfl⟩)) _ hst] at hb'
    generalize hs3 : s2.setMem (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 5#32)))) = s3 at hb'
    have hA3 : s3.accessFree = true := by rw [← hs3]; simpa using hA2
    have hh3 : s3.atexit.handlers = [] := by rw [← hs3]; exact hh2
    have hk3 : s3.mem.meta? q.blk = some k := by rw [← hs3]; exact hk
    have ha3 : s3.active = [2] := by rw [← hs3]; exact ha2
    have hfr3 : s3.mem.frames ≠ [] := by rw [← hs3]; exact hfr2
    have hC : Equiv.Sim.CallF4.CallF4 (o := o) localM ((#[Val.ptr (.val q)] : Env).push .unit) theCall 0
        localM.funcs[0] [.ptr (.val q)] s3 :=
      { callee := rfl, func := rfl, fty := wr9_ty, varargs := rfl, argAttrs := rfl, attrs := rfl,
        retAttrs := rfl, md := rfl, cc := rfl, fnParams := by rw [wr9_pa]; rfl, fnRet := wr9_ra,
        len := rfl,
        eval := by
          intro j a w ha hw
          match j, ha, hw with
          | 0, ha, hw =>
            simp [theCall] at ha hw; subst ha hw
            have h : EvalsTo ((#[Val.ptr (.val q)] : Env).push .unit) (.loc 0) o s3 (.ptr (.val q)) :=
              EvalsTo.of_pure (by simp)
            exact @h
        plain := by
          intro w hw; simp at hw; subst hw; exact Equiv.Sim.CallF3.plainVS_ptr hk3 }
    obtain ⟨kL, hcall, hkL⟩ := Equiv.Sim.CallF4.blockStep_call4 (cfg := {}) (call := Module.call {} localM)
      (f := 2) (caller := localM.funcs[2]) (lb := 0)
      (k := fun v => instsB {} localM (Module.call {} localM) 2 localM.funcs[2] 0 (.ret (some (.loc 4)))
        (((#[Val.ptr (.val q)] : Env).push .unit).push v)
        [.load (.int 32) (.loc 0) 4 false {} none {}, .bin .add {} 32 (.loc 2) (.loc 3) none])
      hC (by decide) (by decide)
    have hb2 := hb'.trans hcall
    rcases wr9_call o s3 q k hk3 hq0 hqo hks hka hkl hkh hkk hA3 (by rw [ha3]; decide) with
      ⟨l, x, s4, hc, hbl, hfr, hA4, hx4, ha4⟩ | ⟨l, e, s4, hc, he⟩
    · have hpl : Equiv.Sim.CallF3.PlainVS (o := o) s4 (.int 32 x) :=
        Equiv.Sim.CallF3.plainVS_of_checkAttrs _ (Equiv.Sim.Term.checkAttrs_empty_int "" 32 x)
      rw [show theCall.args.map (·.ty) = [.ptr 0] from rfl, hc, thenK_ret, hkL _ _ hpl] at hb2
      have hk4 : s4.mem.meta? q.blk = some k := by
        simp only [Mem.meta?] at hk3 ⊢; rw [hbl]; exact hk3
      have hA4' : s4.accessFree = true := hA4
      have hh4 : s4.atexit.handlers = [] := by rw [hx4]; exact hh3
      have hcr : s4.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .read = .ok k := by
        rw [Mem.check_eq_ok_iff]
        refine ⟨hq0, hk4, (by rw [hkl]; decide), hkh, (fun h => by cases h), ?_, ?_, ?_,
          fun _ => Mem.reused_of_live_ne (by rw [hkl]; decide)⟩
        · rw [hqo, hks]; decide
        · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
        · rw [hqo]; exact .inl (by decide)
      obtain ⟨m', hpop⟩ : ∃ m', s4.mem.popFrame = .ok m' := by
        have hfr4 : s4.mem.frames ≠ [] := by rw [hfr]; exact hfr3
        unfold Mem.popFrame
        split
        · contradiction
        · exact ⟨_, rfl⟩
      have hp : EvalsTo (((#[Val.ptr (.val q)] : Env).push .unit).push (.int 32 x)) (.loc 0) o s4
          (.ptr (.val q)) := EvalsTo.of_pure (by simp)
      rcases Mem.loadU_cases s4.mem (.int 32) (.val q) (alignOr (.int 32) 4) with hl | ⟨hl, -⟩
      · rw [Mem.load_eq (by decide) hcr] at hl
        rcases Equiv.Sim.InstrF4Mem.intReadOK_or_barred s4 (.int 32) (.val q) (alignOr (.int 32) 4) with hR | hR
        · rw [blockStep_load4 _ _ _ _ _ _ _ _ _ _ _ _ _ o s4 hA4' hp _ hR hl
            (Equiv.Sim.InstrF3.apply_empty _ trivial)] at hb2
          simp only [IR.decode] at hb2
          rw [main_tail o s4 (.ptr (.val q)) x _ m' hpop, T.prepend_ret] at hb2
          left
          exact ⟨_, _, _, run_runBM_ret hb2, by simpa using hh4⟩
        · right
          rw [Equiv.Sim.InstrF4Mem.blockStep_load4_barred _ _ _ _ _ _ _ _ _ _ _ _ _ o s4 hA4' hp _ rfl hR] at hb2
          exact ⟨_, _, _, hfin _ _ _ hb2, fun w h => by simp [Mem.addrBarredRead, capBreachOut] at h⟩
      · right
        have herr : ∀ e, (e = Mem.unspecRead ∨ e = Mem.addrRead) →
            s4.mem.loadU (.int 32) (.val q) (alignOr (.int 32) 4) = .error e →
            ∃ l e s₂, (runBM (fnBody {} localM (Module.call {} localM) 2 localM.funcs[2]) (0, #[])).run o s =
              .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
          intro e he hl
          rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s4 hA4' hp _ hl] at hb2
          refine ⟨_, e, _, hfin _ _ _ hb2, ?_⟩
          intro w h; subst h; rcases he with he | he <;> simp [Mem.unspecRead, Mem.addrRead] at he
        rcases hl with hl | hl
        · exact herr _ (.inl rfl) hl
        · exact herr _ (.inr rfl) hl
    · right
      rw [show theCall.args.map (·.ty) = [.ptr 0] from rfl, hc, thenK_err] at hb2
      exact ⟨_, _, _, hfin _ _ _ hb2, he⟩

/-- `@main` is `funcs[2]`, entered with no arguments. -/
theorem start_local : Equiv.Whole.startL localM "fn_call_ptr_local.ll" = some (2, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := Equiv.Whole.FnF4PtrLocalSiteExamples.mainFn) (by decide +kernel)
    Equiv.Whole.FnF4PtrLocalSiteExamples.mainFn_get (by decide +kernel)

/-- **`fn_call_ptr_local.ll` is UB-free at every `LibOk` oracle** (`UBFreeL`). -/
theorem ubfreeL_local : Equiv.Whole.UBFreeF4.UBFreeL localM "fn_call_ptr_local.ll" := by
  intro f args hst o _ evs why s hrun
  rw [start_local] at hst
  cases hst
  rw [Equiv.Whole.Glue.runL_nil] at hrun
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4 modF4_local
    (by rw [lower_local]; decide +kernel) (by rw [lower_local]; decide +kernel) o
  rcases main_call o s₁ hi with ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · rw [← Equiv.Whole.Glue.runL_nil, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh] at hrun
    cases hrun
  · rw [Equiv.Whole.Glue.runAt_of_call_err hi hc] at hrun
    cases hrun
    exact he why rfl

end Equiv.Whole.FnF4PtrLocalUBFree
