import Equiv.Whole.UBFreeF4AllocEndV3

/-!
# `allocend_v3i8.ll` is UB-free in LLVM2Lean at every oracle

`UBFreeF4AllocEndV3.v3_pos` is the Vellvm half of `UBFreeF4Examples.v3_ubfree_not_allocEnd_stmt`
(a `BadAllocEnd` position at `store i8 7, ptr %q`). This module proves the LLVM2Lean half,
`ubfreeL_v3 : UBFreeL v3M "allocend_v3i8.ll"`, at every oracle, and assembles the statement
(`v3_ubfree_not_allocEnd`).

The program calls no library function; the proof is symbolic in the oracle `o` and does not use
`LibOk`. It follows `UBFreeF4AlignLUBFree.ubfreeL_d50`:
* `initModule` returns (`InitModuleNoOomF4.initModule_ret_F4`); its end state is quiet and
  access-free.
* `@main` runs one block (`v3_call`):
  * `alloca <3 x i8>, align 4`: `Mem.alloca`'s errors at size `4 < 2^63` are not `.ub`
    (`UBFreeF4AlignLUBFree.alloca_err_ne_ub`); on success the block has LLVM2Lean's alloc size
    `(.vec 3 (.int 8)).allocSize = 4` (D-0026: Vellvm logs 3).
  * `getelementptr i8, ptr %p, i64 3` (no flags): the pointer moved by 3, no check (`gep_noflags`).
  * `store i8 7` at offset 3: `3 + 1 ≤ 4`, so the write check passes.
  * `load i8` at offset 3: the read check passes, so `loadU` returns or refuses with
    `unspecRead`/`addrRead` (`.unsupported`, `Mem.loadU_cases`).
  * the `zext` and `ret` return (`v3_tail`).
* On return, `runL` ends in `.ok (.ret v)` (`ExamplesRun.runL_of_call`); on an error, it is the
  call's (`Glue.runAt_of_call_err`), which is not `.ub`.

Standard axioms only.
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L
open Equiv.Whole.UBFreeF4Examples (v3M)
open Equiv.Ops.MemInvInitF4 (initModule_run_inv heval_of)
open Equiv.Sim.InstrF4Mem (blockStep_load4 blockStep_load4_err EvalsTo)
open Equiv.Whole.UBFreeF4AlignLUBFree (alloca_err_ne_ub blockStep_alloca1_err)

namespace Equiv.Whole.UBFreeF4AllocEndV3UBFree

private theorem start_v3 : startL v3M "allocend_v3i8.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := v3M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `allocend_v3i8.ll`'s `zext` and `ret i32` after the `load`: the block returns. -/
private theorem v3_tail [Who] (o : Orc) (s : St) (q q3 : Val) (x : PVal 8) (m' : Mem) (hp : s.mem.popFrame = .ok m') :
    ∃ v, (blockStep (instsB {} v3M (Module.call {} v3M) 0 v3M.funcs[0] 0 (.ret (some (.loc 4)))
      #[q, q3, .unit, .int 8 x] [.cast .zext {} (.int 8) (.int 32) (.loc 3)])).run o s =
      .ret [] (.ok (.inr (.ret v)), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  simp only [instsB, stepI, IR.execK, Inst.exec, castVal]
  simp
  refine ⟨.int 32 (CastOp.zext.eval {} 32 x), run_blockStep_ret ?_ (run_leaveU_ret rfl rfl rfl rfl rfl hp)⟩
  have : v3M.funcs[0].retAttrs = {} := by decide +kernel
  simp only [this]
  simp [Equiv.Sim.Term.checkAttrs_empty_int]

/-- After `initModule`, the memory has the null block, so the next `alloca` is not block 0. -/
private theorem v3_blocks (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule v3M : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    0 < s₁.mem.blocks.size := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ :=
    initModule_run_inv (heval_of Equiv.Whole.UBFreeF4AllocEndV3.modF4_v3) hrun
  obtain ⟨-, hsz, -, -⟩ := hG.blocks
  have h1 := hF.meta?_old.1
  letI : Who := Who.main
  rw [hI.blocks_eq]
  have : St.init.mem.blocks.size = 1 := rfl
  omega

/-- The `getelementptr i8, ptr %p, i64 3` (no flags) moves the pointer by 3 bytes. -/
private theorem gep3 [Who] (o : Orc) (s : St) (q : Ptr) :
    Equiv.Ops.runMG o (gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.val q)
      [⟨64, .val 3#64⟩] 0) s = .ok (.val { q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + 3) }) := by
  have := Equiv.Ops.gep_noflags (.int 8) (.val q) [⟨64, .val 3#64⟩] o s
  rw [this]
  have hb : Equiv.Ops.idxBits [⟨64, PVal.val 3#64⟩] = some [(3, true, true)] := by decide
  have ht : Equiv.Ops.termsE (Ty.int 8) [3] = .ok [3] := by decide
  have hu : Equiv.Ops.termsE (Ty.int 8) [3 % 2 ^ 64] = .ok [3] := by decide
  simp only [hb, List.map_cons, List.map_nil, ht, hu]
  rfl

/-- **`@main` of `allocend_v3i8.ll` at any oracle**: it returns with no `atexit` handler, or stops
with an outcome that is not `.ub` (`alloca`: `illFormed`/`oom`; the `store`'s and `load`'s checks
pass at offset 3 of the 4-byte block; `loadU` refuses only `.unsupported`). -/
private theorem v3_call (o : Orc) (s₁ : St) (hrun : (letI : Who := Who.main; (IR.initModule v3M : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    (∃ l v s₂, (haveI : Who := Who.main; (Module.call {} v3M ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.ok (.ret v), s₂) ∧ s₂.atexit.handlers = []) ∨
    (∃ l e s₂, (haveI : Who := Who.main; (Module.call {} v3M ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of Equiv.Whole.UBFreeF4AllocEndV3.modF4_v3) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval_of Equiv.Whole.UBFreeF4AllocEndV3.modF4_v3) hrun
  have hsz0 := v3_blocks o s₁ hrun
  rw [run_call_fn (fn := v3M.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 v3M.funcs[0] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 0 (v3M.funcs[0].attrs.meet {}) s₁ = s at hAs
  have hhs : s.atexit.handlers = [] := by rw [← hs]; exact hQ.2.1
  have hbs : 0 < s.mem.blocks.size := by rw [← hs]; exact hsz0
  have hfin : ∀ l e s', (blockStep (fnBody {} v3M (Module.call {} v3M) 0 v3M.funcs[0] (0, #[]))).run o s =
      .ret l (.error e, s') → (runBM (fnBody {} v3M (Module.call {} v3M) 0 v3M.funcs[0]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := v3M.funcs[0].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := v3M.funcs[0].blocks[0]) rfl]; rfl
  have hb' : (blockStep (fnBody {} v3M (Module.call {} v3M) 0 v3M.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} v3M (Module.call {} v3M) 0 v3M.funcs[0] 0 (.ret (some (.loc 4))) #[]
        [.alloca (.vec 3 (.int 8)) 32 (.const (.int 32 1)) 4 false,
         .gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.loc 0)
           [(64, .const (.int 64 3#64))] 0,
         .store (.int 8) (.const (.int 8 7#8)) (.loc 1) 1 false none {},
         .load (.int 8) (.loc 1) 1 false {} none {},
         .cast .zext {} (.int 8) (.int 32) (.loc 3)])).run o s := by
    rw [fnBody_insts (b := v3M.funcs[0].blocks[0]) rfl]; rfl
  cases hal : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.vec 3 (.int 8)).allocSize)).alloca (Ty.vec 3 (.int 8)).allocSize
      (alignOr (.vec 3 (.int 8)) 4) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} v3M (Module.call {} v3M) 0 v3M.funcs[0] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) e hal
    right; exact ⟨_, _, _, hfin _ _ _ (hb'.trans h), alloca_err_ne_ub hal (by decide +kernel)⟩
  | ok r =>
    obtain ⟨q, m2⟩ := r
    rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} v3M (Module.call {} v3M) 0 v3M.funcs[0] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) q m2 hal] at hb'
    obtain ⟨fr, frs, x, -, -, -, hq, hm2⟩ := Mem.alloca_eq_ok hal
    have hmcb : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.vec 3 (.int 8)).allocSize)).blocks = s.mem.blocks := rfl
    rw [hmcb] at hq hm2
    generalize hs2 : ((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
      (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.vec 3 (.int 8)).allocSize))).setMem m2 = s2 at hb'
    have hm2' : s2.mem = m2 := by rw [← hs2]; rfl
    have hA2 : s2.accessFree = true := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hAs
    have hh2 : s2.atexit.handlers = [] := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hhs
    obtain ⟨k, hk, hks, hka, hkl, hkh, hkk⟩ : ∃ k, s2.mem.meta? q.blk = some k ∧ k.size = 4 ∧ k.align = 4 ∧
        k.live = .alive ∧ k.hidden = false ∧ k.kind = .stack := by
      rw [hm2', hm2, hq]; simp [Mem.meta?]; decide +kernel
    have hq0 : q.blk ≠ 0 := by rw [hq]; exact Nat.pos_iff_ne_zero.mp hbs
    -- the `getelementptr`
    rw [Equiv.Sim.InstrF4Mem.blockStep_gep4 {} v3M (Module.call {} v3M) 0 v3M.funcs[0] 0 _ _ _ _ _ _ _
      (.val q) [⟨64, .val 3#64⟩] o s2 (EvalsTo.of_pure (by simp)) (by simp), gep3] at hb'
    dsimp only at hb'
    generalize hq3 : { q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + 3) } = q3 at hb'
    have hq3b : q3.blk = q.blk := by rw [← hq3]
    have hq3o : q3.off.toNat = 3 := by rw [← hq3, hq]; rfl
    have hq30 : q3.blk ≠ 0 := by rw [hq3b]; exact hq0
    have hk' : s2.mem.meta? q3.blk = some k := by rw [hq3b]; exact hk
    have hcw : s2.mem.check q3 (Ty.int 8).storeSize (alignOr (.int 8) 1) .write = .ok k := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq30, hk', by rw [hkl]; decide, hkh, fun _ => ⟨hkl, by simp [BlockMeta.readOnly, hkk]⟩, ?_, ?_, ?_,
        fun h => by cases h⟩
      · rw [hq3o, hks]; decide
      · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hq3o]; exact .inl (by decide)
    have hst : s2.mem.store (.int 8) (.val q3) (.int 8 (.val 7#8)) (alignOr (.int 8) 1) =
        .ok (s2.mem.writeBytes q3.blk q3.off.toNat (encode (.int 8) (.int 8 (.val 7#8)))) := by
      have hcw' : s2.mem.check q3 1 (alignOr (.int 8) 1) .write = .ok k := hcw
      have h1 : (Ty.int 8).storable = true := by decide
      have h2 : (Ty.int 8).admits (Val.int 8 (PVal.val 7#8)) = true := by decide
      simp [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure, h1, h2, hcw']
    rw [Equiv.Sim.InstrF3.blockStep_store {} v3M (Module.call {} v3M) 0 v3M.funcs[0] 0 _ _ _ (.int 8) _ _ 1
      (.val q3) (.int 8 (.val 7#8)) o s2 hA2 (by simp) (by simp) (.inr (.inl ⟨q3, rfl⟩)) _ hst] at hb'
    generalize hs3 : s2.setMem (s2.mem.writeBytes q3.blk q3.off.toNat (encode (.int 8) (.int 8 (.val 7#8)))) = s3 at hb'
    have hA3 : s3.accessFree = true := by rw [← hs3]; simpa using hA2
    have hh3 : s3.atexit.handlers = [] := by rw [← hs3]; exact hh2
    have hk3 : s3.mem.meta? q3.blk = s2.mem.meta? q3.blk := by rw [← hs3]; rfl
    have hcr : s3.mem.check q3 (Ty.int 8).storeSize (alignOr (.int 8) 1) .read = .ok k := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq30, hk3.trans hk', (by rw [hkl]; decide), hkh, (fun h => by cases h), ?_, ?_, ?_,
        fun _ => Mem.reused_of_live_ne (by rw [hkl]; decide)⟩
      · rw [hq3o, hks]; decide
      · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hq3o]; exact .inl (by decide)
    obtain ⟨m', hpop⟩ : ∃ m', s3.mem.popFrame = .ok m' := by
      have hfr3 : s3.mem.frames ≠ [] := by rw [← hs3]; simp [hm2', hm2]
      unfold Mem.popFrame
      split
      · contradiction
      · exact ⟨_, rfl⟩
    have hp : EvalsTo ((((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q3))).push .unit) (.loc 1) o s3
        (.ptr (.val q3)) := EvalsTo.of_pure (by simp)
    rcases Mem.loadU_cases s3.mem (.int 8) (.val q3) (alignOr (.int 8) 1) with hl | ⟨hl, -⟩
    · rw [Mem.load_eq (by decide) hcr] at hl
      rcases Equiv.Sim.InstrF4Mem.intReadOK_or_barred s3 (.int 8) (.val q3) (alignOr (.int 8) 1) with hR | hR
      · rw [blockStep_load4 _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ hR hl
          (Equiv.Sim.InstrF3.apply_empty _ trivial)] at hb'
        obtain ⟨v, hv⟩ := v3_tail o s3 (.ptr (.val q)) (.ptr (.val q3)) _ m' hpop
        left
        exact ⟨_, _, _, run_runBM_ret (hb'.trans hv), hh3⟩
      · right
        rw [Equiv.Sim.InstrF4Mem.blockStep_load4_barred _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ rfl hR] at hb'
        exact ⟨_, _, _, hfin _ _ _ hb', fun w h => by simp [Mem.addrBarredRead, capBreachOut] at h⟩
    · right
      have herr : ∀ e, (e = Mem.unspecRead ∨ e = Mem.addrRead) →
          s3.mem.loadU (.int 8) (.val q3) (alignOr (.int 8) 1) = .error e →
          ∃ l e s₂, (runBM (fnBody {} v3M (Module.call {} v3M) 0 v3M.funcs[0]) (0, #[])).run o s =
            .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
        intro e he hl
        rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ hl] at hb'
        refine ⟨_, e, _, hfin _ _ _ hb', ?_⟩
        intro w h; subst h; rcases he with he | he <;> simp [Mem.unspecRead, Mem.addrRead] at he
      rcases hl with hl | hl
      · exact herr _ (.inl rfl) hl
      · exact herr _ (.inr rfl) hl

/-- **`allocend_v3i8.ll` is UB-free at every oracle** (`UBFreeL`). -/
theorem ubfreeL_v3 : Equiv.Whole.UBFreeF4.UBFreeL v3M "allocend_v3i8.ll" := by
  intro f args hst o _ evs why s hrun
  rw [start_v3] at hst
  cases hst
  rw [Equiv.Whole.Glue.runL_nil] at hrun
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4
    Equiv.Whole.UBFreeF4AllocEndV3.modF4_v3
    (by rw [Equiv.Whole.UBFreeF4AllocEndV3.lower_v3]; decide +kernel)
    (by rw [Equiv.Whole.UBFreeF4AllocEndV3.lower_v3]; decide +kernel) o
  rcases v3_call o s₁ hi with ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · rw [← Equiv.Whole.Glue.runL_nil, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh] at hrun
    cases hrun
  · rw [Equiv.Whole.Glue.runAt_of_call_err hi hc] at hrun
    cases hrun
    exact he why rfl

/-- **`allocend_v3i8.ll` (D-0026, vector `alloca`)**: UB-free in LLVM2Lean at every oracle
(`ubfreeL_v3`), yet Vellvm's run has a `BadAllocEnd` position (`UBFreeF4AllocEndV3.v3_pos`). -/
theorem v3_ubfree_not_allocEnd : Equiv.Whole.UBFreeF4Examples.v3_ubfree_not_allocEnd_stmt :=
  ⟨ubfreeL_v3, Equiv.Whole.UBFreeF4AllocEndV3.v3_pos⟩

end Equiv.Whole.UBFreeF4AllocEndV3UBFree
