import Equiv.Differences.E3AllOracleRest
import Equiv.Differences.D0044E3ac
import Equiv.Whole.F6CorpusRun
import Equiv.Whole.F6Dangle
import Equiv.Whole.GlueF6FullExamples

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Ops.MemInvInitF4 (initModule_run_inv heval_of)
open Equiv.Sim.InstrF4Mem (blockStep_load4 blockStep_load4_err EvalsTo)
open Equiv.Whole.UBFreeF4AlignLUBFree (alloca_err_ne_ub blockStep_alloca1_err)
open Equiv.Bridge (PtrMap)

/-!
# `dangle_stack.ll` at every oracle (the NoDanglingObs witness)

`dangle_stack.ll` (D-0001; rule-6 mutation of clause 5 of
`RunHypF6`, `NoDanglingObs`): `@f` is `%x = alloca i32`, `store i32 42, ptr %x`, `ret ptr %x`;
`@main` is `%p = call ptr @f()`, `%v = load i32, ptr %p`, `ret i32 %v`.

* **Vellvm** (`F6CorpusRun.obs_dangle_stack`): UB. `@f`'s `ret` frees its frame, and the `load`
  reads freed memory.
* **LLVM2Lean, every oracle** (`noUB`): `@f`'s `ret` ends its block (dead, not freed,
  `Mem.popFrame`), so the `load` passes `check` and reads poison (`Mem.load_dead`). The one
  exception is when an alive block has taken the dead block's addresses: then the load is refused
  with `reusedRead` (`unsupported`). The run returns, or stops with an `alloca` error
  (`illFormed`/`oom`), that refusal, or a load refusal (`unspecRead`/`addrRead`/`addrBarredRead`).
  None of these is `.ub`.
* **`not_E3`**: so E3 fails at every `ι` (`not_E3_of_noUB_at`, `E3AllOracleRest.not_E3_of_noUB` for
  a `@main` at index 1).

The proof follows `D0044E3.C.callee` / `C.main_call` (the same `@f`). It adds `@f`'s `store i32`
and has a `load i32` in place of the `store {}`, as in `GlueF6FullSW.call`.
-/

namespace Equiv.Whole.GlueF6FullDangle
open Equiv.Whole.F6Corpus (dangle_stackM dangle_stackP)

/-- `E3AllOracleRest.not_E3_of_noUB` for a module whose `@main` is function `f`. -/
theorem not_E3_of_noUB_at {ι : PtrMap} {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    (hs : startL m file = some (f, pure [])) (hV : ObsV (runV p) (.fin {} .ub))
    (hL : ∀ o, ∃ l r s, runL m f (pure []) o = .ret l (r, s) ∧ ∀ w, r ≠ .error (.ub w)) :
    ¬ E3 ι p m file := by
  rintro ⟨f', args, hs', oV, hV', o, hA⟩
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs').symm
  rw [ObsV.unique hV' hV] at hA
  obtain ⟨l, r, s, hr, hne⟩ := hL o
  rw [hr] at hA
  revert hA
  generalize hob : ObsL (.ret l (r, s)) = ob
  cases ob with
  | div c => simp [Agree]
  | fin out e =>
    cases e <;> simp [Agree, End.Agree]
    intro h; subst h; exact Equiv.Differences.E3AllOracleRest.obsL_ne_ub hne _ hob

/-- **A 4-byte read through a dead, unhidden block at offset 0 (block alignment 4)**: `check`
passes, or refuses with `reusedRead` (an alive block took its addresses). It is never UB. -/
theorem check_dead {m : Mem} {q : Ptr} {k : BlockMeta} (hq0 : q.blk ≠ 0)
    (hk : m.meta? q.blk = some k) (hd : k.live = .dead) (hh : k.hidden = false)
    (hs : k.size = 4) (ha : k.align = 4) (ho : q.off = 0) :
    m.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .read = .ok k ∨
      m.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .read = .error Mem.reusedRead := by
  cases hr : m.reused k with
  | false =>
    left
    rw [Mem.check_eq_ok_iff]
    refine ⟨hq0, hk, (by rw [hd]; decide), hh, (fun h => by cases h), ?_, ?_, ?_, fun _ => hr⟩
    · rw [ho, hs]; decide
    · rw [ha]; exact ⟨by decide, .inl (by decide)⟩
    · rw [ho]; exact .inl (by decide)
  | true =>
    right
    have h4 : (Ty.int 32).storeSize = 4 := by decide
    have h4' : alignOr (.int 32) 4 = 4 := by decide
    rw [h4, h4']
    unfold Mem.check
    simp [hq0, hk, hd, hh, hs, ha, ho, hr]

theorem tail [Who] (o : Orc) (s : St) (q0 : Val) (x : PVal 32) (m' : Mem)
    (hp : s.mem.popFrame = .ok m') :
    ∃ v, (blockStep (instsB {} dangle_stackM (Module.call {} dangle_stackM) 1 dangle_stackM.funcs[1] 0
      (.ret (some (.loc 1))) #[q0, .int 32 x] [])).run o s =
      .ret [] (.ok (.inr (.ret v)), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  simp only [instsB]
  refine ⟨.int 32 x, run_blockStep_ret ?_ (run_leaveU_ret rfl rfl rfl rfl rfl hp)⟩
  have : dangle_stackM.funcs[1].retAttrs = {} := by decide +kernel
  simp only [this]
  simp [Equiv.Sim.Term.checkAttrs_empty_int]

theorem blocks (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule dangle_stackM : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    0 < s₁.mem.blocks.size := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ :=
    initModule_run_inv (heval_of Equiv.Whole.F6Dangle.modF4_ds) hrun
  obtain ⟨-, hsz, -, -⟩ := hG.blocks
  have h1 := hF.meta?_old.1
  letI : Who := Who.main
  rw [hI.blocks_eq]
  have : St.init.mem.blocks.size = 1 := rfl
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`@f`'s call**: its `alloca` fails (not UB), or it returns a pointer `q` to its 4-byte block,
which `ret` has ended (dead, not freed), at offset 0 of a block other than null's. -/
theorem callee (o : Orc) (s : St) (hact : s.active = [1]) (hbs : 0 < s.mem.blocks.size)
    (hfr : s.mem.frames ≠ []) (hAs : s.accessFree = true) :
    (∃ l e s', (haveI : Who := Who.main; (Module.call {} dangle_stackM ⟨.fn 0, [], [], {}⟩).run o s) =
      .ret l (.error e, s') ∧ ∀ w, e ≠ .ub w) ∨
    (∃ q k s', (haveI : Who := Who.main; (Module.call {} dangle_stackM ⟨.fn 0, [], [], {}⟩).run o s) =
      .ret [] (.ok (.ret (.ptr (.val q))), s') ∧ s'.mem.meta? q.blk = some k ∧ k.live = .dead ∧
      k.hidden = false ∧ k.size = 4 ∧ k.align = 4 ∧ q.off = 0 ∧ q.blk ≠ 0 ∧
      s'.accessFree = s.accessFree ∧ s'.mem.frames ≠ [] ∧ s'.atexit = s.atexit) := by
  letI : Who := Who.main
  rw [run_call_fn (fn := dangle_stackM.funcs[0]) rfl rfl (by simp [hact]) (by simp [FrameRoom])]
  generalize hs1 : enterSt {} 0 (dangle_stackM.funcs[0].attrs.meet {}) s = s1
  have hb1 : s1.mem.blocks = s.mem.blocks := by rw [← hs1]; rfl
  have hf1 : s1.mem.frames.tail = s.mem.frames := by rw [← hs1]; rfl
  have hb' : (blockStep (fnBody {} dangle_stackM (Module.call {} dangle_stackM) 0 dangle_stackM.funcs[0] (0, #[]))).run o s1 =
      (blockStep (instsB {} dangle_stackM (Module.call {} dangle_stackM) 0 dangle_stackM.funcs[0] 0
        (.ret (some (.loc 0))) #[]
        [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false,
         .store (.int 32) (.const (.int 32 42#32)) (.loc 0) 4 false none {}])).run o s1 := by
    rw [fnBody_insts (b := dangle_stackM.funcs[0].blocks[0]) rfl]; rfl
  have hfin : ∀ l e s', (blockStep (fnBody {} dangle_stackM (Module.call {} dangle_stackM) 0 dangle_stackM.funcs[0] (0, #[]))).run o s1 =
      .ret l (.error e, s') → (runBM (fnBody {} dangle_stackM (Module.call {} dangle_stackM) 0 dangle_stackM.funcs[0]) (0, #[])).run o s1 =
      .ret l (.error e, s') := by
    intro l e s' h
    exact runBM_error (b := dangle_stackM.funcs[0].blocks[0]) rfl
      (by rw [← h, fnBody_insts (b := dangle_stackM.funcs[0].blocks[0]) rfl]; rfl)
  cases hal : (MemInst.charged s1.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).alloca (Ty.int 32).allocSize
      (alignOr (.int 32) 4) false (o.int (FVM.HasTicks.tick s1 FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} dangle_stackM (Module.call {} dangle_stackM) 0 dangle_stackM.funcs[0] 0 _ #[] _ o s1 _ 4
      rfl (by decide +kernel) e hal
    left
    exact ⟨_, _, _, hfin _ _ _ (hb'.trans h), alloca_err_ne_ub hal (by decide +kernel)⟩
  | ok r =>
    obtain ⟨q, m2⟩ := r
    rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} dangle_stackM (Module.call {} dangle_stackM) 0 dangle_stackM.funcs[0] 0 _ #[] _ o s1 _ 4
      rfl (by decide +kernel) q m2 hal] at hb'
    obtain ⟨fr, frs, x, hfr2, -, -, hq, hm2⟩ := Mem.alloca_eq_ok hal
    have hmcb : (MemInst.charged s1.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).blocks = s1.mem.blocks := rfl
    have hmcf : (MemInst.charged s1.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).frames = s1.mem.frames := rfl
    rw [hmcb] at hq hm2
    rw [hmcf] at hfr2
    have hfrs : frs = s.mem.frames := by rw [← hf1, hfr2]; rfl
    generalize hs2 : ((FVM.HasTicks.bump s1 FVM.ChoiceKind.int).setMem
      (MemInst.charged s1.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.int 32).allocSize))).setMem m2 = s2 at hb'
    have hm2' : s2.mem = m2 := by rw [← hs2]; rfl
    have hA2 : s2.accessFree = s.accessFree := by rw [← hs2, ← hs1]; rfl
    obtain ⟨k, hk, hks, hka, hkl, hkh, hkk⟩ : ∃ k, s2.mem.meta? q.blk = some k ∧ k.size = 4 ∧ k.align = 4 ∧
        k.live = .alive ∧ k.hidden = false ∧ k.kind = .stack := by
      rw [hm2', hm2, hq]; simp [Mem.meta?]; decide +kernel
    have hq0 : q.blk ≠ 0 := by rw [hq, hb1]; exact Nat.pos_iff_ne_zero.mp hbs
    have hqo : q.off = 0 := by rw [hq]
    -- the `store i32 42, ptr %x`
    have hcw : s2.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .write = .ok k := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq0, hk, (by rw [hkl]; decide), hkh, (fun _ => ⟨hkl, by simp [BlockMeta.readOnly, hkk]⟩), ?_, ?_, ?_,
        fun h => by cases h⟩
      · rw [hqo, hks]; decide
      · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hqo]; exact .inl (by decide)
    have hst : s2.mem.store (.int 32) (.val q) (.int 32 (.val 42#32)) (alignOr (.int 32) 4) =
        .ok (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 42#32)))) := by
      have hcw' : s2.mem.check q 4 (alignOr (.int 32) 4) .write = .ok k := hcw
      have h1 : (Ty.int 32).storable = true := by decide
      have h2 : (Ty.int 32).admits (Val.int 32 (PVal.val 42#32)) = true := by decide
      simp [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure, h1, h2, hcw']
    rw [Equiv.Sim.InstrF3.blockStep_store {} dangle_stackM (Module.call {} dangle_stackM) 0 dangle_stackM.funcs[0] 0 _ _ _ (.int 32) _ _ 4
      (.val q) (.int 32 (.val 42#32)) o s2 (hA2.trans hAs) (by simp) (by simp) (.inr (.inl ⟨q, rfl⟩)) _ hst] at hb'
    generalize hs3 : s2.setMem (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 42#32)))) = s3 at hb'
    have hk3 : s3.mem.meta? q.blk = some k := by rw [← hs3]; exact hk
    have hf3 : s3.mem.frames = { fr with blks := q.blk :: fr.blks } :: frs := by
      rw [← hs3]; show (s2.mem.writeBytes _ _ _).frames = _
      rw [Mem.frames_writeBytes, hm2', hm2, hq]
    obtain ⟨m', hp, hm'⟩ : ∃ m', s3.mem.popFrame = .ok m' ∧
        m'.meta? q.blk = some { k with live := .dead } ∧ m'.frames = frs := by
      refine ⟨{ s3.mem.endAll (q.blk :: fr.blks) with frames := frs, used := fr.usedAt }, ?_, ?_, rfl⟩
      · unfold Mem.popFrame; rw [hf3]
      · show (Mem.endAll _ _).meta? q.blk = _
        rw [Mem.meta?_endAll, hk3]
        simp
    have he : (((Opd.loc 0).eval (((#[] : Env).push (.ptr (.val q))).push .unit) : M Val) >>= fun w =>
        checkAttrs s!"return value of @{dangle_stackM.funcs[0].name}" dangle_stackM.funcs[0].retAttrs w).run o s3 =
        .ret [] (.ok (.ptr (.val q)), s3) := by
      have hra : dangle_stackM.funcs[0].retAttrs = {} := by decide +kernel
      have hev : ((Opd.loc 0).eval (((#[] : Env).push (.ptr (.val q))).push .unit) : M Val) =
          pure (.ptr (.val q)) := by simp
      rw [hra, hev, pure_bind, checkAttrs_empty_ptr]
      have : (s3.mem.addrOf q).isSome = true := by simp [Mem.addrOf, hk3]
      have hg : (getMem : M Mem).run o s3 = .ret [] (.ok s3.mem, s3) := rfl
      simp only [FVM.SemM.run_bind, hg, FVM.T.ret_bind, FVM.T.prepend_nil]
      simp [this]
    have hl := run_leaveU_ret (fn := dangle_stackM.funcs[0]) (ρ := ((#[] : Env).push (.ptr (.val q))).push .unit)
      (v := .ptr (.val q)) (o := o) rfl rfl rfl rfl rfl hp
    right
    refine ⟨q, _, _, run_runBM_ret (hb'.trans (run_blockStep_ret he hl)), hm'.1, rfl, hkh, hks, hka, hqo,
      hq0, ?_, ?_, ?_⟩
    · simp only [StG.accessFree, HeapReg.quiet_mem]
      rw [← hs3, ← hs2, ← hs1]; rfl
    · show m'.frames ≠ []
      rw [hm'.2, hfrs]; exact hfr
    · rw [← hs3, ← hs2, ← hs1]; rfl

/-- `@main`'s call of `@f`. -/
abbrev cD : Call := match dangle_stackM.funcs[1].blocks[0]!.insts with | [.call c, _] => c | _ => default

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`@main` of `dangle_stack.ll` at any oracle**: it returns, or stops with an outcome that is
not `.ub`. `@f`'s call errors (not UB), or returns `q` into its dead block; the `load i32` through
`q` then reads (poison, `Mem.load_dead`), or is refused (`reusedRead`, `unspecRead`, `addrRead`,
`addrBarredRead`), never UB. -/
theorem call (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule dangle_stackM : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    (∃ l v s₂, (haveI : Who := Who.main; (Module.call {} dangle_stackM ⟨.fn 1, [], [], {}⟩).run o s₁) =
        .ret l (.ok (.ret v), s₂) ∧ s₂.atexit.handlers = []) ∨
    (∃ l e s₂, (haveI : Who := Who.main; (Module.call {} dangle_stackM ⟨.fn 1, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of Equiv.Whole.F6Dangle.modF4_ds) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval_of Equiv.Whole.F6Dangle.modF4_ds) hrun
  have hsz0 := blocks o s₁ hrun
  rw [run_call_fn (fn := dangle_stackM.funcs[1]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 1 dangle_stackM.funcs[1] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 1 (dangle_stackM.funcs[1].attrs.meet {}) s₁ = s at hAs
  have hact : s.active = [1] := by rw [← hs]; simp [enterSt, hQ.1]
  have hhs : s.atexit.handlers = [] := by rw [← hs]; exact hQ.2.1
  have hbs : 0 < s.mem.blocks.size := by rw [← hs]; exact hsz0
  have hfrs : s.mem.frames ≠ [] := by rw [← hs]; simp [enterSt, pushMem, Mem.pushFrame]
  have hfin : ∀ l e s', (blockStep (fnBody {} dangle_stackM (Module.call {} dangle_stackM) 1 dangle_stackM.funcs[1] (0, #[]))).run o s =
      .ret l (.error e, s') → (runBM (fnBody {} dangle_stackM (Module.call {} dangle_stackM) 1 dangle_stackM.funcs[1]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := dangle_stackM.funcs[1].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := dangle_stackM.funcs[1].blocks[0]) rfl]; rfl
  have hb' : (blockStep (fnBody {} dangle_stackM (Module.call {} dangle_stackM) 1 dangle_stackM.funcs[1] (0, #[]))).run o s =
      (blockStep (instsB {} dangle_stackM (Module.call {} dangle_stackM) 1 dangle_stackM.funcs[1] 0
        (.ret (some (.loc 1))) #[]
        [.call cD, .load (.int 32) (.loc 0) 4 false {} none {}])).run o s := by
    rw [fnBody_insts (b := dangle_stackM.funcs[1].blocks[0]) rfl]; rfl
  have hC : Equiv.Sim.CallF4.CallF4 (o := o) dangle_stackM (#[] : Env) cD 0 dangle_stackM.funcs[0] [] s :=
    { callee := rfl, func := rfl, fty := rfl, varargs := rfl, argAttrs := rfl, attrs := rfl,
      retAttrs := rfl, md := rfl, cc := rfl, fnParams := by decide +kernel, fnRet := by decide +kernel,
      len := rfl,
      eval := by intro j a w ha hw; simp at hw
      plain := by intro w hw; simp at hw }
  obtain ⟨kL, hcall, hkL⟩ := Equiv.Sim.CallF4.blockStep_call4 (cfg := {}) (call := Module.call {} dangle_stackM)
    (f := 1) (caller := dangle_stackM.funcs[1]) (lb := 0)
    (k := fun v => instsB {} dangle_stackM (Module.call {} dangle_stackM) 1 dangle_stackM.funcs[1] 0
      (.ret (some (.loc 1))) ((#[] : Env).push v) [.load (.int 32) (.loc 0) 4 false {} none {}])
    hC (by decide) (by decide)
  have hb2 := hb'.trans hcall
  rw [show cD.args.map (·.ty) = [] from rfl] at hb2
  rcases callee o s hact hbs hfrs hAs with ⟨l, e, s', hc, hne⟩ | ⟨q, k, s', hc, hk, hd, hkh, hks, hka, hqo, hq0, hA', hfr', hat'⟩
  · rw [hc, Equiv.Differences.D0044E3.C.thenK_err] at hb2
    exact .inr ⟨_, _, _, hfin _ _ _ hb2, hne⟩
  · rw [hc, Equiv.Differences.D0044E3.C.thenK_ret, hkL _ _ (Equiv.Sim.CallF3.plainVS_ptr hk)] at hb2
    simp only [T.prepend_nil] at hb2
    have hA2 : s'.accessFree = true := hA'.trans hAs
    have hh2 : s'.atexit.handlers = [] := by rw [hat']; exact hhs
    have hp : EvalsTo ((#[] : Env).push (.ptr (.val q))) (.loc 0) o s' (.ptr (.val q)) :=
      EvalsTo.of_pure (by simp)
    have herr : ∀ e, (∀ w, e ≠ .ub w) →
        s'.mem.loadU (.int 32) (.val q) (alignOr (.int 32) 4) = .error e →
        ∃ l e s₂, (runBM (fnBody {} dangle_stackM (Module.call {} dangle_stackM) 1 dangle_stackM.funcs[1]) (0, #[])).run o s =
          .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
      intro e he hl
      rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s' hA2 hp _ hl] at hb2
      exact ⟨_, e, _, hfin _ _ _ hb2, he⟩
    obtain ⟨m', hpop⟩ : ∃ m', s'.mem.popFrame = .ok m' := by
      unfold Mem.popFrame
      split
      · contradiction
      · exact ⟨_, rfl⟩
    rcases Mem.loadU_cases s'.mem (.int 32) (.val q) (alignOr (.int 32) 4) with hl | ⟨hl, -⟩
    · rcases check_dead hq0 hk hd hkh hks hka hqo with hcr | hcr
      · rw [Mem.load_eq (by decide) hcr] at hl
        rcases Equiv.Sim.InstrF4Mem.intReadOK_or_barred s' (.int 32) (.val q) (alignOr (.int 32) 4) with hR | hR
        · rw [blockStep_load4 _ _ _ _ _ _ _ _ _ _ _ _ _ o s' hA2 hp _ hR hl
            (Equiv.Sim.InstrF3.apply_empty _ trivial)] at hb2
          obtain ⟨v, hv⟩ := tail o s' (.ptr (.val q)) _ m' hpop
          left
          exact ⟨_, _, _, run_runBM_ret (hb2.trans hv), hh2⟩
        · right
          rw [Equiv.Sim.InstrF4Mem.blockStep_load4_barred _ _ _ _ _ _ _ _ _ _ _ _ _ o s' hA2 hp _ rfl hR] at hb2
          exact ⟨_, _, _, hfin _ _ _ hb2, fun w h => by simp [Mem.addrBarredRead, capBreachOut] at h⟩
      · right
        refine herr Mem.reusedRead (fun w h => by simp [Mem.reusedRead] at h) ?_
        rw [hl]
        have hst : (Ty.int 32).storable = true := by decide
        simp only [Mem.load, Mem.deref, bind, Except.bind, hst, hcr]
        rfl
    · right
      rcases hl with hl | hl
      · exact herr _ (fun w h => by simp [Mem.unspecRead] at h) hl
      · exact herr _ (fun w h => by simp [Mem.addrRead] at h) hl

/-- **`dangle_stack.ll`, LLVM2Lean, every oracle**: the run is never UB. -/
theorem noUB (o : Orc) :
    ∃ l r s, runL dangle_stackM 1 (pure []) o = .ret l (r, s) ∧ ∀ w, r ≠ .error (.ub w) := by
  obtain ⟨s₁, hi, -⟩ := Equiv.Differences.D0044E3.init_ret0 (m := dangle_stackM) (by decide +kernel)
    (by decide +kernel) o
  rcases call o s₁ hi with ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · exact ⟨_, _, _, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh, fun w h => by cases h⟩
  · refine ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc), ?_⟩
    intro w h; cases h; exact he w rfl

/-- **E3 fails on `dangle_stack.ll`**: Vellvm is UB, and no oracle makes LLVM2Lean's run UB. -/
theorem not_E3 (ι : PtrMap) : ¬ E3 ι dangle_stackP dangle_stackM "dangle_stack.ll" :=
  not_E3_of_noUB_at Equiv.Whole.F6Corpus.start_dangle_stack Equiv.Whole.F6Corpus.obs_dangle_stack noUB

/-! ## The rule-6 witness for `RunHypF6`'s clause `NoDanglingObs` -/

section Witness
open Equiv.Corr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Full Equiv.Whole.GlueF6FullExamples
open Equiv.Whole.F6Corpus (inF6_dangle_stack corrP_dangle_stack)

theorem fileOk_ds : FileOk "dangle_stack.ll" := by unfold FileOk; decide +kernel

theorem argcFileOk_ds : GlueF3.ArgcFileOk dangle_stackM "dangle_stack.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 1) (fn := dangle_stackM.funcs[1]) _ (by decide +kernel) (by rfl)
    (by rfl)

/-- `RunHypF6` fails on `dangle_stack.ll` through its clause 5, `NoDanglingObs`. -/
theorem not_runHypF6_ds : ¬ RunHypF6 dangle_stackP :=
  fun h => F6Dangle.not_noDanglingObs_dangle_stack h.2.2.2.2.2.1

/-- **Witness for `RunHypF6`, clause `NoDanglingObs`** (`dangle_stack.ll`, D-0001): every other
premise of `equiv_F6F_stmt` holds, `RunHypF6` fails (clause 5), and so does the conclusion
(Vellvm's UB against LLVM2Lean's non-UB end at every oracle). Of `RunHypF6`'s other clauses, none
is established here. -/
theorem noDanglingObs_witness (ι : PtrMap) :
    Equiv.Fragment.InF6 dangle_stackP ∧ CorrP dangle_stackP dangle_stackM ∧
      FileOk "dangle_stack.ll" ∧ GlueF3.ArgcFileOk dangle_stackM "dangle_stack.ll" ∧
      ¬ NoDanglingObs dangle_stackP ∧ ¬ RunHypF6 dangle_stackP ∧
      ¬ ConclF6F ι dangle_stackP dangle_stackM "dangle_stack.ll" :=
  ⟨inF6_dangle_stack, corrP_dangle_stack, fileOk_ds, argcFileOk_ds,
    F6Dangle.not_noDanglingObs_dangle_stack, not_runHypF6_ds, not_concl_of_not_E3 (not_E3 ι)⟩

end Witness

end Equiv.Whole.GlueF6FullDangle
