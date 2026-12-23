import Equiv.Whole.GlueF6FullAggFragCorpus
import Equiv.Whole.GlueF6FullErrAt
import Equiv.Sim.MemIntrSim4
import Equiv.Sim.InstrF6Mem
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Whole.UBFreeF4AlignLUBFree
open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Ops.MemInvInitF4 (initModule_run_inv heval_of)
open Equiv.Sim.InstrF4Mem (blockStep_load4_err EvalsTo)
open Equiv.Whole.UBFreeF4AlignLUBFree (blockStep_alloca1_err)

/-!
# LLVM2Lean's run of `agg_fragbits.ll` at every oracle (`LErrAll`)

D-0059's program (`agg_fragbits.ll`): `%x = alloca i32`,
`%d = alloca ptr`, `store ptr %x, ptr %d`, `%h = getelementptr i8, ptr %d, i64 4`,
`store i32 0, ptr %h`, `%v = load {ptr}, ptr %d`, `extractvalue`, `icmp eq null`, `zext`, `ret`.

`lErrAll` proves `LErrAll`: `runL agg_fragbitsM 0` ends in an error at every oracle. `@main`'s one
block (`body`), at any oracle:
* the two `alloca`s: an error ends the run; otherwise `%d` is a fresh alive stack block of size 8,
  align 8, at offset 0 (`alloca_step`, `alloca_facts`);
* `store ptr %x, ptr %d` writes `%x`'s 8 fragments (`enc_ptr`); the `gep` moves `%d` by 4 (`gep4`);
  `store i32 0, ptr %h` overwrites bytes 4–7 with data bytes; a store error ends the run;
* `load {ptr}, ptr %d`: the access is in bounds (`chk`), the bytes are `%x`'s fragments 0–3 and then
  4 zero data bytes (`bytes_at`), and `Fixed.loadRefusal` refuses them with `Mem.addrRead`
  (`refusal`: `loadHidesAddr`'s aggregate arm, then `leafHidesAddr`'s `ptr` arm, as the leaf starts
  with a fragment and is not that pointer's 8 fragments). The refusal reads only the bytes, so it
  holds at every oracle.

`not_E3`: with Vellvm's `ret i32 0` (`obs_agg_fragbits`), `GlueF6FullErrAt.not_E3_of_err_at`
refutes E3.
-/

namespace Equiv.Whole.GlueF6FullAggFrag

set_option maxRecDepth 100000 in
theorem modF4_af : Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower agg_fragbitsP) agg_fragbitsM where
  globals := by rw [lower_agg_fragbits]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_agg_fragbits]; decide +kernel
  nodup := by rw [lower_agg_fragbits]; decide +kernel
  noKernel := by decide +kernel

theorem insts : agg_fragbitsM.funcs[0].blocks[0].insts =
    [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false,
     .alloca (.ptr 0) 32 (.const (.int 32 1)) 8 false,
     .store (.ptr 0) (.loc 0) (.loc 1) 8 false none {},
     .gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.loc 1)
       [(64, .const (.int 64 4#64))] 0,
     .store (.int 32) (.const (.int 32 0#32)) (.loc 3) 4 false none {},
     .load (.struct false [.ptr 0]) (.loc 1) 8 false {} none {},
     .extractValue (.struct false [.ptr 0]) (.loc 5) [0],
     .icmp .eq false (.ptr 0) (.loc 6) (.const (.null 0)),
     .cast .zext {} (.int 1) (.int 32) (.loc 7)] := by rfl

theorem alloca_facts {M : Mem} {n al c : Nat} {q : Ptr} {m2 : Mem} (hal : M.alloca n al false c = .ok (q, m2)) :
    q = ⟨M.blocks.size, 0, []⟩ ∧
    (∃ k, m2.meta? q.blk = some k ∧ k.size = n ∧ k.align = al ∧ k.live = .alive ∧ k.hidden = false ∧
      k.kind = .stack) ∧
    (∀ b, b < M.blocks.size → m2.meta? b = M.meta? b) ∧ m2.blocks.size = M.blocks.size + 1 := by
  obtain ⟨fr, frs, x, -, -, -, hq, hm⟩ := Mem.alloca_eq_ok hal
  subst hq hm
  refine ⟨rfl, by simp [Mem.meta?], fun b hb => ?_, by simp⟩
  show (M.blocks.push _)[b]? = M.blocks[b]?
  rw [Array.getElem?_push]; simp [Nat.ne_of_lt hb]

/-- `Mem.check` passes on an alive 8-byte stack block of alignment 8 (`n` bytes from `q.off`). -/
theorem chk (M : Mem) (q : Ptr) (k : BlockMeta) (hk : M.meta? q.blk = some k) (hs : k.size = 8)
    (ha : k.align = 8) (hl : k.live = .alive) (hh : k.hidden = false) (hkk : k.kind = .stack)
    (hq0 : q.blk ≠ 0) (n a : Nat) (hn : q.off.toNat + n ≤ 8) (ha8 : 8 % a = 0) (hoa : q.off.toNat % a = 0)
    (acc : Mem.Access) :
    M.check q n a acc = .ok k := by
  rw [Mem.check_eq_ok_iff]
  refine ⟨hq0, hk, by rw [hl]; decide, hh, fun _ => ⟨hl, by simp [BlockMeta.readOnly, hkk]⟩, ?_, ?_, ?_,
    fun _ => Mem.reused_of_live_ne (by rw [hl]; decide)⟩
  · rw [hs]; exact hn
  · rw [ha]; exact ⟨by decide, .inl ha8⟩
  · exact .inl hoa

/-- `i32 0`'s 4 data bytes. -/
def EZ : List Byte := encode (.int 32) (.int 32 (.val 0#32))

theorem enc_ptr (q : Ptr) : encode (.ptr 0) (.ptr (.val q)) = q.frags 0 := by rfl

theorem leaves_sp : Ty.leaves (.struct false [.ptr 0]) 0 = [(0, .ptr 0)] := by rfl

theorem bytes_eq (q : Ptr) : (q.frags 0).take 4 ++ EZ =
    [.frag q 0 0, .frag q 1 0, .frag q 2 0, .frag q 3 0, .bits 0 0, .bits 0 0, .bits 0 0, .bits 0 0] := by
  rfl

theorem refusal (fx : BlockId → Option Fixed) (q : Ptr) :
    Fixed.loadRefusal fx (.struct false [.ptr 0]) ((q.frags 0).take 4 ++ EZ) = some Mem.addrRead := by
  have hne' : [Byte.frag q 0 0, .frag q 1 0, .frag q 2 0, .frag q 3 0, .bits 0 0, .bits 0 0, .bits 0 0,
      .bits 0 0] ≠ q.frags 0 := by
    intro h
    have := congrArg (fun l => l[4]?) h
    simp [Ptr.frags] at this
  simp only [Fixed.loadRefusal, Bytes.unspecHit, Fixed.loadHidesAddr, leaves_sp]
  rw [bytes_eq]
  simp [Bytes.leafUnspec, Fixed.leafHidesAddr, Byte.isUnspec]
  exact hne'

theorem gep4 [Who] (o : Orc) (s : St) (q : Ptr) :
    Equiv.Ops.runMG o (gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.val q)
      [⟨64, .val 4#64⟩] 0) s = .ok (.val { q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + 4) }) := by
  have := Equiv.Ops.gep_noflags (.int 8) (.val q) [⟨64, .val 4#64⟩] o s
  rw [this]
  have hb : Equiv.Ops.idxBits [⟨64, PVal.val 4#64⟩] = some [(4, true, true)] := by decide
  have ht : Equiv.Ops.termsE (Ty.int 8) [4] = .ok [4] := by decide
  have hu : Equiv.Ops.termsE (Ty.int 8) [4 % 2 ^ 64] = .ok [4] := by decide
  simp only [hb, List.map_cons, List.map_nil, ht, hu]
  rfl


set_option maxHeartbeats 4000000 in
theorem alloca_step [Who] (call : CallTarget → M Ret) (t : Ty) (n al : Nat) (ht : t.allocSize = n)
    (hn : n < Mem.maxAlloc) (a : Nat) (ha : alignOr t a = al) (rest : List Inst) (ρ : Env) (o : Orc) (s : St)
    (hA : s.accessFree = true) :
    (∃ l e s', (blockStep (instsB {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 (.ret (some (.loc 8))) ρ
        (.alloca t 32 (.const (.int 32 1)) a false :: rest))).run o s = .ret l (.error e, s')) ∨
    ∃ q s', (blockStep (instsB {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 (.ret (some (.loc 8))) ρ
        (.alloca t 32 (.const (.int 32 1)) a false :: rest))).run o s =
        (blockStep (instsB {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 (.ret (some (.loc 8)))
          (ρ.push (.ptr (.val q))) rest)).run o s' ∧
      s'.accessFree = true ∧ q = ⟨s.mem.blocks.size, 0, []⟩ ∧
      (∃ k, s'.mem.meta? q.blk = some k ∧ k.size = n ∧ k.align = al ∧ k.live = .alive ∧ k.hidden = false ∧
        k.kind = .stack) ∧
      (∀ b, b < s.mem.blocks.size → s'.mem.meta? b = s.mem.meta? b) ∧
      s'.mem.blocks.size = s.mem.blocks.size + 1 := by
  cases hal : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      t.allocSize)).alloca t.allocSize (alignOr t a) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 _ ρ rest o s t a
      rfl (by rw [ht]; exact hn) e hal
    exact .inl ⟨_, _, _, h⟩
  | ok r =>
    obtain ⟨q, m2⟩ := r
    right
    refine ⟨q, _, Equiv.Sim.InstrF3.blockStep_alloca1 {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 _ ρ rest o s
      t a rfl (by rw [ht]; exact hn) q m2 hal, by simpa [FVM.HasTicks.bump] using hA, ?_⟩
    rw [ht, ha] at hal
    obtain ⟨h1, h2, h3, h4⟩ := alloca_facts hal
    exact ⟨h1, h2, h3, h4⟩

/-- The 8 bytes at `%d` after the two stores: `%x`'s first 4 fragments, then `i32 0`'s bytes. -/
theorem bytes_at (M : Mem) (b : BlockId) (q : Ptr) :
    ((M.writeBytes b 0 (q.frags 0)).writeBytes b 4 EZ).readBytes b 0 8 = (q.frags 0).take 4 ++ EZ := by
  simp [Mem.readBytes, List.range_succ, Mem.byteAt_writeBytes, Ptr.frags, EZ]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem body [Who] (call : CallTarget → M Ret) (o : Orc) (s : St) (hAs : s.accessFree = true) :
    ∃ l e s', (blockStep (instsB {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 (.ret (some (.loc 8))) #[]
      agg_fragbitsM.funcs[0].blocks[0].insts)).run o s = .ret l (.error e, s') := by
  rw [insts]
  rcases alloca_step call (.int 32) 4 4 rfl (by decide) 4 rfl _ _ o s hAs with
    h | ⟨q0, s1, h, hA1, hq0, ⟨k0, hk0, -, -, hk0l, -, -⟩, -, hsz1⟩
  · exact h
  rw [h]
  rcases alloca_step call (.ptr 0) 8 8 rfl (by decide) 8 rfl _ _ o s1 hA1 with
    h | ⟨q1, s2, h, hA2, hq1, ⟨k1, hk1, hk1s, hk1a, hk1l, hk1h, hk1k⟩, hold2, hsz2⟩
  · exact h
  rw [h]
  have hb1 : q1.blk ≠ 0 := by rw [hq1, hsz1]; exact Nat.succ_ne_zero _
  have ho1 : q1.off = 0 := by rw [hq1]
  generalize hρ2 : (((#[] : Env).push (.ptr (.val q0))).push (.ptr (.val q1))) = ρ2
  -- store ptr %x, ptr %d
  cases hst1 : s2.mem.store (.ptr 0) (.val q1) (.ptr (.val q0)) (alignOr (.ptr 0) 8) with
  | error e =>
    exact ⟨_, _, _, Equiv.Sim.InstrF3.blockStep_store_err {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 _ ρ2 _
      (.ptr 0) _ _ 8 (.val q1) (.ptr (.val q0)) o s2 hA2 (by rw [← hρ2]; simp) (by rw [← hρ2]; simp)
      (.inr (.inl ⟨q1, rfl⟩)) e hst1⟩
  | ok m3 =>
  rw [Equiv.Sim.InstrF3.blockStep_store {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 _ ρ2 _ (.ptr 0) _ _ 8
    (.val q1) (.ptr (.val q0)) o s2 hA2 (by rw [← hρ2]; simp) (by rw [← hρ2]; simp) (.inr (.inl ⟨q1, rfl⟩)) _ hst1]
  obtain ⟨q1', -, hq1', -, -, -, hm3⟩ := Mem.store_eq_ok hst1
  cases hq1'
  rw [ho1, enc_ptr] at hm3
  have hA3 : (s2.setMem m3).accessFree = true := by simpa using hA2
  -- %h = getelementptr i8, ptr %d, i64 4
  rw [Equiv.Sim.InstrF4Mem.blockStep_gep4 {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 _ _ _ _ _ _ _
    (.val q1) [⟨64, .val 4#64⟩] o _ (EvalsTo.of_pure (by rw [← hρ2]; simp)) (by simp), gep4]
  dsimp only
  generalize hq4 : ({ q1 with off := BitVec.ofInt 64 ((q1.off.toNat : Int) + 4) } : Ptr) = q4
  have hq4b : q4.blk = q1.blk := by rw [← hq4]
  have hq4o : q4.off.toNat = 4 := by rw [← hq4]; simp only [ho1]; rfl
  -- store i32 0, ptr %h
  cases hst2 : (s2.setMem m3).mem.store (.int 32) (.val q4) (.int 32 (.val 0#32)) (alignOr (.int 32) 4) with
  | error e =>
    exact ⟨_, _, _, Equiv.Sim.InstrF3.blockStep_store_err {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 _
      ((ρ2.push .unit).push (.ptr (.val q4))) _ (.int 32) _ _ 4 (.val q4) (.int 32 (.val 0#32)) o _ hA3
      (by simp [← hρ2]) (by simp [← hρ2]) (.inr (.inl ⟨q4, rfl⟩)) e hst2⟩
  | ok m4 =>
  rw [Equiv.Sim.InstrF3.blockStep_store {} agg_fragbitsM call 0 agg_fragbitsM.funcs[0] 0 _
    ((ρ2.push .unit).push (.ptr (.val q4))) _ (.int 32) _ _ 4 (.val q4) (.int 32 (.val 0#32)) o _ hA3
    (by simp [← hρ2]) (by simp [← hρ2]) (.inr (.inl ⟨q4, rfl⟩)) _ hst2]
  obtain ⟨q4', -, hq4', -, -, -, hm4⟩ := Mem.store_eq_ok hst2
  cases hq4'
  rw [hq4b, hq4o] at hm4
  have hA4 : ((s2.setMem m3).setMem m4).accessFree = true := by simpa using hA3
  have hk1_4 : ((s2.setMem m3).setMem m4).mem.meta? q1.blk = some k1 := by
    show m4.meta? q1.blk = some k1
    rw [hm4, hm3]; simpa using hk1
  -- %v = load { ptr }, ptr %d: refused
  have hc1 := chk _ q1 k1 hk1_4 hk1s hk1a hk1l hk1h hk1k hb1 8 (alignOr (.struct false [.ptr 0]) 8)
    (by rw [ho1]; decide) (by decide) (by rw [ho1]; decide) .read
  have hbo : ((s2.setMem m3).setMem m4).mem.bytesOf k1 q1 (Ty.struct false [.ptr 0]).storeSize =
      (q0.frags 0).take 4 ++ EZ := by
    show m4.bytesOf k1 q1 8 = _
    rw [Mem.bytesOf, ite_eq_right (by rw [hk1l]; decide), ho1, hm4, hm3]
    exact bytes_at _ _ _
  have hlu := Mem.loadU_eq (m := ((s2.setMem m3).setMem m4).mem) (t := .struct false [.ptr 0])
    (a := alignOr (.struct false [.ptr 0]) 8) (by decide) hc1
  rw [hbo, refusal] at hlu
  exact ⟨_, _, _, blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o _ hA4
    (EvalsTo.of_pure (by rw [← hρ2]; simp)) _ hlu⟩

set_option maxHeartbeats 4000000 in
theorem call (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule agg_fragbitsM : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    ∃ l e s₂, (haveI : Who := Who.main; (Module.call {} agg_fragbitsM ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of modF4_af) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval_of modF4_af) hrun
  rw [run_call_fn (fn := agg_fragbitsM.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 agg_fragbitsM.funcs[0] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 0 (agg_fragbitsM.funcs[0].attrs.meet {}) s₁ = s at hAs
  obtain ⟨l, e, s', h⟩ := body (Module.call {} agg_fragbitsM) o s hAs
  have hfin : (runBM (fnBody {} agg_fragbitsM (Module.call {} agg_fragbitsM) 0 agg_fragbitsM.funcs[0]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    refine runBM_error (b := agg_fragbitsM.funcs[0].blocks[0]) rfl ?_
    rw [← h]; rfl
  exact ⟨_, _, _, hfin⟩

/-- **LLVM2Lean's run of `agg_fragbits.ll` ends in an error at every oracle.** -/
def LErrAll : Prop := ∀ o, ∃ l e s, runL agg_fragbitsM 0 (pure []) o = .ret l (.error e, s)

/-- **`LErrAll`**: the `load {ptr}` is refused (`Mem.addrRead`), or an earlier step errs. -/
theorem lErrAll : LErrAll := by
  intro o
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4 modF4_af
    (by rw [lower_agg_fragbits]; decide +kernel) (by rw [lower_agg_fragbits]; decide +kernel) o
  obtain ⟨l, e, s₂, hc⟩ := call o s₁ hi
  exact ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc)⟩

/-- **E3 fails on `agg_fragbits.ll`**: Vellvm returns `i32 0` (`obs_agg_fragbits`), LLVM2Lean errs at
every oracle (`lErrAll`). -/
theorem not_E3 (ι : Equiv.Bridge.PtrMap) : ¬ E3 ι agg_fragbitsP agg_fragbitsM "agg_fragbits.ll" :=
  GlueF6FullErrAt.not_E3_of_err_at start_agg_fragbits obs_agg_fragbits ⟨_, rfl⟩ lErrAll

end Equiv.Whole.GlueF6FullAggFrag
