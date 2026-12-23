import Equiv.Whole.GlueF6FullWildNext
import Equiv.Sim.MemIntrSim4
import Equiv.Sim.InstrF6Mem
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Whole.PtrOpI2PSimF6
import Equiv.Ops.HeapNotDeadInit
import Equiv.Ops.MemInvInitF4R
import Equiv.Whole.UBFreeF4ConverseExactCall
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L

/-!
# LLVM2Lean's run of `wild_next.ll` at every oracle (`LErrAll`)

`GlueF6FullWildNext.LErrAll` is proved here (`lErrAll`), and with it the unconditional witness
`noWildAccess_witness`. The walk, at any oracle `o`:

* **Placement** (`init_only1`): after `initModule wild_nextM`, `@g4` is block 1 (8 bytes, alive)
  and no other block covers `@g4 + 4` (`Only1`). This holds because every block is alive or empty
  (`AllAlive`, through `GChain`/`FChain`), and alive blocks are pairwise disjoint and fit below
  `layout.top` (`Mem.Wf.placed`, `noHeap_initModule_run`). `enterSt` keeps every block record.
* **The block** (`body`): `ptrtoint @g4` either errors or gives `k1.addr` and exposes block 1
  (`exec_p2i`); `add 4` (`exec_add`); `inttoptr` gives `.noprov (k1.addr + 4)` (`exec_i2p`); the
  8-byte `load` then errors (`blockStep_loadR_err`). Exposure makes the use UB, or resolves the
  address to `⟨1, 4, []⟩` (`exposedRes_only1`), where `loadU` fails `Mem.check`'s bounds clause
  (`loadU_oob`), or does not resolve it, where `deref` refuses the unprovenanced pointer
  (`loadU_res`).
* **The call** (`call`, `lErrAll`): `GlueF6FullNullpunL`'s skeleton (`run_call_fn`,
  `runBM_error`, `Glue.runAt_of_call_err`).
-/

namespace Equiv.Whole.GlueF6FullWildNext

/-- Only block 1 (of record `k1`, size 8) has `k1.addr + 4` in its range. -/
def Only1 (m : Mem) (k1 : BlockMeta) : Prop :=
  m.meta? 1 = some k1 ∧ k1.size = 8 ∧
  ∀ b k, m.meta? b = some k → k.addr.toNat ≤ (k1.addr + 4#64).toNat →
    (k1.addr + 4#64).toNat < k.addr.toNat + k.size → b = 1

theorem exposedRes_only1 [Who] {s : St} {k1 : BlockMeta} (h : Only1 s.mem k1) {r : Option Ptr}
    {st : Option I2PStamp} {q : Ptr} (hq : s.exposedRes (k1.addr + 4#64) r st = some q) :
    q = ⟨1, 4#64, []⟩ := by
  unfold StG.exposedRes at hq
  split at hq
  · rename_i b k hbk
    split at hq
    · cases hq
      obtain ⟨bs, hbs, hh⟩ := Option.bind_eq_some_iff.1 hbk
      unfold StG.holder at hh
      split at hh
      · cases hh
      · split at hh
        · rename_i x hx
          cases hh
          have hmem : (b, k) ∈ List.filter (fun (bk : BlockId × BlockMeta) => s.holds bk.1 bk.2 == some true) bs := by
            rw [hx]; simp
          have hmem' := (List.mem_filter.1 hmem).1
          simp only [StG.blocksAt, HeapReg.recsList_mem] at hbs
          split at hbs
          · simp only [Option.map_some, Option.some.injEq] at hbs
            subst hbs
            obtain ⟨hin, hr⟩ := List.mem_filter.1 hmem'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
            obtain ⟨i, hi, he⟩ := List.mem_mapIdx.1 hin
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            have hmi : s.mem.meta? i = some s.mem.blocks.toList[i] := by
              simp [Mem.meta?]
            have hb1 := h.2.2 _ _ hmi hr.1 hr.2
            subst hb1
            rw [h.1] at hmi
            cases hmi
            simp only [Ptr.mk.injEq, and_true, true_and]
            bv_omega
          · cases hbs
        · cases hh
    · cases hq
  · cases hq

theorem loadU_oob {m : Mem} {k : BlockMeta} (hk : m.meta? 1 = some k) (hs : k.size = 8)
    (hl : k.live ≠ .freed) :
    m.loadU (.int 64) (.val ⟨1, 4#64, []⟩) 1 = .error (.ub "out-of-bounds access") := by
  have hc : m.check ⟨1, 4#64, []⟩ 8 1 .read = .error (.ub "out-of-bounds access") := by
    simp [Mem.check, hk, hs, hl]
  have ht : (Ty.int 64).storable = true := by decide
  simp [Mem.loadU, Mem.deref, bind, Except.bind, hc, ht]

open Equiv.Sim.InstrF4Mem (EvalsTo exec_load_eq') in
/-- **A `load` through any pointer whose resolution `loadU` refuses** (or that exposure makes UB):
the block step stops with an error. -/
theorem blockStep_loadR_err [Who] (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (p : Opd) (a : Nat)
    (pp : PPtr) (o : FVM.Orc) (s : St) (hA : s.accessFree = true) (hp : EvalsTo ρ p o s (.ptr pp))
    (hv : pp.unexposedIn s t.storeSize (alignOr t a) = false →
      ∃ e, s.mem.loadU t (pp.resolveIn s t.storeSize (alignOr t a)).1
        (pp.resolveIn s t.storeSize (alignOr t a)).2 = .error e) :
    ∃ e, (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.load t p a false {} none {} :: rest))).run o s =
      .ret [] (.error e, s) := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (Equiv.Sim.InstrF3.run_checkLoad_free ρ t p a o s hA)]
  dsimp only
  rw [Equiv.Sim.Instr.exec_tgt_load, exec_load_eq' ρ t p a cfg.fp, bind_assoc, hp]
  simp only [Val.asPtr, pure_bind, bind_assoc]
  cases hx : pp.unexposedIn s t.storeSize (alignOr t a) false with
  | true =>
    exact ⟨_, FVM.SemM.run_bind_error (PPtr.resolveR_run_ub pp _ _ false o s hx)⟩
  | false =>
    obtain ⟨e, he⟩ := hv hx
    refine ⟨e, ?_⟩
    rw [run_bind_ret (PPtr.resolveR_run pp _ _ false o s hx)]
    exact FVM.SemM.run_bind_error (Equiv.Sim.InstrF3.run_loadStep_error _ _ _ o s e he)

open Equiv.Whole.F6Corpus (wild_nextM)

theorem insts : wild_nextM.funcs[0].blocks[0].insts =
  [.cast .ptrtoint {} (.ptr 0) (.int 64) (.const (.global 0 0)),
   .bin .add {} 64 (.loc 0) (.const (.int 64 4#64)) none,
   .cast .inttoptr {} (.int 64) (.ptr 0) (.loc 1),
   .load (.int 64) (.loc 2) 1 false {} none {},
   .bin .lshr {} 64 (.loc 3) (.const (.int 64 32#64)) none,
   .cast .trunc {} (.int 64) (.int 32) (.loc 4)] := by rfl
theorem term : wild_nextM.funcs[0].blocks[0].term = .ret (some (.loc 5)) := by rfl


theorem only1_escape {m : Mem} {k1 : BlockMeta} (h : Only1 m k1) :
    Only1 (m.escape 1) { k1 with escaped := true } := by
  refine ⟨by simp [Mem.escape, Mem.meta?_modifyMeta_self, h.1], h.2.1, fun b k hk h1 h2 => ?_⟩
  rw [Mem.escape, Mem.meta?_modifyMeta] at hk
  split at hk
  · rename_i hb; exact hb.symm
  · exact h.2.2 b k hk h1 h2

theorem loadU_res [Who] {s : St} {k1 : BlockMeta} (hO : Only1 s.mem k1) (hl : k1.live ≠ .freed)
    (res : Option Ptr) (sole : Bool) (st : Option I2PStamp) (n al : Nat) :
    ∃ e, s.mem.loadU (.int 64) ((PPtr.noprov (k1.addr + 4#64) res sole st).resolveIn s n al).1
      ((PPtr.noprov (k1.addr + 4#64) res sole st).resolveIn s n al).2 = .error e := by
  simp only [PPtr.resolveIn, Bool.false_eq_true, ↓reduceIte]
  split
  · cases hq : StG.exposedRes s (k1.addr + 4#64) res st with
    | some q =>
      have := exposedRes_only1 hO hq
      subst this
      exact ⟨_, loadU_oob hO.1 hO.2.1 hl⟩
    | none => exact ⟨_, by simp [Mem.loadU, Mem.deref]; rfl⟩
  · exact ⟨_, by simp [Mem.loadU, Mem.deref]; rfl⟩

section
variable [Who] (call : CallTarget → M Ret) (o : Orc)
local notation "IB" => instsB {} wild_nextM call 0 wild_nextM.funcs[0] 0 (Term.ret (some (Opd.loc 5)))

theorem step_cast (ρ : Env) (op : CastOp) (fl : CastFlags) (a b : Ty) (x : Opd) (rest : List Inst)
    (s s' : St) (v : Val)
    (h : (Inst.exec ρ (.cast op fl a b x) [] {}
      ((Inst.cast op fl a b x).i2pSlice wild_nextM.funcs[0] 0) : M Val).run o s = .ret [] (.ok v, s')) :
    (blockStep (IB ρ (.cast op fl a b x :: rest))).run o s = (blockStep (IB (ρ.push v) rest)).run o s' := by
  simp only [instsB, stepI, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
  exact run_bind_ret h

theorem step_cast_err (ρ : Env) (op : CastOp) (fl : CastFlags) (a b : Ty) (x : Opd) (rest : List Inst)
    (s s' : St) (e : Outcome)
    (h : (Inst.exec ρ (.cast op fl a b x) [] {}
      ((Inst.cast op fl a b x).i2pSlice wild_nextM.funcs[0] 0) : M Val).run o s = .ret [] (.error e, s')) :
    (blockStep (IB ρ (.cast op fl a b x :: rest))).run o s = .ret [] (.error e, s') := by
  simp only [instsB, stepI, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
  exact FVM.SemM.run_bind_error h

theorem step_bin (ρ : Env) (op : IBinOp) (fl : IFlags) (w : Nat) (x y : Opd) (n) (rest : List Inst)
    (s s' : St) (v : Val)
    (h : (Inst.exec ρ (.bin op fl w x y n) [] {} : M Val).run o s = .ret [] (.ok v, s')) :
    (blockStep (IB ρ (.bin op fl w x y n :: rest))).run o s = (blockStep (IB (ρ.push v) rest)).run o s' := by
  simp only [instsB, stepI, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
  exact run_bind_ret h

end

open Equiv.Sim.InstrF4Mem (EvalsTo run_eval_global) in
theorem exec_p2i [Who] (o : Orc) (s : St) (k1 : BlockMeta) (sl : I2PSlice)
    (hg : s.addrs.globals[0]? = some ⟨1, 0, []⟩) (hO : Only1 s.mem k1) :
    (∃ e, (Inst.exec #[] (.cast .ptrtoint {} (.ptr 0) (.int 64) (.const (.global 0 0))) [] {} sl : M Val).run o s =
      .ret [] (.error e, s)) ∨
    (Inst.exec #[] (.cast .ptrtoint {} (.ptr 0) (.int 64) (.const (.global 0 0))) [] {} sl : M Val).run o s =
      .ret [] (.ok (.int 64 (.val k1.addr)), s.expose ⟨1, 0, []⟩) := by
  simp only [Inst.exec]
  rw [run_eval_global _ 0 _ o s hg]
  have hc := Equiv.Ops.PtrIntAgree.castVal_ptrtoint_val_run {} 64 ⟨1, 0, []⟩ o s
  split at hc
  · exact .inl ⟨_, FVM.SemM.run_bind_error hc⟩
  split at hc
  · exact .inl ⟨_, FVM.SemM.run_bind_error hc⟩
  split at hc
  · exact .inl ⟨_, FVM.SemM.run_bind_error hc⟩
  right
  rw [run_bind_ret hc]
  have hv : PPtr.toInt s.mem 64 (PPtr.val { blk := 1, off := 0 }) = .val k1.addr := by
    simp [PPtr.toInt, PPtr.addr?, Mem.addrOf, hO.1, PPtr.inrFree, Ptr.inrFree]
  rw [hv, Equiv.Ops.provRes_int]
  rfl

theorem exec_add [Who] (o : Orc) (s : St) (a : BitVec 64) (ρ : Env) (h0 : ρ = #[.int 64 (.val a)]) :
    (Inst.exec ρ (.bin .add {} 64 (.loc 0) (.const (.int 64 4#64)) none) [] {} : M Val).run o s =
      .ret [] (.ok (.int 64 (.val (a + 4#64))), s) := by
  subst h0
  simp [Inst.exec, Opd.eval, Const.eval, Val.binOp, IBinOp.run, IBinOp.ubDec, IBinOp.evalBits,
    IBinOp.poisonCond, IBinOp.bits, PVal.poisonIf]

theorem exec_i2p [Who] (o : Orc) (s : St) (a b : BitVec 64) (sl : I2PSlice) (ρ : Env)
    (h0 : ρ = #[.int 64 (.val a), .int 64 (.val b)]) :
    ∃ res sole, (Inst.exec ρ (.cast .inttoptr {} (.int 64) (.ptr 0) (.loc 1)) [] {} sl : M Val).run o s =
      .ret [] (.ok (.ptr (.noprov b res sole (s.i2pStamp b))), s) := by
  subst h0
  simp only [Inst.exec, Opd.eval]
  have h1 : (#[Val.int 64 (PVal.val a), Val.int 64 (PVal.val b)] : Env)[1]? = some (.int 64 (.val b)) := rfl
  simp only [h1, pure_bind]
  rw [run_bind_ret (Equiv.Whole.PtrOpI2PSimF6.castVal_inttoptr_run {} 64 _ o _)]
  obtain ⟨res, sole, hp⟩ := Equiv.Whole.PtrOpI2PSimF6.provRes_noprov_run
    #[Val.int 64 (PVal.val a), Val.int 64 (PVal.val b)] sl b (s.i2pStamp b) o s
  exact ⟨res, sole, by simpa [PVal.toPtr, PPtr.stampIn] using hp⟩

theorem body [Who] (call : CallTarget → M Ret) (o : Orc) (s : St) (k1 : BlockMeta)
    (hA : s.accessFree = true)
    (hg : s.addrs.globals[0]? = some ⟨1, 0, []⟩) (hO : Only1 s.mem k1) (hl : k1.live ≠ .freed) :
    ∃ l e s', (blockStep (instsB {} wild_nextM call 0 wild_nextM.funcs[0] 0 (.ret (some (.loc 5))) #[]
      wild_nextM.funcs[0].blocks[0].insts)).run o s = .ret l (.error e, s') := by
  rw [insts]
  rcases exec_p2i o s k1 ((Inst.cast .ptrtoint {} (.ptr 0) (.int 64) (.const (.global 0 0))).i2pSlice
      wild_nextM.funcs[0] 0) hg hO with ⟨e, he⟩ | he
  · exact ⟨_, _, _, step_cast_err call o _ _ _ _ _ _ _ _ _ _ he⟩
  rw [step_cast call o _ _ _ _ _ _ _ _ _ _ he]
  rw [step_bin call o _ _ _ _ _ _ _ _ _ _ _ (exec_add o _ k1.addr _ (by rfl))]
  obtain ⟨res, sole, hi⟩ := exec_i2p o (s.expose ⟨1, 0, []⟩) k1.addr (k1.addr + 4#64)
    ((Inst.cast .inttoptr {} (.int 64) (.ptr 0) (.loc 1)).i2pSlice wild_nextM.funcs[0] 0)
    ((#[].push (Val.int 64 (.val k1.addr))).push (Val.int 64 (.val (k1.addr + 4#64)))) rfl
  rw [step_cast call o _ _ _ _ _ _ _ _ _ _ hi]
  have hO' := only1_escape hO
  have hl' : ({ k1 with escaped := true } : BlockMeta).live ≠ .freed := hl
  have hA' : (s.expose ⟨1, 0, []⟩).accessFree = true := hA
  have hm' : (s.expose ⟨1, 0, []⟩).mem = s.mem.escape 1 := rfl
  obtain ⟨e, he⟩ := blockStep_loadR_err {} wild_nextM call 0 wild_nextM.funcs[0] 0 (.ret (some (.loc 5)))
    (((#[].push (Val.int 64 (.val k1.addr))).push (Val.int 64 (.val (k1.addr + 4#64)))).push
      (.ptr (.noprov (k1.addr + 4#64) res sole ((s.expose ⟨1, 0, []⟩).i2pStamp (k1.addr + 4#64)))))
    [.bin .lshr {} 64 (.loc 3) (.const (.int 64 32#64)) none,
     .cast .trunc {} (.int 64) (.int 32) (.loc 4)] (.int 64) (.loc 2) 1
    (.noprov (k1.addr + 4#64) res sole ((s.expose ⟨1, 0, []⟩).i2pStamp (k1.addr + 4#64))) o _ hA'
    (Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp [Opd.eval])) (fun _ =>
      loadU_res (s := s.expose ⟨1, 0, []⟩) (k1 := { k1 with escaped := true }) (hm' ▸ hO') hl' _ _ _ _ _)
  exact ⟨_, _, _, he⟩

open Equiv.Ops.MemInvInitF4

/-- Every block is alive or empty. -/
def AllAlive (m : Mem) : Prop := ∀ b k, m.meta? b = some k → k.live = .alive ∨ k.size = 0

theorem allAlive_alloc {m m' : Mem} {size align c : Nat} {kind : Kind} {u l : Bool}
    {s : AddrSpace} {r : Region} {cp : Bool} {p : Ptr} (hA : AllAlive m)
    (h : m.alloc size align kind .alive c u l s r cp = .ok (p, m')) : AllAlive m' := by
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
  intro b k hk
  rw [Mem.meta?_push] at hk
  split at hk
  · cases hk; exact .inl rfl
  · exact hA b k hk

theorem allAlive_G {m m' : Mem} {gs ps} (h : GChain m gs ps m') (hA : AllAlive m) : AllAlive m' := by
  induction h with
  | nil => exact hA
  | cons c e _ ih => unfold Mem.allocGlobal at e; exact ih (allAlive_alloc hA e)

theorem allAlive_F {m m' : Mem} (h : FChain m m') (hA : AllAlive m) : AllAlive m' := by
  induction h with
  | refl => exact hA
  | step c u l p e _ ih => unfold Mem.allocFunc at e; exact ih (allAlive_alloc hA e)

theorem allAlive_empty : AllAlive Mem.empty := by
  intro b k hk
  exact .inr (Mem.Placed.empty.null k (by
    have h0 := lt_of_meta hk
    have h1 : Mem.empty.blocks.size = 1 := rfl
    rw [h1] at h0
    have : b = 0 := Nat.lt_one_iff.mp h0
    subst this; exact hk)).2

theorem only1_of {m : Mem} (hW : m.Wf) (hA : AllAlive m) {k1 : BlockMeta} (h1 : m.meta? 1 = some k1)
    (hs : k1.size = 8) (hl : k1.live = .alive) : Only1 m k1 := by
  have hb := (hW.placed.base 1 k1 h1 (by decide)).fits
  have ht := LLVM2Lean.IR.Mem.layout_top_le
  have hadd : (k1.addr + 4#64).toNat = k1.addr.toNat + 4 := by
    rw [BitVec.toNat_add]; simp; omega
  refine ⟨h1, hs, fun b k hk hlo hhi => ?_⟩
  refine Classical.byContradiction fun hne => ?_
  rw [hadd] at hlo hhi
  rcases hA b k hk with hal | h0
  · have hd := hW.placed.disjoint b 1 k k1 hne hk h1 hal hl
    simp only [Layout.Disjoint, BlockMeta.range, Layout.Range.stop] at hd
    omega
  · omega

open Equiv.Ops.MemInvInitF4

/-- **Placement after `initModule wild_nextM`, at any oracle**: `@g4` is block 1 (8 bytes, alive),
and no other block covers `@g4 + 4` (`Only1`). -/
theorem init_only1 (o : Orc) (s₁ : St) {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule wild_nextM : M Unit)).run o St.init = .ret l (.ok (), s₁)) :
    s₁.addrs.globals[0]? = some ⟨1, 0, []⟩ ∧ ∃ k1, Only1 s₁.mem k1 ∧ k1.live ≠ .freed := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ :=
    initModule_run_inv (Equiv.Ops.MemInvInitF4.heval_of Equiv.Whole.F6Mutations.modF4_wn) hrun
  have hW := (Equiv.Ops.noHeap_initModule_run (w := Who.main) wild_nextM hrun).1
  obtain ⟨hlen, hsz, -, hi⟩ := hG.blocks
  obtain ⟨hp, x, hp0, hk⟩ := hi 0 (by decide)
  have h0 : St.init.mem.blocks.size = 1 := rfl
  have hA : AllAlive s₁.mem := by
    intro b k hk
    letI : Who := Who.main
    rw [hI.meta?] at hk
    exact allAlive_F hF (allAlive_G hG allAlive_empty) b k hk
  refine ⟨?_, ?_⟩
  · rw [← Array.getElem?_toList, hps]
    rw [List.getElem?_eq_getElem hp, hp0, h0]
  · have hk1 : s₁.mem.meta? 1 = mG.meta? (St.init.mem.blocks.size + 0) := by
      letI : Who := Who.main
      rw [hI.meta?, hF.meta?_old.2 _ (by rw [hsz, h0]; decide), h0]
    rw [hk] at hk1
    exact ⟨_, only1_of hW hA hk1 (by rfl) rfl, fun h => by cases h⟩

open Equiv.Sim.L Equiv.Sim.InstrF4Mem

set_option maxHeartbeats 4000000 in
theorem call (o : Orc) (s₁ : St) (hrun : (letI : Who := Who.main; (IR.initModule wild_nextM : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    ∃ l e s₂, (haveI : Who := Who.main; (Module.call {} wild_nextM ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (Equiv.Ops.MemInvInitF4.heval_of Equiv.Whole.F6Mutations.modF4_wn) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (Equiv.Ops.MemInvInitF4.heval_of Equiv.Whole.F6Mutations.modF4_wn) hrun
  obtain ⟨hg, k1, hO, hl⟩ := init_only1 o s₁ hrun
  rw [run_call_fn (fn := wild_nextM.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 wild_nextM.funcs[0] s₁ (by decide +kernel) hA
  have hO' : Only1 (enterSt {} 0 (wild_nextM.funcs[0].attrs.meet {}) s₁).mem k1 := by
    refine ⟨?_, hO.2.1, fun b k hk => hO.2.2 b k ?_⟩
    · rw [Equiv.Whole.UBFreeF4Converse4.meta?_enterSt]; exact hO.1
    · rw [Equiv.Whole.UBFreeF4Converse4.meta?_enterSt] at hk; exact hk
  generalize hs : enterSt {} 0 (wild_nextM.funcs[0].attrs.meet {}) s₁ = s at hAs hO'
  have hg' : s.addrs.globals[0]? = some ⟨1, 0, []⟩ := by rw [← hs]; exact hg
  obtain ⟨l, e, s', h⟩ := body (Module.call {} wild_nextM) o s k1 hAs hg' hO' hl
  have hfin : (runBM (fnBody {} wild_nextM (Module.call {} wild_nextM) 0 wild_nextM.funcs[0]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    refine runBM_error (b := wild_nextM.funcs[0].blocks[0]) rfl ?_
    rw [← h]; rfl
  exact ⟨_, _, _, hfin⟩

/-- **`LErrAll`**: LLVM2Lean's run of `wild_next.ll` ends in an error at every oracle. -/
theorem lErrAll : LErrAll := by
  intro o
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4
    Equiv.Whole.F6Mutations.modF4_wn
    (by rw [Equiv.Whole.F6Corpus.lower_wild_next]; decide +kernel)
    (by rw [Equiv.Whole.F6Corpus.lower_wild_next]; decide +kernel) o
  obtain ⟨l, e, s₂, hc⟩ := call o s₁ hi
  exact ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc)⟩


section Witness
open Equiv.Corr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Full Equiv.Whole.GlueF6FullExamples
open Equiv.Whole.F6Corpus (wild_nextP)

/-- **Witness for `RunHypF6`, clause `NoWildAccess`** (`wild_next.ll`), unconditional: every
other premise of `equiv_F6F_stmt` holds, `RunHypF6` fails (clause 3), and so does the conclusion
(Vellvm's `ret 7` against LLVM2Lean's error at every oracle, `lErrAll`). Of `RunHypF6`'s other
clauses, none is established here. -/
theorem noWildAccess_witness (ι : Equiv.Bridge.PtrMap) :
    Equiv.Fragment.InF6 wild_nextP ∧ CorrP wild_nextP wild_nextM ∧
      FileOk "wild_next.ll" ∧ GlueF3.ArgcFileOk wild_nextM "wild_next.ll" ∧
      ¬ NoWildAccess wild_nextP ∧ ¬ RunHypF6 wild_nextP ∧
      ¬ ConclF6F ι wild_nextP wild_nextM "wild_next.ll" :=
  noWildAccess_witness_of lErrAll ι

end Witness

end Equiv.Whole.GlueF6FullWildNext
