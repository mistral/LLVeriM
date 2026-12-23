import Equiv.Whole.ArgvStrAvoidOpsCases
import Equiv.Whole.ArgvStrAvoidStore
import Equiv.Whole.UBFreeOracleIndepAAuxGlobFnStepOps
import Equiv.Sim.MemEscapeF6

/-!
# The `argv` lock's operation arm at `gep`, `ptrtoint`, `inttoptr`

Three of the four `OpRunOn` classes of `opRunOff_of_split` (`ArgvStrAvoidOpsCases`):

* `opRunOn_gep : OpRunOn IsGep`: the base is `OpdOff`, so `PPtrOff`; `gep` keeps the table and the
  memory (`keeps_gep_off`, the A route's `keeps_gep` with `PPtrOff`) and keeps the base's block or
  returns poison or an address without provenance whose recorded block is the base's.
* `opRunOn_ptrtoint : OpRunOn (IsCast .ptrtoint)`: the result is an integer (or a vector of them);
  the memory changes only by `Mem.escape` of the operand's block, which is off the `argv` blocks
  (`oRun_exposeR`), so their records and every byte are kept (`OKeep`).
* `opRunOn_inttoptr : OpRunOn (IsCast .inttoptr)`: the memory is not written. The conversion gives a
  pointer without provenance and no resolved block (`keeps_castVal_inttoptr`); `provRes` resolves it
  to one of the slice's contributors (`keeps_provRes_off`). By `i2pSliceOf_ctr` each contributor is
  a constant, whose address is in the table (`StrAddrs`, `ctrOff_const`), or the pointer operand of
  a `ptrtoint` of the function, which is not `argv`'s level (`hall`), so its register's value is
  off the `argv` blocks (`ctrOff_loc`).
* `opCase : OpCase`: `opCase_of_cast` at the three.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAAux.GlobOps (gkeeps_toIntR gkeeps_asInt gkeeps_asIntLanes)
open Equiv.Ops.AddrsKeep (akeeps_access akeeps_toIntR akeeps_exposeR akeeps_asInt
  akeeps_asIntLanes)

section
variable [Who] {a : Addrs} {mm : Mem}

theorem keeps_gep_off {A : List BlockId} (fl : GepFlags) (t : Ty) {p : PPtr} (hp : PPtrOff A p)
    (idxs : List ((w : Nat) × PVal w)) (as : AddrSpace) :
    Keeps a mm (PPtrOff A) (gep fl t p idxs as : M PPtr) := by
  have hF : ∀ b, Keeps a mm (fun _ => True)
      (LHeap.access ‹Who› (CReq.fixedOf b) : M _) := fun b =>
    Keeps.ofFixes (akeeps_access _) (mkeeps_fixedOf b)
  unfold gep
  split
  case h_2 => exact Keeps.pure' trivial
  dsimp only
  split
  · exact Keeps.pure' trivial
  split
  · exact Keeps.pure' trivial
  refine Keeps.bind' (keeps_gepTerms _ _) fun ts _ => ?_
  refine Keeps.bind' (keeps_gepTerms _ _) fun us _ => ?_
  split
  · exact Keeps.pure' trivial
  rcases p with q | ⟨a, r, sole, st⟩ | _
  rotate_right
  · exact Keeps.pure' trivial
  all_goals dsimp only
  all_goals
    repeat' first
      | exact Keeps.pure' trivial
      | exact Keeps.pure' (show PPtrOff A (.val { q with off := _ }) from hp)
      | exact Keeps.pure' (show PPtrOff A (.noprov _ _ _ st) from hp)
      | exact Keeps.throw' _
      | refine Keeps.bind' (Keeps.throw' _) fun _ _ => ?_
      | refine Keeps.bind' (keeps_blockSize _) fun _ _ => ?_
      | refine Keeps.bind' (keeps_blockAddr _) fun _ _ => ?_
      | refine Keeps.bind' (hF _) fun _ _ => ?_
      | split

omit [Who] in
theorem keeps_asPtr_off {A : List BlockId} {v : Val} (hv : ValOff A v) :
    Keeps a mm (PPtrOff A) (v.asPtr : M PPtr) := by
  cases hv with
  | ptr p hp => exact Keeps.pure' hp
  | _ => exact Keeps.throw' _

omit [Who] in
theorem keeps_asInt_true (w : Nat) (v : Val) :
    Keeps a mm (fun _ => True) (Val.asInt w v : M (PVal w)) := by
  unfold Val.asInt; split
  · split
    · exact Keeps.pure' trivial
    · exact Keeps.throw' _
  · exact Keeps.throw' _
variable {sb : BlockId}

theorem oRun_exposeR {q : Ptr} (hq : q.blk ∉ argvBlks sb) :
    ORun sb a mm (fun _ => True) (exposeR q : M Unit) := by
  intro o s l r s₁ ha hm hx
  have e := (akeeps_exposeR q).run hx
  rw [exposeR_mem, IR.run_modify] at hx
  cases hx
  refine ⟨e.trans ha, ⟨fun b hb => ?_, fun b o => .inl ?_⟩, fun _ _ => trivial⟩
  · rw [St.mem_expose, Equiv.Sim.MemEscapeF6.meta?_escape, hm]
    have : q.blk ≠ b := fun h => hq (h ▸ hb)
    cases mm.meta? b <;> simp [this]
  · rw [St.mem_expose, Equiv.Sim.MemEscapeF6.byteAt_escape, hm]

omit [Who] in
theorem ORun.forIn_unit {α : Type} {f : α → PUnit → M (ForInStep PUnit)} :
    ∀ (ps : List α) {mm : Mem},
      (∀ p ∈ ps, ∀ mm, ORun sb a mm (fun _ => True) (f p ⟨⟩)) →
      ORun sb a mm (fun _ => True) (forIn ps ⟨⟩ f)
  | [], _, _ => ORun.pure' trivial
  | p :: ps, mm, h => by
    rw [List.forIn_cons]
    refine ORun.bind' (h p List.mem_cons_self mm) fun st mm₁ _ _ => ?_
    rcases st with ⟨⟩ | ⟨⟩
    · exact ORun.pure' trivial
    · exact ORun.forIn_unit ps fun q hq => h q (List.mem_cons_of_mem _ hq)

omit [Who] in
theorem keeps_asVec_off {A : List BlockId} {v : Val} (hv : ValOff A v) :
    Keeps a mm (fun vs => ∀ x ∈ vs, ValOff A x) (v.asVec : M (List Val)) := by
  cases hv with
  | vec vs h => exact Keeps.pure' h
  | _ => exact Keeps.throw' _

theorem oRun_castVal_ptrtoint (fl : CastFlags) (src dst : Ty) {v : Val}
    (hv : ValOff (argvBlks sb) v) :
    ORun sb a mm (ValOff (argvBlks sb)) (castVal .ptrtoint fl src dst v : M Val) := by
  have hF : ∀ (mm : Mem) b, Keeps a mm (fun _ => True)
      (LHeap.access ‹Who› (CReq.fixedOf b) : M _) := fun _ b =>
    Keeps.ofFixes (akeeps_access _) (mkeeps_fixedOf b)
  unfold castVal
  dsimp only
  split
  · refine ORun.keeps_bind' (keeps_asVec_off hv) fun vs hvs => ?_
    refine ORun.keeps_bind' (Keeps.mapM' (fun x hx => keeps_asPtr_off hx) vs hvs) fun ps hps => ?_
    refine ORun.bind' (Q := fun _ => True) (ORun.forIn_unit ps fun p hp mm => ?_)
      fun _ mm₁ _ _ => ?_
    · refine ORun.bind' (Q := fun _ => True) ?_ fun _ _ _ _ => ORun.pure' trivial
      have hp := hps p hp
      rcases p with q | ⟨_, _, _, _⟩ | _
      all_goals dsimp only
      all_goals
        repeat' first
          | exact ORun.throw' _
          | exact ORun.pure' trivial
          | exact oRun_exposeR hp
          | refine ORun.keeps_bind' (hF _ _) fun _ _ => ?_
          | refine ORun.bind' (ORun.throw' _) fun _ _ _ _ => ?_
          | refine ORun.get_bind' fun _ _ _ => ?_
          | split
    · exact ORun.ofKeeps (Keeps.bind' (Keeps.mapM' (Pa := fun _ => True) (Pb := fun _ => True)
        (fun _ _ => Keeps.ofFixes (akeeps_toIntR _ _)
          (gkeeps_toIntR _ _)) _ fun _ _ => trivial)
        fun ws _ => Keeps.pure' (.vec _ fun x hx => by
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; exact .int _ _))
  · refine ORun.keeps_bind' (keeps_asPtr_off hv) fun p hp => ?_
    refine ORun.bind' (Q := fun _ => True) ?_ fun _ mm₁ _ _ => ?_
    · rcases p with q | ⟨_, _, _, _⟩ | _
      all_goals dsimp only
      all_goals
        repeat' first
          | exact ORun.throw' _
          | exact ORun.pure' trivial
          | exact oRun_exposeR hp
          | refine ORun.keeps_bind' (hF _ _) fun _ _ => ?_
          | refine ORun.bind' (ORun.throw' _) fun _ _ _ _ => ?_
          | refine ORun.get_bind' fun _ _ _ => ?_
          | split
    · exact ORun.ofKeeps (Keeps.bind'
        (Keeps.ofFixes (akeeps_toIntR _ _) (gkeeps_toIntR _ _))
        fun _ _ => Keeps.pure' (.int _ _))
  · exact ORun.throw' _

end

theorem opRunOn_gep : OpRunOn IsGep := by
  intro m g fn l sb a mm ρ i hC hfn h1 hA hrel hcs hnc hna hnl hns hops hall hρ
  obtain ⟨fl, t, b, is, as, rfl⟩ := hC
  letI : Who := Who.main
  simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_assoc]
  have hO : ∀ p ∈ (Inst.gep fl t b is as).opdTys, Keeps a mm (ValOff (argvBlks sb))
      (Opd.eval ρ p.1 : M Val) := fun p hp =>
    keeps_opdEval_off h1 hA (hops p hp)
  refine ORun.ofKeeps ?_
  refine Keeps.bind' (hO _ List.mem_cons_self) fun v hv =>
    Keeps.bind' (keeps_asPtr_off hv) fun q hq => ?_
  refine Keeps.bind' (Keeps.mapM' (Pa := fun x : Nat × Opd => x ∈ is)
    (Pb := fun _ => True) (fun x hx => Keeps.bind' (hO (x.2, .int x.1) ?_) fun w _ =>
      Keeps.bind' (keeps_asInt_true _ _) fun _ _ => Keeps.pure' trivial) is
    (fun _ h => h)) fun xs _ => ?_
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · exact Keeps.bind' (keeps_gep_off fl t hq xs as) fun r hr => Keeps.pure' (.ptr _ hr)

theorem opRunOn_ptrtoint : OpRunOn (IsCast .ptrtoint) := by
  intro m g fn l sb a mm ρ i hC hfn h1 hA hrel hcs hnc hna hnl hns hops hall hρ
  obtain ⟨fl, src, dst, x, rfl⟩ := hC
  letI : Who := Who.main
  simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_assoc, Inst.i2pSlice, i2pSliceCast]
  refine ORun.keeps_bind' (keeps_opdEval_off h1 hA (hops _ List.mem_cons_self)) fun v hv => ?_
  refine ORun.bind' (oRun_castVal_ptrtoint fl src dst hv) fun w _ _ hw => ?_
  exact ORun.bind' (Q := ValOff (argvBlks sb)) (ORun.pure' hw) fun _ _ _ h => ORun.pure' h

/-! ## `inttoptr` -/

/-- A constant's slice contributes constants only. -/
theorem const_i2pSlice_ctr : ∀ (c : Const), ∀ o ∈ c.i2pSlice.ctr, ∃ c', o = .const c' := by
  intro c
  induction c using Const.i2pSlice.induct with
  | case1 => simp [Const.i2pSlice]
  | case2 op fl w a b iha ihb =>
    intro o ho
    simp only [Const.i2pSlice, I2PSlice.join, List.mem_append] at ho
    exact ho.elim (iha o) (ihb o)
  | case3 => intro o ho; simp [Const.i2pSlice] at ho; exact ⟨_, ho⟩
  | case4 _ _ _ _ ih | case5 _ _ _ _ ih | case6 _ _ _ _ ih | case7 _ _ _ _ ih =>
    intro o ho; simp only [Const.i2pSlice] at ho; exact ih o ho
  | case8 t h1 h2 h3 h4 h5 h6 h7 =>
    intro o ho
    unfold Const.i2pSlice at ho
    split at ho
    all_goals first
      | (simp [I2PSlice.stop] at ho; done)
      | exact (h1 _ _ rfl).elim
      | exact (h2 _ _ _ _ _ rfl).elim
      | exact (h3 _ _ _ _ rfl).elim
      | exact (h4 _ _ _ _ rfl).elim
      | exact (h5 _ _ _ _ rfl).elim
      | exact (h6 _ _ _ _ rfl).elim
      | exact (h7 _ _ _ _ rfl).elim

/-- `Func.defAt` finds an instruction of the function. -/
theorem defAt_mem (fn : Func) : ∀ (fuel : Nat) (l : Label) (lvl : Nat) (i : Inst),
    fn.defAt fuel l lvl = some i →
      ∃ (l' : Label) (b : Block) (pc : Nat), fn.blocks[l']? = some b ∧ b.insts[pc]? = some i
  | 0, _, _, _, h => by simp [Func.defAt] at h
  | fuel + 1, l, lvl, i, h => by
    unfold Func.defAt at h
    split at h
    · cases h
    rename_i b hb
    split at h
    · split at h
      · exact defAt_mem fn fuel _ _ _ h
      · cases h
    · split at h
      · cases h
      · exact ⟨l, b, _, hb, h⟩

/-- **Every contributor of an `inttoptr` slice** is a constant, or the pointer operand of a
`ptrtoint` of the function. -/
theorem i2pSliceOf_ctr (fn : Func) (l : Label) (fuel : Nat) (os : List Opd) :
    ∀ o ∈ (fn.i2pSliceOf l fuel os).ctr, (∃ c, o = .const c) ∨
      ∃ (l' : Label) (b : Block) (pc : Nat) (fl : CastFlags) (as : AddrSpace) (w : Nat),
        fn.blocks[l']? = some b ∧
        b.insts[pc]? = some (.cast .ptrtoint fl (.ptr as) (.int w) o) := by
  induction fuel, os using Func.i2pSliceOf.induct fn l with
  | case1 => simp [Func.i2pSliceOf]
  | case2 => simp [Func.i2pSliceOf, I2PSlice.stop]
  | case3 fuel c os ih =>
    intro o ho
    simp only [Func.i2pSliceOf, I2PSlice.join, List.mem_append] at ho
    exact ho.elim (fun h => .inl (const_i2pSlice_ctr c o h)) (ih o)
  | case4 fuel v os op fl w a b h ih =>
    intro o ho; simp only [Func.i2pSliceOf, h] at ho; exact ih o ho
  | case5 fuel v os fl as w p h ih =>
    intro o ho
    simp only [Func.i2pSliceOf, h, I2PSlice.join, List.mem_append, List.mem_singleton] at ho
    rcases ho with rfl | ho
    · obtain ⟨l', b, pc, hb, hi⟩ := defAt_mem fn _ _ _ _ h
      exact .inr ⟨l', b, pc, fl, as, w, hb, hi⟩
    · exact ih o ho
  | case6 fuel v os fl w w' a h ih | case7 fuel v os fl w w' a h ih
  | case8 fuel v os fl w w' a h ih | case9 fuel v os fl w w' a h ih =>
    intro o ho; simp only [Func.i2pSliceOf, h] at ho; exact ih o ho
  | case10 fuel v os w a h ih =>
    intro o ho; simp only [Func.i2pSliceOf, h] at ho; exact ih o ho
  | case11 fuel v os h1 h2 h3 h4 h5 h6 h7 ih =>
    intro o ho
    simp only [Func.i2pSliceOf, I2PSlice.join, I2PSlice.stop, List.nil_append] at ho
    exact ih o ho

/-- A stamped integer's pointer is off `A`. -/
theorem pPtrOff_stampIn {A : List BlockId} {w : Nat} (x : PVal w) (s : St) :
    PPtrOff A (x.toPtr.stampIn s) := by
  cases x <;> simp [PVal.toPtr, PPtr.stampIn, PPtrOff]

/-- `provPick` picks among `ks`' pointers, all off `A`. -/
theorem pPtrOff_provPick {A : List BlockId} (a : BitVec 64) (whole : Bool)
    (cs : List (Option Ptr × Bool)) (ks : List (Ptr × Option Fixed)) (st : Option I2PStamp)
    (hk : ∀ p ∈ ks, p.1.blk ∉ A) : PPtrOff A (provPick a whole cs ks st) := by
  simp only [provPick]
  have hh : ∀ q ∈ ks.filterMap (fun x => match x with
      | (q, k?) => match k? with
        | some k => if (q.blk != 0 && decide (k.addr.toNat ≤ a.toNat) &&
            decide (a.toNat ≤ k.addr.toNat + k.size)) = true then some q else none
        | none => none), q.blk ∉ A := by
    intro q hq
    obtain ⟨⟨q', k?⟩, hm, he⟩ := List.mem_filterMap.mp hq
    refine fun h => hk _ hm ?_
    rcases k? with _ | k
    · cases he
    · dsimp only at he
      split at he
      · cases he; exact h
      · cases he
  revert hh
  generalize List.filterMap _ ks = holds
  intro hh
  cases holds with
  | nil => simp [PPtrOff]
  | cons q qs =>
    dsimp only
    split
    · intro r hr; cases hr; exact hh q List.mem_cons_self
    · simp [PPtrOff]

/-- The contributor `ctrIn a ρ o` records, if any, a pointer off `A`. -/
def CtrOff (A : List BlockId) (a : Addrs) (ρ : Env) (o : Opd) : Prop :=
  ∀ q, (ctrIn a ρ o).1 = some q → q.blk ∉ A

section
variable [Who] {a : Addrs} {mm : Mem}

omit [Who] in
/-- A stamped integer is a pointer off `A` (its `res` is `none`). -/
theorem keeps_stampR_off {A : List BlockId} {w : Nat} (x : PVal w) :
    Keeps a mm (PPtrOff A) (x.toPtr.stampR : M PPtr) := by
  unfold PPtr.stampR
  exact Keeps.get_bind' fun s _ _ => Keeps.pure' (pPtrOff_stampIn x s)

/-- `inttoptr`'s conversion yields values off `A`, at any types. -/
theorem keeps_castVal_inttoptr {A : List BlockId} (fl : CastFlags) (src dst : Ty) (v : Val) :
    Keeps a mm (ValOff A) (castVal .inttoptr fl src dst v : M Val) := by
  unfold castVal
  dsimp only
  split
  · refine Keeps.bind' (Keeps.ofFixes (akeeps_asIntLanes _ _) (gkeeps_asIntLanes _ _))
      fun xs _ => ?_
    refine Keeps.bind' (Keeps.mapM' (Pa := fun _ => True) (Pb := PPtrOff A)
      (fun x _ => keeps_stampR_off (A := A) x) xs
      fun _ _ => trivial) fun ps hps => Keeps.pure' (.vec _ fun y hy => ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact .ptr _ (hps p hp)
  · exact Keeps.bind' (Keeps.ofFixes (akeeps_asInt _ _) (gkeeps_asInt _ _)) fun x _ =>
      Keeps.bind' (keeps_stampR_off (A := A) x) fun p hp => Keeps.pure' (.ptr _ hp)
  · exact Keeps.throw' _

/-- **`provRes` keeps `ValOff A`** when every contributor of the slice is off `A`. -/
theorem keeps_provRes_off {A : List BlockId} {ρ : Env} {sl : I2PSlice} {v : Val}
    (hv : ValOff A v) (hc : ∀ o ∈ sl.ctr, CtrOff A a ρ o) :
    Keeps a mm (ValOff A) (provRes ρ sl v : M Val) := by
  unfold provRes
  split
  · exact Keeps.pure' hv
  · rename_i o os _ _ _ hctr
    refine Keeps.bind' Keeps.getAddrs' fun as has => ?_
    subst has
    refine Keeps.bind' (Keeps.mapM' (Pa := fun _ => True) (Pb := fun _ => True)
      (fun q _ => Keeps.ofFixes (akeeps_access _) (mkeeps_fixedOf q.blk)) _ fun _ _ => trivial)
      fun ks _ => Keeps.pure' (.ptr _ (pPtrOff_provPick _ _ _ _ _ fun p hp => ?_))
    have h1 := (List.of_mem_zip hp).1
    obtain ⟨c, hcm, hce⟩ := List.mem_filterMap.mp h1
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hcm
    exact hc o' (hctr ▸ ho') _ hce
  · exact Keeps.pure' hv
end

/-- A value off `A` contributes a pointer off `A`, if any. -/
theorem ctrOf_off {A : List BlockId} {v : Val} (hv : ValOff A v) :
    ∀ q, (ctrOf v).1 = some q → q.blk ∉ A := by
  intro q hq
  cases hv with
  | ptr p hp =>
    rcases p with r | ⟨_, r, _, _⟩ | _
    · simp only [ctrOf, Option.some.injEq] at hq; subst hq; exact hp
    · exact hp q hq
    · simp [ctrOf] at hq
  | _ => simp [ctrOf] at hq

/-- A constant contributor is a global's, function's or declaration's address (F6). -/
theorem ctrOff_const {sb : BlockId} {a : Addrs} (ha : StrAddrs sb a) (ρ : Env) (c : Const) :
    CtrOff (argvBlks sb) a ρ (.const c) := by
  intro q hq
  rcases c with _ | _ | ⟨g, _⟩ | f | d <;> simp only [ctrIn] at hq
  all_goals first
    | exact ha.1 q (Array.mem_of_getElem? hq)
    | exact ha.2.1 q (Array.mem_of_getElem? hq)
    | exact ha.2.2.1 q (Array.mem_of_getElem? hq)
    | simp at hq

/-- A local contributor whose value is off `A`. -/
theorem ctrOff_loc {A : List BlockId} {a : Addrs} {ρ : Env} {lvl : Nat}
    (h : ∀ v, ρ[lvl]? = some v → ValOff A v) : CtrOff A a ρ (.loc lvl) := by
  intro q hq
  simp only [ctrIn] at hq
  cases hv : ρ[lvl]? with
  | none => simp [hv] at hq
  | some v =>
    simp only [hv, Option.map_some, Option.getD_some] at hq
    exact ctrOf_off (h v hv) q hq

/-- **The `inttoptr` arm**: the result's resolved contributor is a constant's address or a
`ptrtoint` operand's pointer, which is not `argv` (`hall`), so off the `argv` blocks; the memory is
not written. -/
theorem opRunOn_inttoptr : OpRunOn (IsCast .inttoptr) := by
  intro m g fn l sb a mm ρ i hC hfn h1 hA hrel hcs hnc hna hnl hns hops hall hρ
  obtain ⟨fl, src, dst, x, rfl⟩ := hC
  letI : Who := Who.main
  simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_assoc, Inst.i2pSlice, i2pSliceCast]
  have hc : ∀ o ∈ (fn.i2pSliceOf l i2pFuel [x]).ctr, CtrOff (argvBlks sb) a ρ o := by
    intro o ho
    rcases i2pSliceOf_ctr fn l i2pFuel [x] o ho with
      ⟨c, rfl⟩ | ⟨l', b, pc, fl', as, w, hb, hi⟩
    · exact ctrOff_const hA ρ c
    rcases o with lvl | c
    · refine ctrOff_loc fun v hv => ?_
      rcases hρ lvl v hv with h | ⟨hl, _⟩
      · exact h
      · have := hall l' b pc _ hb hi lvl hl
        simp [Corr.instUsesLoc, Inst.opdTys, Corr.opdIsLoc] at this
    · exact ctrOff_const hA ρ c
  refine ORun.ofKeeps ?_
  refine Keeps.bind' (keeps_opdEval_off h1 hA (hops _ List.mem_cons_self)) fun v _ => ?_
  refine Keeps.bind' (keeps_castVal_inttoptr (A := argvBlks sb) fl src dst v) fun w hw => ?_
  simp only [bind_pure]
  exact keeps_provRes_off hw hc

/-- **The operation arm**: `OpCase`, from `opCase_of_cast` and the three arms here. -/
theorem opCase : OpCase := opCase_of_cast opRunOn_gep opRunOn_ptrtoint opRunOn_inttoptr

end Equiv.Whole.ArgvStrEq
