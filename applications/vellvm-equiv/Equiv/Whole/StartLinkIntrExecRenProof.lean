import Equiv.Whole.StartLinkIntrExecRen
import Equiv.Whole.ArgvStrStepMemIntrExec

/-!
# `intrExecRen`: `Intrinsic.exec` of `memcpy`/`memmove`/`memset` under the renaming, proved

Proves
`StartLinkIntrExecRen.intrExecRen_stmt` with no new premise.

* The length and the `memset` value are integers, which `renVal` keeps (`asInt_ren`), so the
  linked run reads them as the unlinked one does (`exec_ren_n`, `exec_ren_v`).
* A non-pointer destination or source fails with the same `illFormed` outcome on both sides, the
  state kept (`exec_dnp`, `exec_snp`; `renVal` keeps the constructor, `renVal_ne_ptr`); a bad
  signature, length or value likewise (`copy_sigErr`, `copy_lenErr2`, `memset_err2`).
* Otherwise both runs are `memsetOut` of the memory step (`copyExec_run_pp`, `memsetExec_run_poison`,
  `memsetExec_run'`; `TopNP` excludes `.noprov`, `renPPtr` keeps `.val`/`.poison`), and the pair
  lemmas `MemRen.memcpy_pair`/`memmove_pair`/`memset_pair` relate the two memory steps.
  `rrAt_memsetOut` turns that into `RRAt` with `StRen.setMem` (`zDrop_sub`).
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkIntrExecRen
open Equiv.Whole.StartLinkRelCtlStep (TopNP)
open Equiv.Ops (memsetOut)
set_option autoImplicit false

section
variable {m : Type → Type} [Monad m] [MonadExceptOf Outcome m]

/-- Reading an integer reads the renamed value alike (`renVal` keeps integers). -/
theorem asInt_ren (r : BlockId → BlockId) (w : Nat) (v : Val) :
    (Val.asInt (m := m) w (renVal r v)) = Val.asInt w v := by
  cases v <;> simp [renVal_int, renVal_ptr, renVal_byte, renVal_vec, renVal_agg, renVal_unit,
    Val.asInt]
end

theorem renVal_ne_ptr (r : BlockId → BlockId) {v : Val} (h : ∀ p, v ≠ .ptr p) :
    ∀ p, renVal r v ≠ .ptr p := by
  intro p hp
  cases v with
  | ptr q => exact h q rfl
  | _ => simp at hp

theorem renPPtr_cases (r : BlockId → BlockId) {p : PPtr} (h : p = .poison ∨ ∃ x, p = .val x) :
    renPPtr r p = .poison ∨ ∃ x, renPPtr r p = .val x := by
  rcases h with rfl | ⟨x, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

theorem pNotDead_poison (m : Mem) : PNotDead m .poison := fun _ h => by cases h

theorem exRel_mono {ε α β : Type} {P Q : α → β → Prop} {a : Except ε α} {b : Except ε β}
    (h : ExRel P a b) (hw : ∀ x y, P x y → Q x y) : ExRel Q a b := by
  cases a <;> cases b <;> simp only [ExRel] at h ⊢
  all_goals first | exact h | exact hw _ _ h

section K
variable {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- Two runs failing with the same outcome, the states kept. -/
theorem rrAt_err {x y : M Val} {e : Outcome} {Z : List (BlockId × Nat)} {sU sL : St}
    (hx : x.run oU sU = .ret [] (.error e, sU)) (hy : y.run oL sL = .ret [] (.error e, sL))
    (hst : StRen c k δ Z startFn sU sL) :
    RRAt SInv.top c k δ startFn oU oL (fun v v' => v = .unit ∧ v' = .unit) x y Z sU sL := by
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [hx] at h; cases h
    exact ⟨Z, _, _, hy, rfl, hst, trivial⟩
  · rw [hx] at h; cases h

/-- **Two `memsetOut` runs** of memory steps related with a smaller exception list. -/
theorem rrAt_memsetOut {x y : M Val} {rU rL : Except Outcome Mem} {Z : List (BlockId × Nat)}
    {sU sL : St}
    (hx : x.run oU sU = memsetOut sU (rU.map ((), ·)))
    (hy : y.run oL sL = memsetOut sL (rL.map ((), ·)))
    (hst : StRen c k δ Z startFn sU sL)
    (hw : ExRel (fun mU mL => ∃ Z', (∀ x ∈ Z', x ∈ Z) ∧ MemRen c.ren δ c.extra Z' mU mL) rU rL) :
    RRAt SInv.top c k δ startFn oU oL (fun v v' => v = .unit ∧ v' = .unit) x y Z sU sL := by
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [hx] at h
    cases rU with
    | error e =>
      cases rL with
      | ok _ => exact hw.elim
      | error e' =>
        cases h
        exact ⟨Z, _, _, hy, hw, hst, trivial⟩
    | ok mU =>
      cases rL with
      | error _ => exact hw.elim
      | ok mL =>
        cases h
        obtain ⟨Z', hZ, hm⟩ := hw
        exact ⟨Z', _, _, hy, ⟨rfl, rfl⟩, hst.setMem hm hZ, trivial⟩
  · rw [hx] at h
    cases rU <;> cases h

/-- A pair lemma's conclusion, in `rrAt_memsetOut`'s form. -/
theorem pair_conv {Z : List (BlockId × Nat)} {sU sL : St} (hst : StRen c k δ Z startFn sU sL)
    {p : PPtr} {len : Nat} {rU rL : Except Outcome Mem}
    (h : ExRel (fun mU' mL' => (len = 0 ∧ mU' = sU.mem ∧ mL' = sL.mem) ∨ ∃ q, p = .val q ∧
        MemRen c.ren δ c.extra (zDrop Z q.blk q.off.toNat len) mU' mL') rU rL) :
    ExRel (fun mU mL => ∃ Z', (∀ x ∈ Z', x ∈ Z) ∧ MemRen c.ren δ c.extra Z' mU mL) rU rL :=
  exRel_mono h fun _ _ hp => by
    rcases hp with ⟨-, rfl, rfl⟩ | ⟨q, -, hm⟩
    · exact ⟨Z, fun _ hx => hx, hst.mem⟩
    · exact ⟨_, fun _ hx => zDrop_sub hx, hm⟩

variable [Who]

theorem exec_ren_n (r : BlockId → BlockId) (i : Intrinsic)
    (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset) (fty : FnTy) (cfg : SemCfg) (d s n vol : Val) :
    (Intrinsic.exec i [d, s, renVal r n, vol] fty cfg : M Val) =
      Intrinsic.exec i [d, s, n, vol] fty cfg := by
  rcases hi with rfl | rfl | rfl <;> simp only [Intrinsic.exec, memLen, asInt_ren]

theorem exec_ren_v (r : BlockId → BlockId) (fty : FnTy) (cfg : SemCfg) (d v n vol : Val) :
    (Intrinsic.exec .memset [d, renVal r v, n, vol] fty cfg : M Val) =
      Intrinsic.exec .memset [d, v, n, vol] fty cfg := by
  simp only [Intrinsic.exec, asInt_ren]

theorem exec_dnp (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset)
    (fty : FnTy) (cfg : SemCfg) (d s n vol : Val) (hd : ∀ p, d ≠ .ptr p) (o : Orc) (st : St) :
    (Intrinsic.exec i [d, s, n, vol] fty cfg : M Val).run o st =
      .ret [] (.error (.illFormed "ptr: not a pointer"), st) := by
  cases d with
  | ptr p => exact absurd rfl (hd p)
  | _ => rcases hi with rfl | rfl | rfl <;> rfl

theorem exec_snp (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove)
    (fty : FnTy) (cfg : SemCfg) (p : PPtr) (s n vol : Val) (hs : ∀ p, s ≠ .ptr p) (o : Orc)
    (st : St) :
    (Intrinsic.exec i [.ptr p, s, n, vol] fty cfg : M Val).run o st =
      .ret [] (.error (.illFormed "ptr: not a pointer"), st) := by
  cases s with
  | ptr p => exact absurd rfl (hs p)
  | _ => rcases hi with rfl | rfl <;> rfl

/-- `copy_lenErr` at two pointer pairs and two oracles: the same outcome. -/
theorem copy_lenErr2 (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove) {fty : FnTy} {a b d : Ty}
    {w : Nat} (hp : fty.params = [a, b, .int w, d]) (qd qa qd' qa' : PPtr) (n : Val)
    (hn : ∀ nb : BitVec w, n ≠ .int w (.val nb)) (fp : FpCfg) (o o' : Orc) :
    ∃ e, (∀ s : St, (Intrinsic.exec i [.ptr qd, .ptr qa, n, .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp } : M Val).run o s = .ret [] (.error e, s)) ∧
      (∀ s : St, (Intrinsic.exec i [.ptr qd', .ptr qa', n, .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp } : M Val).run o' s = .ret [] (.error e, s)) := by
  rcases hi with rfl | rfl <;> simp only [Intrinsic.exec, Val.asPtr_ptr, pure_bind, hp, memLen] <;>
  all_goals
    unfold Val.asInt
    split
    · rename_i w' y
      split
      · subst_vars
        cases y with
        | val nb => exact absurd rfl (hn nb)
        | poison => exact ⟨_, fun s => rfl, fun s => rfl⟩
      · exact ⟨_, fun s => rfl, fun s => rfl⟩
    · exact ⟨_, fun s => rfl, fun s => rfl⟩

/-- `memset_err` at two destinations and two oracles: the same outcome. -/
theorem memset_err2 {fty : FnTy} (qd qd' : PPtr) (v n : Val) (fp : FpCfg)
    (h : ¬ ∃ (a b d : Ty) (w : Nat) (x : PVal 8) (nb : BitVec w),
      fty.params = [a, b, .int w, d] ∧ v = .int 8 x ∧ n = .int w (.val nb)) (o o' : Orc) :
    ∃ e, (∀ s : St, (Intrinsic.exec .memset [.ptr qd, v, n, .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp } : M Val).run o s = .ret [] (.error e, s)) ∧
      (∀ s : St, (Intrinsic.exec .memset [.ptr qd', v, n, .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp } : M Val).run o' s = .ret [] (.error e, s)) := by
  simp only [Intrinsic.exec, Val.asPtr_ptr, pure_bind, memLen]
  unfold Val.asInt
  split
  · rename_i w' x
    split
    · subst_vars
      split
      · rename_i a b w d hp
        simp only [pure_bind]
        split
        · rename_i w'' y
          split
          · subst_vars
            cases y with
            | val nb => exact absurd ⟨a, b, d, w'', x, nb, hp, rfl, rfl⟩ h
            | poison => exact ⟨_, fun s => rfl, fun s => rfl⟩
          · exact ⟨_, fun s => rfl, fun s => rfl⟩
        · exact ⟨_, fun s => rfl, fun s => rfl⟩
      · exact ⟨_, fun s => rfl, fun s => rfl⟩
    · exact ⟨_, fun s => rfl, fun s => rfl⟩
  · exact ⟨_, fun s => rfl, fun s => rfl⟩

/-- The `memcpy`/`memmove` case at two accessed pointers. -/
theorem copy_case (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove) (fty : FnTy) (fp : FpCfg)
    (pd ps : PPtr) (n : Val) {Z : List (BlockId × Nat)} {sU sL : St}
    (hst : StRen c k δ Z startFn sU sL) (hfU : sU.accessFree = true) (hfL : sL.accessFree = true)
    (hPU : sU.mem.Placed) (hPL : sL.mem.Placed)
    (hpd : pd = .poison ∨ ∃ x, pd = .val x) (hps : ps = .poison ∨ ∃ x, ps = .val x)
    (hnd : PNotDead sU.mem pd) (hns : PNotDead sU.mem ps)
    (hz : ∀ q w (nb : BitVec w), ps = .val q → n = .int w (.val nb) →
      ∀ j < nb.toNat, (q.blk, q.off.toNat + j) ∉ Z) :
    RRAt SInv.top c k δ startFn oU oL (fun v v' => v = .unit ∧ v' = .unit)
      (Intrinsic.exec i [.ptr pd, .ptr ps, n, .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp } : M Val)
      (Intrinsic.exec i [.ptr (renPPtr c.ren pd), .ptr (renPPtr c.ren ps), n, .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp })
      Z sU sL := by
  by_cases hsig : ∃ (a b d : Ty) (w : Nat), fty.params = [a, b, .int w, d]
  · obtain ⟨a, b, d, w, hp⟩ := hsig
    by_cases hn : ∃ nb : BitVec w, n = .int w (.val nb)
    · obtain ⟨nb, rfl⟩ := hn
      have hx := Equiv.Ops.copyExec_run_pp i hi fty w a b d hp pd ps hpd hps nb fp oU sU hfU
      have hy := Equiv.Ops.copyExec_run_pp i hi fty w a b d hp _ _ (renPPtr_cases c.ren hpd)
        (renPPtr_cases c.ren hps) nb fp oL sL hfL
      have hz' : ∀ q, ps = .val q → ∀ j < nb.toNat, (q.blk, q.off.toNat + j) ∉ Z :=
        fun q hq => hz q w nb hq rfl
      rcases hi with rfl | rfl
      · simp only [reduceCtorEq, ↓reduceIte] at hx hy
        exact rrAt_memsetOut hx hy hst
          (pair_conv hst (hst.mem.memcpy_pair hPU hPL pd ps nb.toNat hnd hns hz'))
      · simp only [↓reduceIte] at hx hy
        exact rrAt_memsetOut hx hy hst
          (pair_conv hst (hst.mem.memmove_pair pd ps nb.toNat hnd hns hz'))
    · obtain ⟨e, hx, hy⟩ := copy_lenErr2 i hi hp pd ps (renPPtr c.ren pd) (renPPtr c.ren ps) n
        (fun nb h => hn ⟨nb, h⟩) fp oU oL
      exact rrAt_err (hx sU) (hy sL) hst
  · have h := fun a b w d => fun hp : fty.params = [a, b, .int w, d] => hsig ⟨a, b, d, w, hp⟩
    exact rrAt_err (Equiv.Whole.ArgvStrEq.copy_sigErr i hi fty h pd ps n fp oU sU)
      (Equiv.Whole.ArgvStrEq.copy_sigErr i hi fty h _ _ n fp oL sL) hst

/-- The `memset` case at an accessed destination. -/
theorem memset_case (fty : FnTy) (fp : FpCfg) (pd : PPtr) (v n : Val) {Z : List (BlockId × Nat)}
    {sU sL : St}
    (hst : StRen c k δ Z startFn sU sL) (hfU : sU.accessFree = true) (hfL : sL.accessFree = true)
    (hpd : pd = .poison ∨ ∃ x, pd = .val x) (hnd : PNotDead sU.mem pd) :
    RRAt SInv.top c k δ startFn oU oL (fun v v' => v = .unit ∧ v' = .unit)
      (Intrinsic.exec .memset [.ptr pd, v, n, .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp } : M Val)
      (Intrinsic.exec .memset [.ptr (renPPtr c.ren pd), v, n, .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp })
      Z sU sL := by
  by_cases hok : ∃ (a b d : Ty) (w : Nat) (x : PVal 8) (nb : BitVec w),
      fty.params = [a, b, .int w, d] ∧ v = .int 8 x ∧ n = .int w (.val nb)
  · obtain ⟨a, b, d, w, x, nb, hp, rfl, rfl⟩ := hok
    have hrun : ∀ (p : PPtr), (p = .poison ∨ ∃ x, p = .val x) → ∀ (o : Orc) (t : St),
        t.accessFree = true →
        (Intrinsic.exec .memset [.ptr p, .int 8 x, .int w (.val nb), .int 1 (.val 0)] fty
          { bulkLimit := none, fp := fp } : M Val).run o t =
          memsetOut t ((t.mem.memset p x nb.toNat).map ((), ·)) := by
      intro p hp' o t ht
      rcases hp' with rfl | ⟨q, rfl⟩
      · exact Equiv.Ops.memsetExec_run_poison fty w a b d hp x nb fp o t ht
      · exact Equiv.Ops.memsetExec_run' fty w a b d hp q x nb fp o t ht
    exact rrAt_memsetOut (hrun pd hpd oU sU hfU) (hrun _ (renPPtr_cases c.ren hpd) oL sL hfL) hst
      (pair_conv hst (hst.mem.memset_pair pd x nb.toNat hnd))
  · obtain ⟨e, hx, hy⟩ := memset_err2 pd (renPPtr c.ren pd) v n fp hok oU oL
    exact rrAt_err (hx sU) (hy sL) hst

end K

theorem topNP_cases {p : PPtr} (h : TopNP (.ptr p)) : p = .poison ∨ ∃ x, p = .val x := by
  cases p with
  | val x => exact .inr ⟨x, rfl⟩
  | noprov a r s st => exact absurd rfl (h a r s st)
  | poison => exact .inl rfl

/-- **`Intrinsic.exec` of a memory intrinsic under the renaming, pinned**: `intrExecRen_stmt`. -/
theorem intrExecRen : intrExecRen_stmt := by
  intro c k δ startFn oU oL i fty d s n Z sU sL hi hst hfU hfL hPU hPL htd hts hnd hns hz
  letI : Who := Who.main
  show RRAt SInv.top c k δ startFn oU oL (fun v v' => v = .unit ∧ v' = .unit)
      (Intrinsic.exec i [d, s, n, .int 1 (.val 0)] fty
        { bulkLimit := none, fp := ({} : SemCfg).fp } : M Val)
      (Intrinsic.exec i [renVal c.ren d, renVal c.ren s, renVal c.ren n, .int 1 (.val 0)] fty
        { bulkLimit := none, fp := ({} : SemCfg).fp }) Z sU sL
  rw [exec_ren_n c.ren i hi]
  by_cases hdp : ∃ pd, d = .ptr pd
  · obtain ⟨pd, rfl⟩ := hdp
    have hpd := topNP_cases htd
    have hndp : PNotDead sU.mem pd := by
      rcases hpd with rfl | ⟨q, rfl⟩
      · exact pNotDead_poison _
      · exact hnd q rfl
    rw [renVal_ptr]
    rcases hi with rfl | rfl | rfl
    · by_cases hsp : ∃ ps, s = .ptr ps
      · obtain ⟨ps, rfl⟩ := hsp
        have hps := topNP_cases hts
        rw [renVal_ptr]
        refine copy_case _ (.inl rfl) fty _ pd ps n hst hfU hfL hPU hPL hpd hps hndp ?_
          (fun q w nb hq hn => hz (by decide) q w nb (by rw [hq]) hn)
        rcases hps with rfl | ⟨q, rfl⟩
        · exact pNotDead_poison _
        · exact hns (by decide) q rfl
      · have hs : ∀ p, s ≠ .ptr p := fun p h => hsp ⟨p, h⟩
        exact rrAt_err (exec_snp _ (.inl rfl) fty _ pd s n _ hs oU sU)
          (exec_snp _ (.inl rfl) fty _ _ _ n _ (renVal_ne_ptr c.ren hs) oL sL) hst
    · by_cases hsp : ∃ ps, s = .ptr ps
      · obtain ⟨ps, rfl⟩ := hsp
        have hps := topNP_cases hts
        rw [renVal_ptr]
        refine copy_case _ (.inr rfl) fty _ pd ps n hst hfU hfL hPU hPL hpd hps hndp ?_
          (fun q w nb hq hn => hz (by decide) q w nb (by rw [hq]) hn)
        rcases hps with rfl | ⟨q, rfl⟩
        · exact pNotDead_poison _
        · exact hns (by decide) q rfl
      · have hs : ∀ p, s ≠ .ptr p := fun p h => hsp ⟨p, h⟩
        exact rrAt_err (exec_snp _ (.inr rfl) fty _ pd s n _ hs oU sU)
          (exec_snp _ (.inr rfl) fty _ _ _ n _ (renVal_ne_ptr c.ren hs) oL sL) hst
    · rw [exec_ren_v]
      exact memset_case fty _ pd s n hst hfU hfL hpd hndp
  · have hd : ∀ p, d ≠ .ptr p := fun p h => hdp ⟨p, h⟩
    exact rrAt_err (exec_dnp i hi fty _ d s n _ hd oU sU)
      (exec_dnp i hi fty _ _ _ n _ (renVal_ne_ptr c.ren hd) oL sL) hst

end Equiv.Whole.StartLinkIntrExecRen
