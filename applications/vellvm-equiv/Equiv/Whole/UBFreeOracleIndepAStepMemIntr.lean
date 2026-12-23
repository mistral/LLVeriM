import Equiv.Whole.UBFreeOracleIndepAStepMemLoadCase
import Equiv.Whole.UBFreeOracleIndepAStepMemOverlap
import Equiv.Whole.UBFreeOracleIndepAStepMemSelf
import Equiv.Whole.UBFreeOracleIndepBIntrX
import Equiv.Whole.UBFreeOracleIndepBCtl
import Equiv.Whole.UBFreeOracleIndepBBridge
import Equiv.Whole.UBFreeOracleIndepARen
import Equiv.Whole.UBFreeOracleIndepAMemRun
import Equiv.Whole.UBFreeOracleIndepBMemOps
import Equiv.Sim.MemIntrSite

/-!
# Oracle independence (A): the memory-intrinsic case

`IntrCaseH`
(`UBFreeOracleIndepAStepMemAcc`, `MemCaseH IsMemIntr`).

* The bulk leaves under `JS A S` (`SameWS`): `memset`, `memmove`, `memcpy` and `maskCopied`
  through pointers whose blocks are in `S` (live), with the source avoiding `A`. They are (B)'s
  `memset_sameW` .. `memcpy_sameW` (`UBFreeOracleIndepBMemOps`) with `check_ren` (all blocks
  alive) replaced by `check_ren_notDead` on the accessed block, `copySrc` by the read check
  (the source is not dead, so not reused) and `addrOverlap_false` by
  `addrOverlap_false_placed` (`Placed` only).

* The intrinsic's run (`selfS_intrExec`), the call's arguments (`selfS_evalCallArgs`) and
  `beginCall`'s intrinsic arm (`selfS_beginCall_intr`, AMemRun's `copyRun_beginCall_intr`'s prefix)
  under `SelfS A (OpsBlk ρ a) a`: the same `.inr unit` on both sides. `IA.ArgV`/`IA.ArgVs`/
  `IA.checkArg_int` restate BCtl's private `K.*` (the `isvolatile` argument `i1 0`);
  `checkAttrsAll_plain` is their shared unfolding of `checkAttrsAll` without attributes.
* `intrCaseH : IntrCaseH`: `fnSim_of_RSI` under `JS A (OpsBlk fr.env s.addrs) ∧ addrs = s.addrs`,
  as `storeCaseH`, with `JS` from `jS_of_hyp` (`UBFreeOracleIndepAStepMemSelf`); `VolFalseC`
  from `volFalseL_of_setting`, the argument registers' `VAvoid` from `MemAccHyp.env`.

Its lemmas are proof helpers, and `IntrCaseH`'s premises are `UBFreeOracleIndepAStepMem`'s.
Status: 0 sorry; `intrCaseH` uses only `[propext, Classical.choice, Quot.sound]`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepAMemJ
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAOps
open Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Ops.AddrsKeep
set_option autoImplicit false

/-! ## Bulk leaves under `JS` -/

section Bulk
variable {A : List BlockId} {S : BlockId → Prop}

theorem JS.writeBytes {m : Mem} (hJ : JS A S m) (b : BlockId) (o : Nat) {bs : List Byte}
    (hbs : ∀ x ∈ bs, NotFrag x) : JS A S (m.writeBytes b o bs) :=
  ⟨hJ.1.writeBytes b o hbs, fun b' hb' => by
    obtain ⟨k, hk, hl⟩ := hJ.2 b' hb'
    exact ⟨k, by rw [Mem.meta?_writeBytes]; exact hk, hl⟩⟩

theorem JS.maskUnread {m : Mem} (hJ : JS A S m) (p : PPtr) (ur : List Nat) :
    JS A S (m.maskUnread p ur) := by
  unfold Mem.maskUnread
  split
  · exact hJ
  · split
    · exact foldl_inv (JS A S) _
        (fun m y h => h.writeBytes _ _ (by simp [NotFrag, Byte.poison])) _ _ hJ
    · exact hJ

/-- A pointer with no `.noprov` whose block is in a live set dereferences to a block that is not
dead. -/
theorem notDead_of_pk {m : Mem} (h : ∀ b, S b → BlkLive m b) {p : PPtr} (hp : PK false S p)
    {n al : Nat} {q : Ptr} (hq : Mem.deref p n al = .ok q) :
    ∀ k, m.meta? q.blk = some k → k.live ≠ .dead := by
  cases p with
  | val q' =>
    simp only [Mem.deref, Except.ok.injEq] at hq
    subst hq
    exact PLive.notDead (pLive_of_pk h hp)
  | noprov => simp [Mem.deref] at hq
  | poison => simp [Mem.deref] at hq

/-- A dereferenced pointer that avoids `A` is outside `A`. -/
theorem blk_notA_of_deref {p : PPtr} (hp : PAvoid A p) {n al : Nat} {q : Ptr}
    (hq : Mem.deref p n al = .ok q) : q.blk ∉ A := by
  cases p with
  | val q' => simp only [Mem.deref, Except.ok.injEq] at hq; subst hq; exact hp.1 _ rfl
  | noprov => simp [Mem.deref] at hq
  | poison => simp [Mem.deref] at hq

/-- Two runs of a memory write at renamed memories under `JS A S`. -/
def SameWS (A : List BlockId) (S : BlockId → Prop) (r r' : Except Outcome Mem) : Prop :=
  (∃ e, r = .error e ∧ r' = .error e) ∨
    ∃ m1 m1', r = .ok m1 ∧ r' = .ok m1' ∧ AddrRen m1 m1' ∧ JS A S m1 ∧ JS A S m1'

theorem writeBlind_of_sameWS {g : Mem → Except Outcome Mem}
    (h : ∀ m m', AddrRen m m' → JS A S m → JS A S m' → SameWS A S (g m) (g m')) :
    WriteBlind (JS A S) (fun mm => (g mm).map fun m1 => ((), m1)) := by
  intro m m' hr hJ hJ'
  rcases h m m' hr hJ hJ' with ⟨e, h1, h2⟩ | ⟨m1, m1', h1, h2, hr1, hJ1, hJ1'⟩
  · exact .inr (.inr (.inl ⟨e, e, by simp [h1, Except.map], by simp [h2, Except.map],
      OutRel.refl e⟩))
  · exact .inr (.inr (.inr ⟨(), m1, m1', by simp [h1, Except.map], by simp [h2, Except.map], hr1,
      hJ1, hJ1'⟩))

theorem SameWS.err (e : Outcome) : SameWS A S (.error e) (.error e) := .inl ⟨e, rfl, rfl⟩

theorem SameWS.write {m m' : Mem} (hr : AddrRen m m') (hJ : JS A S m) (hJ' : JS A S m')
    (b : BlockId) (o : Nat) {bs : List Byte} (hbs : ∀ x ∈ bs, NotFrag x) :
    SameWS A S (.ok (m.writeBytes b o bs)) (.ok (m'.writeBytes b o bs)) :=
  .inr ⟨_, _, rfl, rfl, hr.writeBytes b o bs, hJ.writeBytes b o hbs, hJ'.writeBytes b o hbs⟩

theorem SameWS.bulk {α : Type} (e : Outcome) (r : Except Outcome α) :
    SameWS A S (Mem.bulkRefusal e r) (Mem.bulkRefusal e r) := by
  unfold Mem.bulkRefusal; split <;> exact SameWS.err _

theorem bulkRefusal_check_notDead {β : Type} {m m' : Mem} (hr : AddrRen m m') {q : Ptr}
    (hl : ∀ k, m.meta? q.blk = some k → k.live ≠ .dead) (e : Outcome) (n a : Nat)
    (acc : Mem.Access) :
    (Mem.bulkRefusal e (m'.check q n a acc) : Except Outcome β) =
      Mem.bulkRefusal e (m.check q n a acc) := by
  obtain ⟨ad, hc⟩ := UBFreeOracleIndepARen.check_ren_notDead hr hl n a acc
  rw [hc, bulkRefusal_map]

theorem memset_sameWS {m m' : Mem} (hr : AddrRen m m') (hJ : JS A S m) (hJ' : JS A S m')
    {d : PPtr} (hd : PK false S d) (x : PVal 8) (n : Nat) :
    SameWS A S (m.memset d x n) (m'.memset d x n) := by
  unfold Mem.memset
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, pure, Except.pure]
    exact .inr ⟨m, m', rfl, rfl, hr, hJ, hJ'⟩
  simp only [hn, ↓reduceIte, bind, Except.bind]
  cases hq : Mem.deref d n 1 with
  | error e => exact SameWS.err e
  | ok q =>
    dsimp only
    obtain ⟨ad, hc⟩ := UBFreeOracleIndepARen.check_ren_notDead hr (notDead_of_pk hJ.2 hd hq) n 1 .write
    rw [hc]
    cases m.check q n 1 .write with
    | error e => exact SameWS.err e
    | ok k =>
      refine SameWS.write hr hJ hJ' _ _ fun y hy => ?_
      rw [List.mem_replicate] at hy; rw [hy.2]; cases x <;> trivial

theorem memmove_sameWS {m m' : Mem} (hr : AddrRen m m') (hJ : JS A S m) (hJ' : JS A S m')
    {d s : PPtr} (hd : PK false S d) (hs : PK false S s) (hsA : PAvoid A s) (n : Nat) :
    SameWS A S (m.memmove d s n) (m'.memmove d s n) := by
  unfold Mem.memmove
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    exact .inr ⟨m, m', rfl, rfl, hr, hJ, hJ'⟩
  simp only [hn, ↓reduceIte]
  cases hdq : Mem.deref d n 1 with
  | error e₁ =>
    cases hsq : Mem.deref s n 1 with
    | error e₂ => exact SameWS.err _
    | ok sq =>
      dsimp only; rw [bulkRefusal_check_notDead hr (notDead_of_pk hJ.2 hs hsq)]
      exact SameWS.bulk _ _
  | ok dq =>
    cases hsq : Mem.deref s n 1 with
    | error e₂ =>
      dsimp only; rw [bulkRefusal_check_notDead hr (notDead_of_pk hJ.2 hd hdq)]
      exact SameWS.bulk _ _
    | ok sq =>
      have hsA' := blk_notA_of_deref hsA hsq
      dsimp only
      simp only [bind, Except.bind]
      obtain ⟨ad, hc⟩ :=
        UBFreeOracleIndepARen.check_ren_notDead hr (notDead_of_pk hJ.2 hd hdq) n 1 .write
      rw [hc]
      cases m.check dq n 1 .write with
      | error e => exact SameWS.err e
      | ok kd =>
        dsimp only [Except.map]
        obtain ⟨as, hc'⟩ :=
          UBFreeOracleIndepARen.check_ren_notDead hr (notDead_of_pk hJ.2 hs hsq) n 1 .read
        rw [hc']
        cases m.check sq n 1 .read with
        | error e => exact SameWS.err e
        | ok ks =>
          dsimp only [Except.map, pure, Except.pure]
          rw [bytesOf_ren hr]
          exact SameWS.write hr hJ hJ' _ _ (notFrag_bytesOf4 hJ.1 ks sq n hsA')

/-- A source that is not dead is not reused, so `copySrc` is the read check. -/
theorem copySrc_eq_of_notDead {m : Mem} (kd : BlockMeta) (d s : Ptr) (len : Nat)
    (hl : ∀ k, m.meta? s.blk = some k → k.live ≠ .dead) :
    m.copySrc kd d s len = m.check s len 1 .read := by
  unfold Mem.copySrc
  cases hc : m.check s len 1 .read with
  | ok ks => rfl
  | error e =>
    dsimp only
    cases hk : m.meta? s.blk with
    | none => rfl
    | some ks => dsimp only; simp [Mem.reused_of_live_ne (hl ks hk)]

theorem memcpy_sameWS {m m' : Mem} (hr : AddrRen m m') (hJ : JS A S m) (hJ' : JS A S m')
    {d s : PPtr} (hd : PK false S d) (hs : PK false S s) (hsA : PAvoid A s) (n : Nat) :
    SameWS A S (m.memcpy d s n) (m'.memcpy d s n) := by
  unfold Mem.memcpy
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    exact .inr ⟨m, m', rfl, rfl, hr, hJ, hJ'⟩
  simp only [hn, ↓reduceIte]
  cases hdq : Mem.deref d n 1 with
  | error e₁ =>
    cases hsq : Mem.deref s n 1 with
    | error e₂ => exact SameWS.err _
    | ok sq =>
      dsimp only; rw [bulkRefusal_check_notDead hr (notDead_of_pk hJ.2 hs hsq)]
      exact SameWS.bulk _ _
  | ok dq =>
    cases hsq : Mem.deref s n 1 with
    | error e₂ =>
      dsimp only; rw [bulkRefusal_check_notDead hr (notDead_of_pk hJ.2 hd hdq)]
      exact SameWS.bulk _ _
    | ok sq =>
      have hsA' := blk_notA_of_deref hsA hsq
      dsimp only
      simp only [copySrc_eq_of_notDead _ _ _ _ (notDead_of_pk hJ.2 hs hsq),
        copySrc_eq_of_notDead _ _ _ _ (notDead_of_pk hJ'.2 hs hsq), bind, Except.bind]
      obtain ⟨ad, hc⟩ :=
        UBFreeOracleIndepARen.check_ren_notDead hr (notDead_of_pk hJ.2 hd hdq) n 1 .write
      obtain ⟨as, hc'⟩ :=
        UBFreeOracleIndepARen.check_ren_notDead hr (notDead_of_pk hJ.2 hs hsq) n 1 .read
      cases hkd : m.check dq n 1 .write with
      | error e => rw [hc, hkd]; exact SameWS.err e
      | ok kd =>
        rw [hkd] at hc
        simp only [Except.map] at hc
        rw [hc]
        dsimp only
        cases hks : m.check sq n 1 .read with
        | error e => rw [hc', hks]; exact SameWS.err e
        | ok ks =>
          rw [hks] at hc'
          simp only [Except.map] at hc'
          rw [hc']
          dsimp only
          by_cases h1 : dq.blk = sq.blk ∧ dq.off ≠ sq.off ∧ dq.off.toNat < sq.off.toNat + n ∧
              sq.off.toNat < dq.off.toNat + n
          · simp only [h1, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            exact SameWS.err _
          · have h2 := addrOverlap_false_placed hJ.1.placed hkd hks h1
            have h2' := addrOverlap_false_placed hJ'.1.placed hc hc' h1
            simp only [h1, h2, h2', ↓reduceIte, pure, Except.pure]
            rw [bytesOf_ren hr]
            exact SameWS.write hr hJ hJ' _ _ (notFrag_bytesOf4 hJ.1 ks sq n hsA')

theorem maskCopied_sameWS {m m' : Mem} (hr : AddrRen m m') (hJ : JS A S m) (hJ' : JS A S m')
    (d s : PPtr) (ur : List Nat) :
    SameWS A S (.ok (m.maskCopied d s ur)) (.ok (m'.maskCopied d s ur)) := by
  unfold Mem.maskCopied
  split
  · exact .inr ⟨_, _, rfl, rfl, hr.maskUnread _ _, hJ.maskUnread _ _, hJ'.maskUnread _ _⟩
  · exact .inr ⟨_, _, rfl, rfl, hr, hJ, hJ'⟩

variable [Who]

theorem selfRS_maskCopied (d s : PPtr) (ur : List Nat) :
    SelfR (JS A S) (LHeap.access ‹Who› (CReq.maskCopied d s ur) : M Unit) := by
  rw [access_mem]
  exact SelfR.memWrite' (writeBlind_of_sameWS fun m m' hr hJ hJ' =>
    maskCopied_sameWS hr hJ hJ' d s ur)

theorem selfRS_copy (move : Prop) [Decidable move] {d s : PPtr} (hd : PK false S d)
    (hs : PK false S s) (hsA : PAvoid A s) (n : Nat) :
    SelfR (JS A S) (LHeap.access ‹Who› (CReq.copy move d s n) : M Unit) := by
  rw [access_mem, memAccess_copy]
  split
  · exact SelfR.memWrite' (writeBlind_of_sameWS fun m m' hr hJ hJ' =>
      memmove_sameWS hr hJ hJ' hd hs hsA n)
  · exact SelfR.memWrite' (writeBlind_of_sameWS fun m m' hr hJ hJ' =>
      memcpy_sameWS hr hJ hJ' hd hs hsA n)

theorem selfRS_memset {d : PPtr} (hd : PK false S d) (v : PVal 8) (n : Nat) :
    SelfR (JS A S) (LHeap.access ‹Who› (CReq.memset d v n) : M Unit) := by
  rw [access_mem, memAccess_memset]
  exact SelfR.memWrite' (writeBlind_of_sameWS fun m m' hr hJ hJ' =>
    memset_sameWS hr hJ hJ' hd v n)

end Bulk

/-! ## The intrinsic's run under `SelfS` -/

section Exec
variable {J : Mem → Prop}

theorem selfRJ_asInt (w : Nat) (v : Val) : SelfR J (v.asInt w : M (PVal w)) := by
  unfold Val.asInt
  split
  · split
    · exact SelfR.pure' _
    · exact SelfR.throwIllFormed' _
  · exact SelfR.throwIllFormed' _

theorem selfRJ_memLen (w : Nat) (v : Val) : SelfR J (memLen w v : M Nat) := by
  unfold memLen
  refine SelfR.bind (selfRJ_asInt w v) fun x => ?_
  unfold PVal.getDefined
  split
  · exact SelfR.bind (SelfR.pure' _) fun _ => SelfR.pure' _
  · exact SelfR.bind (SelfR.ub' _) fun _ => SelfR.pure' _

end Exec

section Exec2
variable {A : List BlockId} {S : BlockId → Prop} {a : Addrs}

theorem SelfS.resolveP {S' : BlockId → Prop} {p : PPtr} (hp : PK false S' p ∧ PAvoid A p)
    (n : Nat) :
    SelfS A S a (fun q => PK false S' q ∧ PAvoid A q) (p.resolveP n : M PPtr) := by
  unfold PPtr.resolveP
  exact SelfS.bind (SelfS.resolveR hp n 1) fun r h => SelfS.pure h

variable [Who]

/-- The plain path of a copy, after the checks, under `SelfS`. -/
theorem selfS_copyTail (move : Prop) [Decidable move] {d s : PPtr} (hd : PK false S d)
    (hs : PK false S s) (hsA : PAvoid A s) (n : Nat) :
    SelfS A S a (fun v : Val => v = .unit) (do
      if n ≠ 0 then do
        let r ← checkRead s n
        discard (checkEffect d n true)
        LHeap.access ‹Who› (CReq.copy move d s n)
        poisonInits (InitPz.outside r.snd d n)
        if r.fst.isEmpty = true then pure Val.unit
          else do
            LHeap.access ‹Who› (CReq.maskCopied d s r.fst)
            pure Val.unit
      else do
        LHeap.access ‹Who› (CReq.copy move d s n)
        poisonInits (InitPz.outside none d n)
        if ([] : List Nat).isEmpty = true then pure Val.unit
          else do
            LHeap.access ‹Who› (CReq.maskCopied d s [])
            pure Val.unit : M Val) := by
  split
  · refine SelfS.bindR (selfRJ_checkRead _ _) (akeeps_checkRead _ _) fun r => ?_
    refine SelfS.bindR (SelfR.discard (selfRJ_checkEffect _ _ _ _))
      (Fixes.discard (akeeps_checkEffect _ _ _ _)) fun _ => ?_
    refine SelfS.bindR (selfRS_copy move hd hs hsA n) (akeeps_access _) fun _ => ?_
    refine SelfS.bindR (selfRJ_poisonInits _) (akeeps_poisonInits _) fun _ => ?_
    split
    · exact SelfS.pure rfl
    · exact SelfS.bindR (selfRS_maskCopied _ _ _) (akeeps_access _) fun _ => SelfS.pure rfl
  · refine SelfS.bindR (selfRS_copy move hd hs hsA n) (akeeps_access _) fun _ => ?_
    refine SelfS.bindR (selfRJ_poisonInits _) (akeeps_poisonInits _) fun _ => ?_
    exact SelfS.pure rfl

theorem selfS_throw_bind {α β : Type} {Q : β → Prop} (e : Outcome) {f : α → M β} :
    SelfS A S a Q ((throw e : M α) >>= f) :=
  RSI.bind (RSI.throw (Rv := fun (_ _ : α) => False) e) fun _ _ h => h.elim

/-- **The run of `memcpy`/`memmove`/`memset`** at an `isvolatile` argument `i1 0` with no
interpreter cap, its arguments free of pointers without provenance, their blocks in `S` (live
under `JS A S`) and avoiding `A`: the same `.unit` on both sides, `JS A S` kept. -/
theorem selfS_intrExec {i : Intrinsic} (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset)
    {args : List Val} (hargs : ∀ v ∈ args, VK false S v ∧ VAvoid A v)
    (hvol : args.getLast? = some (.int 1 (.val 0))) (fty : FnTy) (cfg : SemCfg)
    (hb : cfg.bulkLimit = none) :
    SelfS A S a (fun v : Val => v = .unit) (Intrinsic.exec i args fty cfg : M Val) := by
  match args, hargs, hvol with
  | [d, s, n, vol], hargs, hvol =>
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hvol
    subst hvol
    obtain hc | rfl : (i = .memcpy ∨ i = .memmove) ∨ i = .memset := by
      rcases hi with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
    · have hne : i ≠ .memcpyInline := by rcases hc with rfl | rfl <;> decide
      rcases hc with rfl | rfl <;>
      · simp only [Intrinsic.exec]
        refine SelfS.bind (SelfS.asPtr (hargs d (by simp))) fun d hd => ?_
        refine SelfS.bind (SelfS.asPtr (hargs s (by simp))) fun s hs => ?_
        split
        · simp only [pure_bind, X.immBool_false]
          refine SelfS.bindR (selfRJ_memLen _ _) (akeeps_memLen _ _) fun n => ?_
          refine SelfS.bind (SelfS.resolveP hd n) fun d hd => ?_
          refine SelfS.bind (SelfS.resolveP hs n) fun s hs => ?_
          simp only [X.volatileBulk_false, X.checkInlineRanges_ne _ hne, pure_bind,
            X.volatileAfter_false, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
          exact selfS_copyTail _ hd.1 hs.1 hs.2 n
        · exact selfS_throw_bind _
    · simp only [Intrinsic.exec]
      refine SelfS.bind (SelfS.asPtr (hargs d (by simp))) fun d hd => ?_
      refine SelfS.bindR (selfRJ_asInt 8 s) (akeeps_asInt 8 s) fun v => ?_
      split
      · simp only [pure_bind, X.immBool_false]
        refine SelfS.bindR (selfRJ_memLen _ _) (akeeps_memLen _ _) fun n => ?_
        refine SelfS.bind (SelfS.resolveP hd n) fun d hd => ?_
        simp only [X.volatileBulk_false, pure_bind, X.volatileAfter_false, hb, Option.any_none,
          Bool.false_eq_true, ↓reduceIte]
        split
        · refine SelfS.bindR (SelfR.discard (selfRJ_checkEffect _ _ _ _))
            (Fixes.discard (akeeps_checkEffect _ _ _ _)) fun _ => ?_
          exact SelfS.bindR (selfRS_memset hd.1 v n) (akeeps_access _) fun _ => SelfS.pure rfl
        · exact SelfS.bindR (selfRS_memset hd.1 v n) (akeeps_access _) fun _ => SelfS.pure rfl
      · exact selfS_throw_bind _
  | [], _, _ | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ | _ :: _ :: _ :: _ :: _ :: _, _, _ =>
    rcases hi with rfl | rfl | rfl <;> exact SelfS.throw _

end Exec2

/-! ## The call's arguments and `beginCall` under `SelfS` -/

section Args
variable {A : List BlockId} {S : BlockId → Prop} {a : Addrs} [Who]

theorem SelfS.mono {α : Type} {P Q : α → Prop} {x : M α} (h : SelfS A S a P x)
    (hPQ : ∀ v, P v → Q v) : SelfS A S a Q x :=
  RSI.mono h fun u _ hu => ⟨hu.1, hPQ u hu.2⟩

theorem SelfS.mapM {α β : Type} {Pa : α → Prop} {Pb : β → Prop} {g : α → M β}
    (hg : ∀ x, Pa x → SelfS A S a Pb (g x)) :
    ∀ xs : List α, (∀ x ∈ xs, Pa x) → SelfS A S a (fun ys => ∀ y ∈ ys, Pb y) (xs.mapM g)
  | [], _ => SelfS.pure (by simp)
  | x :: xs, h => by
    rw [List.mapM_cons]
    refine SelfS.bind (hg x (h x List.mem_cons_self)) fun y hy => ?_
    refine SelfS.bind (SelfS.mapM hg xs fun z hz => h z (List.mem_cons_of_mem _ hz)) fun ys hys => ?_
    exact SelfS.pure fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact hys z hz

/-- The value invariant of an argument: no pointer without provenance, leaves in `S'`, avoiding
`A`. -/
abbrev AV (A : List BlockId) (S' : BlockId → Prop) (v : Val) : Prop := VK false S' v ∧ VAvoid A v

theorem selfS_applyLeaf {S' : BlockId → Prop} {v : Val} (hv : AV A S' v) :
    SelfS A S a (AV A S') (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact SelfS.pure hv
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    refine SelfS.read (fun m m' h _ _ => ?_) fun mm w hw => ?_
    · show (if (p.addr? m).isSome then Val.ptr p else .ptr .poison) =
        (if (p.addr? m').isSome then Val.ptr p else .ptr .poison)
      rw [addr?_isSome_ren h p]
    · cases hw
      split
      · exact hv
      · exact ⟨.ptr _ trivial, .ptr _ (PAvoid.poison A)⟩
  | _ => exact SelfS.pure hv

theorem selfS_applyPoison {S' : BlockId → Prop} {v : Val} (hv : AV A S' v) :
    SelfS A S a (AV A S') (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    have hks : ∀ x ∈ vs, VK false S' x := by cases hv.1 with | vec _ h => exact h
    have has : ∀ x ∈ vs, VAvoid A x := by cases hv.2 with | vec _ h => exact h
    refine SelfS.bind (SelfS.mapM (Pa := AV A S') (fun x hx => selfS_applyLeaf hx) vs
      fun x hx => ⟨hks x hx, has x hx⟩) fun ws hws => ?_
    exact SelfS.pure ⟨.vec _ fun x hx => (hws x hx).1, .vec _ fun x hx => (hws x hx).2⟩
  | _ => simp only [ValMd.applyPoison]; exact selfS_applyLeaf hv

/-- `checkAttrsAll` with no attributes is three `applyPoison`s (shared by `selfS_checkArg` and
`IA.checkArg_int`). -/
theorem checkAttrsAll_plain (what : String) (v : Val) :
    (checkAttrsAll what [{}, {}] {} v true : M Val) = (do
      let v1 ← ValMd.applyPoison {} v
      let v2 ← ValMd.applyPoison {} v1
      ValMd.applyPoison {} v2) := by
  unfold checkAttrsAll
  simp [show ({} : ParamAttrs).unchecked = none from rfl, checkDeref,
    show ({} : ParamAttrs).derefBytes = 0 from rfl]

theorem selfS_checkArg (what : String) {S' : BlockId → Prop} {v : Val} (hv : AV A S' v) :
    SelfS A S a (fun x => ∃ w, x = ArgPre.val w ∧ AV A S' w)
      (checkArg what [{}, {}] v : M ArgPre) := by
  unfold checkArg
  rw [checkAttrsAll_plain]
  refine SelfS.bind (SelfS.bind (selfS_applyPoison hv) fun v1 h1 =>
    SelfS.bind (selfS_applyPoison h1) fun v2 h2 => selfS_applyPoison h2) fun w hw => ?_
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  exact SelfS.pure ⟨w, rfl, hw⟩

/-- `checkArg` of an integer without attributes: the integer (BCtl's private `K.checkArg_int`). -/
theorem IA.checkArg_int (what : String) (n : Nat) (x : PVal n) :
    (checkArg what [{}, {}] (.int n x) : M ArgPre) = pure (.val (.int n x)) := by
  unfold checkArg
  rw [checkAttrsAll_plain]
  simp only [ValMd.applyPoison, applyLeaf_empty_int', pure_bind]
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  rfl

/-- The value `v` of the argument `x`: an integer constant evaluates to itself (BCtl's `K.ArgV`). -/
def IA.ArgV (x : Arg) (v : Val) : Prop := ∀ w k, x.val = .const (.int w k) → v = .int w (.val k)

/-- `IA.ArgV` pointwise. -/
def IA.ArgVs : List Arg → List Val → Prop
  | [], [] => True
  | x :: xs, v :: vs => IA.ArgV x v ∧ IA.ArgVs xs vs
  | _, _ => False

theorem IA.getLast_argV : ∀ {args : List Arg} {vs : List Val}, IA.ArgVs args vs →
    ∀ {w : Nat} {k : BitVec w}, args.getLast?.map (·.val) = some (.const (.int w k)) →
      vs.getLast? = some (.int w (.val k))
  | [], [], _, _, _, h => by simp at h
  | [_], [_], ⟨hav, _⟩, _, _, h => by
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at h ⊢
    exact hav _ _ h
  | _ :: _ :: _, _ :: _ :: _, ⟨_, hr⟩, _, _, h => by
    simp only [List.getLast?_cons_cons] at h ⊢
    exact IA.getLast_argV hr h
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim
  | [_], _ :: _ :: _, ⟨_, h⟩, _, _, _ | _ :: _ :: _, [_], ⟨_, h⟩, _, _, _ => h.elim

/-- The check pass of the arguments of an F4 intrinsic call (no attributes). -/
theorem selfS_checkCallArgs {ρ : Env} (ha : AddrsA A a)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {} ∧
        ∀ l v, x.val = .loc l → ρ[l]? = some v → VAvoid A v) →
      SelfS A S a (fun pre => ∃ vs : List Val, pre = vs.map ArgPre.val ∧
          (∀ v ∈ vs, AV A (OpsBlk ρ a) v) ∧ IA.ArgVs args vs)
        (checkCallArgs ρ [] i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact SelfS.pure ⟨[], rfl, by simp, trivial⟩
  | i, ⟨t, o, at'⟩ :: as, h => by
    obtain ⟨ho, hat, hA⟩ := h _ List.mem_cons_self
    simp only at ho hat hA; subst hat
    unfold checkCallArgs
    rw [show ([] : List ParamAttrs).getD i {} = {} from rfl]
    have hev : SelfS A S a (fun v => AV A (OpsBlk ρ a) v ∧
        ∀ w k, o = .const (.int w k) → v = .int w (.val k)) (o.eval ρ : M Val) := by
      by_cases hi : ∃ w k, o = .const (.int w k)
      · obtain ⟨w, k, rfl⟩ := hi
        rw [Opd.eval_const, Const.eval_int]
        exact SelfS.pure ⟨⟨.int _ _, .int _ _⟩, fun w' k' h => by cases h; rfl⟩
      · exact SelfS.mono (SelfS.opdEval ha hρ o ho hA) fun v hv =>
          ⟨hv, fun w k h => (hi ⟨w, k, h⟩).elim⟩
    refine SelfS.bind hev fun v hv => ?_
    have hca : SelfS A S a (fun x => ∃ w, x = ArgPre.val w ∧ AV A (OpsBlk ρ a) w ∧
        ∀ n y, v = .int n y → w = v)
        (checkArg s!"argument {i}" [{}, {}] v : M ArgPre) := by
      by_cases hvi : ∃ n y, v = .int n y
      · obtain ⟨n, y, rfl⟩ := hvi
        rw [IA.checkArg_int]
        exact SelfS.pure ⟨_, rfl, hv.1, fun _ _ _ => rfl⟩
      · exact SelfS.mono (selfS_checkArg _ hv.1) fun x ⟨w, h1, h2⟩ =>
          ⟨w, h1, h2, fun n y h => (hvi ⟨n, y, h⟩).elim⟩
    refine SelfS.bind hca fun x hx => ?_
    obtain ⟨w, rfl, hw, hwv⟩ := hx
    refine SelfS.bind (selfS_checkCallArgs ha hρ (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun xs hxs => ?_
    obtain ⟨ws, rfl, hws, hr⟩ := hxs
    exact SelfS.pure ⟨w :: ws, rfl, by
      intro u hu; rcases List.mem_cons.mp hu with rfl | hu
      · exact hw
      · exact hws u hu, ⟨fun w' k' h => by
          have := hv.2 w' k' h
          rw [hwv _ _ this, this], hr⟩⟩

/-- `evalCallArgs` of an F4 intrinsic call (no attributes, no charge, no pending refusal). -/
theorem selfS_evalCallArgs (cfg : SemCfg) {ρ : Env} (ha : AddrsA A a)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) (args : List Arg)
    (h : ∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {} ∧
        ∀ l v, x.val = .loc l → ρ[l]? = some v → VAvoid A v) :
    SelfS A S a (fun vs => (∀ v ∈ vs, AV A (OpsBlk ρ a) v) ∧ IA.ArgVs args vs)
      (evalCallArgs cfg 0 ρ [] 0 args none : M (List Val)) := by
  unfold evalCallArgs
  refine SelfS.bind (selfS_checkCallArgs ha hρ 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl, hvs, hr⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind, Equiv.Sim.L.raiseRefused_vals, pure_bind,
    chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals]
  exact SelfS.pure ⟨hvs, hr⟩

end Args

/-- **`beginCall` at an F4 memory-intrinsic call** under `SelfS`, the set of live blocks being the
frame's (`OpsBlk ρ a`): the same `.inr unit` on both sides (AMemRun's `copyRun_beginCall_intr`'s
prefix). -/
theorem selfS_beginCall_intr [Who] {A : List BlockId} {a : Addrs} (cfg : SemCfg)
    (hbl : cfg.bulkLimit = none) (m : Module) (fn : Func) (ρ : Env) (c : Call) (hav : Bool)
    (hc : Equiv.Corr.callL4 hav c = true)
    (hci : c.callee = .intrinsic .memcpy ∨ c.callee = .intrinsic .memmove ∨
      c.callee = .intrinsic .memset)
    (hvf : VolFalseC c) (ha : AddrsA A a)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v)
    (hA : ∀ x ∈ c.args, ∀ l v, x.val = .loc l → ρ[l]? = some v → VAvoid A v) :
    SelfS A (OpsBlk ρ a) a (· = .inr Val.unit) (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  have hci' : ∃ i, c.callee = .intrinsic i := by rcases hci with h | h | h <;> exact ⟨_, h⟩
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨i, hci'⟩ := hci'
  simp only at hci'
  subst hci'
  have hvl := hvf i rfl
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal, hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hc
  subst hat hra hmd hcc
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (hargs a ha).2
  have hi : i = .memcpy ∨ i = .memmove ∨ i = .memset := by
    cases i <;> simp at hcal ⊢
  have htb : (tk == TailKind.tail || tk == TailKind.musttail) = false := by
    rcases htk with rfl | ⟨rfl, _⟩ | rfl
    · decide
    · simp at hin
    · decide
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hmis : abiMismatch (args.map (·.attrs)) {} [] {} fty.params.length = none := by
    simp only [abiMismatch]
    rw [Equiv.Sim.MemIntrSite.abiMismatchArgs_plain 0 _ (by
      simp only [List.all_eq_true] at hsite ⊢
      exact fun x hx => hsite x (List.mem_of_mem_take hx))]
    rfl
  have hrd := abiMismatchReads_none hmis
  have href := Equiv.Sim.MemIntrSite.argsRefusal_plain [] (fun _ => rfl) 0 args hat
  have hbv : args.any (·.attrs.byval.isSome) = false := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    exact List.any_eq_false.mpr fun a ha => by simp [hat a ha]
  have hR : (⟨.intrinsic i, fty, args, {}, {}, tk, {}, none⟩ : Call).intrinsicRefusal? = none := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    have h1 : args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    have h2 : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    simp only [Call.intrinsicRefusal?, Call.intrinsicWriteRefusal?, Call.refusal?, h1, h2]
    rfl
  simp only [beginCall, hrd, hmis, href, hbv, htb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hR, vaTailTag, pure_bind, hbl]
  refine SelfS.bind (selfS_evalCallArgs cfg ha hρ args fun x hx =>
    ⟨(hargs x hx).1.2, (hargs x hx).2, hA x hx⟩) fun vs hvs => ?_
  refine SelfS.bind (selfS_intrExec hi hvs.1 (IA.getLast_argV hvs.2 hvl) fty cfg hbl) fun v hv => ?_
  subst hv
  rw [Equiv.Sim.MemIntrSite.callResult_unit hat, pure_bind]
  exact SelfS.pure rfl


/-- **`IntrCaseH`**: the memory-intrinsic case of `StepSimAOn .mem` under the memory-access
hypotheses, as stated in `UBFreeOracleIndepAStepMemAcc`. -/
theorem intrCaseH : IntrCaseH := by
  intro p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin hP A hA hA'
  have hm : Equiv.Corr.InF4L m :=
    Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p hs.1) hs.1 hs.2.1 hs.2.2.1
  have hfnL : fn ∈ m.funcs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)
  have hbL : b ∈ fn.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
  have hiL : i ∈ b.insts := List.mem_of_getElem? hin
  have hB := UBFreeOracleIndepAStepTriv.blockL4_of hm (Array.mem_of_getElem? hfn)
    (Array.mem_of_getElem? hb)
  have hiF := List.all_eq_true.mp hB.1 i hiL
  have hu := instUsesLoc_argv hm hfnL hbL hiL
  obtain ⟨hJ, hρ⟩ := jS_of_hyp hA hi
  obtain ⟨hJ', -⟩ := jS_of_hyp hA' hi'
  have hss := hr.addrs_eq
  rw [← hss] at hJ'
  refine fnSim_of_RSI (I := fun x => JS A (OpsBlk fr.env s.addrs) x.mem ∧ x.addrs = s.addrs) ?_ hl
    ⟨hJ, rfl⟩ ⟨hJ', hss.symm⟩ hr
  cases i with
  | call c =>
    letI : Who := Who.main
    have hvf : VolFalseC c := volFalseL_of_setting hs fn hfnL b hbL c hiL
    have hcL : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true := by
      simpa only [Equiv.Corr.instL4] using hiF
    have hci : ∃ i, c.callee = .intrinsic i := by rcases hP with h | h | h <;> exact ⟨_, h⟩
    have hargA : ∀ x ∈ c.args, ∀ l v, x.val = .loc l → fr.env[l]? = some v → VAvoid A v := by
      intro x hx
      obtain ⟨j, hj⟩ := hci
      refine EnvAvoidL.opd hA.env hu (t := x.ty) ?_
      simp only [Inst.opdTys, Call.opdTys, hj, List.nil_append, List.mem_map]
      exact ⟨x, hx, rfl⟩
    unfold fnStep
    simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hin]
    refine RSI.bind (selfS_beginCall_intr {} rfl m fn fr.env c _ hcL hP hvf hA.addrs hρ hargA)
      fun u w ⟨huw, hu1⟩ => ?_
    subst huw hu1
    exact RSI.pure rfl
  | _ => exact hP.elim

end Equiv.Whole.UBFreeOracleIndepAStepMem
