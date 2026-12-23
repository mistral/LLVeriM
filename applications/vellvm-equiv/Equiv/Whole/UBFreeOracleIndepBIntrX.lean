import Equiv.Whole.UBFreeOracleIndepBShares
import Equiv.Whole.UBFreeOracleIndepBInit
import Equiv.Whole.UBFreeOracleIndepBAddrs
import Equiv.Whole.UBFreeOracleIndepBEnvStdio

/-!
# Oracle independence (B): the memory intrinsics' run

`intrExec_ok : IntrExecVF`: `Intrinsic.exec` of `llvm.memcpy`/`llvm.memmove`/`llvm.memset` on
arguments that avoid `A`, whose `isvolatile` is `i1 0` (`VolFalseC`), keeps the renaming
invariant `MemJ A` and returns a value that avoids `A`, at a configuration without the interpreter
cap (`cfg.bulkLimit = none`; the final theorem runs at `SemCfg := {}`).

The run is the plain path: pointer resolution (`resolveP`), the non-volatile `volatileBulk` and
`volatileAfter`, the inline-range check, the effect checks (`checkRead`, `checkEffect`), the copy or
fill (`LHeap.access`, through `BulkLeafStmt` leaves on EnvStdio's public lemmas),
`poisonInits` and `maskCopied`. It discharges the intrinsic arm of `beginCall_at`
(`UBFreeOracleIndepBCtl.beginCall_ok_nocap`).
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

section
variable [Who]

/-- **The run of a non-volatile memory intrinsic keeps `MemJ A`** without the interpreter cap
(`cfg.bulkLimit = none`), on an `isvolatile` argument `i1 0`, the only one `beginCall`'s
`VolFalseC` premise admits. -/
def IntrExecVF : Prop :=
  ∀ (cfg : SemCfg) (A : List BlockId) (i : Intrinsic) (args : List Val) (fty : FnTy),
    cfg.bulkLimit = none → (i = .memcpy ∨ i = .memmove ∨ i = .memset) → (∀ v ∈ args, VAvoid A v) →
    args.getLast? = some (.int 1 (.val 0)) →
    SelfA A (VAvoid A) (Intrinsic.exec i args fty cfg : M Val)

variable {A : List BlockId}

/-! ## Leaves of the plain path (copies of share I's private lemmas, on EnvStdio's public ones) -/

omit [Who] in
theorem X.unmarkedInits_blind (s : St) (p : PPtr) (n : Nat) :
    (St.blind s).unmarkedInits p n = s.unmarkedInits p n := by
  unfold StG.unmarkedInits
  rw [show (St.blind s).accessFree = s.accessFree from rfl]
  split
  · rfl
  · cases p with
    | val q =>
      simp only [St.accessVerdict_eq, accessVerdictIn_blind]
      cases accessVerdictIn s q n false true with
      | error e => rfl
      | ok r => cases r with
        | none => rfl
        | some t => rfl
    | _ => rfl

omit [Who] in
theorem X.noneRead_blind (s : St) (q : Ptr) (n : Nat) :
    (St.blind s).noneRead q n = s.noneRead q n := by
  unfold StG.noneRead
  simp only [St.accessVerdict_eq]
  rw [accessVerdictIn_blind,
    show (St.blind s).relaxNone = St.blind s.relaxNone from rfl, accessVerdictIn_blind]
  cases accessVerdictIn s q n false true with
  | error e =>
    cases accessVerdictIn s.relaxNone q n false true with
    | error e' => rfl
    | ok r => rfl
  | ok r => rfl

omit [Who] in
theorem X.readInits_blind (s : St) (p : PPtr) (n : Nat) :
    (St.blind s).readInits p n = s.readInits p n := by
  unfold StG.readInits
  cases p with
  | val q =>
    simp only [X.noneRead_blind, X.unmarkedInits_blind,
      show (St.blind s).relaxNone = St.blind s.relaxNone from rfl,
      show (St.blind s).accessFree = s.accessFree from rfl, HeapReg.recsOf_mem,
      show (St.blind s).mem = Mem.blind s.mem from rfl, meta?_blind]
    split
    · rfl
    · cases s.noneRead q n with
      | none => rfl
      | some why =>
        simp only
        cases s.relaxNone.unmarkedInits (.val q) n with
        | some z => rfl
        | none => cases s.mem.meta? q.blk <;> rfl
  | _ => exact X.unmarkedInits_blind s _ n

omit [Who] in
theorem X.selfR_checkRead (p : PPtr) (n : Nat) :
    SelfR (MemJ A) (checkRead p n : M (List Nat × Option InitPz)) := by
  unfold checkRead
  refine SelfR.get_bind (fun s => by rw [X.readInits_blind]) fun s => ?_
  exact SelfR.bind (selfR_checkEffect p n false true) fun _ => SelfR.pure' _

omit [Who] in
theorem X.selfR_poisonInits (z : Option InitPz) : SelfR (MemJ A) (poisonInits z : M Unit) := by
  unfold poisonInits
  split
  · exact SelfR.pure' _
  · split
    · exact SelfR.pure' _
    · exact SelfR.ub' _

omit [Who] in
theorem X.selfA_asPtr {v : Val} (hv : VAvoid A v) : SelfA A (PAvoid A) (v.asPtr : M PPtr) := by
  cases hv with
  | ptr p hp => exact SelfA.pure' hp
  | _ => exact RSI.throw _

omit [Who] in
theorem X.selfA_resolveP {p : PPtr} (hp : PAvoid A p) (n : Nat) :
    SelfA A (PAvoid A) (p.resolveP n : M PPtr) := by
  unfold PPtr.resolveP PPtr.resolveR
  split
  · exact absurd rfl (hp.2 _ _ _ _)
  all_goals
    simp only [pure_bind]
    exact SelfA.pure' hp

omit [Who] in
theorem X.selfR_asInt (w : Nat) (v : Val) : SelfR (MemJ A) (v.asInt w : M (PVal w)) := by
  unfold Val.asInt
  split
  · split
    · exact SelfR.pure' _
    · exact SelfR.throwIllFormed' _
  · exact SelfR.throwIllFormed' _

omit [Who] in
theorem X.selfR_memLen (w : Nat) (v : Val) : SelfR (MemJ A) (memLen w v : M Nat) := by
  unfold memLen
  refine SelfR.bind (X.selfR_asInt w v) fun x => ?_
  unfold PVal.getDefined
  split
  · exact SelfR.bind (SelfR.pure' _) fun _ => SelfR.pure' _
  · exact SelfR.bind (SelfR.ub' _) fun _ => SelfR.pure' _

omit [Who] in
theorem X.immBool_false : (immBool (.int 1 (.val 0)) : M Bool) = pure false := by
  simp [immBool, Val.asInt]

theorem X.volatileBulk_false (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    (volatileBulk false i d s n : M Unit) = pure () := by
  simp [volatileBulk]

omit [Who] in
theorem X.volatileAfter_false : (volatileAfter false : M Unit) = pure () := by
  simp [volatileAfter]

theorem X.checkInlineRanges_ne (i : Intrinsic) (hi : i ≠ .memcpyInline) (d s : PPtr) (n : Nat) :
    (checkInlineRanges i d s n : M Unit) = pure () := by
  unfold checkInlineRanges; split
  · exact absurd rfl hi
  · rfl

omit [Who] in
theorem X.maskCopied_sameW {m m' : Mem} (hr : AddrRen m m') (hJ : MemJ A m) (hJ' : MemJ A m')
    (d s : PPtr) (ur : List Nat) :
    SameW A (.ok (m.maskCopied d s ur)) (.ok (m'.maskCopied d s ur)) := by
  unfold Mem.maskCopied
  split
  · exact .inr ⟨_, _, rfl, rfl, hr.maskUnread _ _, hJ.maskUnread _ _, hJ'.maskUnread _ _⟩
  · exact .inr ⟨_, _, rfl, rfl, hr, hJ, hJ'⟩

theorem X.selfR_maskCopied (d s : PPtr) (ur : List Nat) :
    SelfR (MemJ A) (LHeap.access ‹Who› (CReq.maskCopied d s ur) : M Unit) := by
  rw [access_mem]
  exact SelfR.memWrite' (writeBlind_of_sameW fun m m' hr hJ hJ' => X.maskCopied_sameW hr hJ hJ' d s ur)

theorem X.selfR_copy (move : Prop) [Decidable move] {d s : PPtr} (hd : PAvoid A d) (hs : PAvoid A s)
    (n : Nat) : SelfR (MemJ A) (LHeap.access ‹Who› (CReq.copy move d s n) : M Unit) := by
  rw [access_mem, memAccess_copy]
  split
  · exact SelfR.memWrite' (bulkLeaf A d s n .poison hd hs).2.1
  · exact SelfR.memWrite' (bulkLeaf A d s n .poison hd hs).1

theorem X.selfR_memset {d : PPtr} (hd : PAvoid A d) (v : PVal 8) (n : Nat) :
    SelfR (MemJ A) (LHeap.access ‹Who› (CReq.memset d v n) : M Unit) := by
  rw [access_mem, memAccess_memset]
  exact SelfR.memWrite' (bulkLeaf A d d n v hd hd).2.2

omit [Who] in
theorem X.unsupported_bind {α β : Type} {Q : β → Prop} (w : String) {f : α → M β} :
    SelfA A Q ((unsupported w : M α) >>= f) := SelfA.throw_bind _

/-- The plain path of a copy, after the checks. -/
theorem X.selfA_copyTail (move : Prop) [Decidable move] {d s : PPtr} (hd : PAvoid A d)
    (hs : PAvoid A s) (n : Nat) :
    SelfA A (VAvoid A) (do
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
  · refine SelfA.bindR (X.selfR_checkRead _ _) fun r => ?_
    refine SelfA.bindR (SelfR.discard (selfR_checkEffect _ _ _ _)) fun _ => ?_
    refine SelfA.bindR (X.selfR_copy move hd hs n) fun _ => ?_
    refine SelfA.bindR (X.selfR_poisonInits _) fun _ => ?_
    split
    · exact SelfA.pure' .unit
    · exact SelfA.bindR (X.selfR_maskCopied _ _ _) fun _ => SelfA.pure' .unit
  · refine SelfA.bindR (X.selfR_copy move hd hs n) fun _ => ?_
    refine SelfA.bindR (X.selfR_poisonInits _) fun _ => ?_
    exact SelfA.pure' .unit

/-- The plain path of `memcpy`/`memmove`/`memset` (no interpreter cap: `cfg.bulkLimit = none`).
-/
theorem intrExec_ok : IntrExecVF := by
  intro cfg A i args fty hb hi hargs hvol
  match args, hargs, hvol with
  | [d, s, n, vol], hargs, hvol =>
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hvol
    subst hvol
    rcases hi with rfl | rfl | rfl
    · simp only [Intrinsic.exec]
      have hd : VAvoid A d := hargs d (by simp)
      have hs : VAvoid A s := hargs s (by simp)
      refine SelfA.bind' (X.selfA_asPtr hd) fun d hd => SelfA.bind' (X.selfA_asPtr hs) fun s hs => ?_
      split
      · simp only [pure_bind, X.immBool_false]
        refine SelfA.bindR (X.selfR_memLen _ _) fun n => ?_
        refine SelfA.bind' (X.selfA_resolveP hd n) fun d hd => ?_
        refine SelfA.bind' (X.selfA_resolveP hs n) fun s hs => ?_
        simp only [X.volatileBulk_false, X.checkInlineRanges_ne Intrinsic.memcpy (by decide), pure_bind,
          X.volatileAfter_false, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        exact X.selfA_copyTail _ hd hs n
      · exact SelfA.throw_bind _
    · simp only [Intrinsic.exec]
      have hd : VAvoid A d := hargs d (by simp)
      have hs : VAvoid A s := hargs s (by simp)
      refine SelfA.bind' (X.selfA_asPtr hd) fun d hd => SelfA.bind' (X.selfA_asPtr hs) fun s hs => ?_
      split
      · simp only [pure_bind, X.immBool_false]
        refine SelfA.bindR (X.selfR_memLen _ _) fun n => ?_
        refine SelfA.bind' (X.selfA_resolveP hd n) fun d hd => ?_
        refine SelfA.bind' (X.selfA_resolveP hs n) fun s hs => ?_
        simp only [X.volatileBulk_false, X.checkInlineRanges_ne Intrinsic.memmove (by decide), pure_bind,
          X.volatileAfter_false, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        exact X.selfA_copyTail _ hd hs n
      · exact SelfA.throw_bind _
    · simp only [Intrinsic.exec]
      have hd : VAvoid A d := hargs d (by simp)
      have hv : VAvoid A s := hargs s (by simp)
      refine SelfA.bind' (X.selfA_asPtr hd) fun d hd => ?_
      refine SelfA.bindR (X.selfR_asInt 8 s) fun v => ?_
      split
      · simp only [pure_bind, X.immBool_false]
        refine SelfA.bindR (X.selfR_memLen _ _) fun n => ?_
        refine SelfA.bind' (X.selfA_resolveP hd n) fun d hd => ?_
        simp only [X.volatileBulk_false, pure_bind, X.volatileAfter_false, hb, Option.any_none,
          Bool.false_eq_true, ↓reduceIte]
        split
        · refine SelfA.bindR (SelfR.discard (selfR_checkEffect _ _ _ _)) fun _ => ?_
          exact SelfA.bindR (X.selfR_memset hd v n) fun _ => SelfA.pure' .unit
        · exact SelfA.bindR (X.selfR_memset hd v n) fun _ => SelfA.pure' .unit
      · exact SelfA.throw_bind _
  | [], _, _ | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ | _ :: _ :: _ :: _ :: _ :: _, _, _ =>
    rcases hi with rfl | rfl | rfl <;> exact RSI.throw _

end
end Equiv.Whole.UBFreeOracleIndepB
