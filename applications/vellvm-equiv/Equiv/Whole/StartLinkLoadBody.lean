import Equiv.Whole.StartLinkGenericArm
import Equiv.Whole.StartLinkLoadStorePair
import Equiv.Whole.UBFreeOracleIndepBMemJ
import Equiv.Whole.UBFreeOracleIndepAStepMemLoadCase

/-!
# The `load` arm's body under the renaming (option (4)): the statement

The `load` arm (`MemCase QLoad`, StartLinkStepMem) is split in two:

* **`loadBody_stmt`** (this file): F4's plain `load` body, `Inst.exec … []` on
  the fast path (`StartLinkGenericArm.RRAt.instBody_load`), is related by `VR c` at a pinned
  `StRen` pair, given `ByteReadOk` at the pointer the operand evaluates to. Route: `rr_opdEval_np`
  (StartLinkRelCtlStep), `rr_asPtr`, `resolveR` is the identity at `.val`/`.poison` (`.noprov` is
  excluded by `rr_asPtr`'s relation), `vol = false`, the bar (`addrBarSet` or `[]`, independent
  per side), `access_mem`/`memAccess_loadB` then `RRAt.memRead` with `MemRen.loadViaUB_pair`
  (StartLinkLoadStorePair), and `ValMd.apply {}` is `pure` on a decoded F4 value
  (`Equiv.Sim.InstrF3.apply_empty`, `UBFreeOracleIndepAStepMem.noPtrTop_decode`;
  `renVal` keeps `NoPtrTop`).
* **the glue** (StartLinkLoadArm): `MemCase QLoad` from `loadBody_stmt`,
  `stepSim_of_body`, `accessFree_pair` and `byteReadReach_stmt RdLoad` (whose read-site
  hypothesis is the one `hrd` below has).

A `Prop`; nothing assumes it except the glue. No `sorry`.

**Proved** below (`loadBody`; `[propext, Classical.choice, Quot.sound]`). The operand
evaluation and `asPtr` keep the state (`opdEval_keep`: an F4 constant is memory-blind,
`kt_eval_keep`; `asPtr_run`), so `RRAt.bind_keep` runs the rest at the same pinned `sU`/`sL` and
hands `hrd` the unlinked operand run; `resolveR` is `pure` off `.noprov` (`resolveR_notNoprov`);
`rrAt_loadTail` is the read (`MemRen.loadViaUB_pair`) and `ValMd.apply {}` on both sides
(`noPtrTop_loadViaUB`, `noPtrTop_renVal`).
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkLoadBody
open Equiv.Whole.StartLinkRelCtlStep (VR TopNP)
set_option autoImplicit false

/-- **`loadBody_stmt`**: at `StRen`-related states (with any side invariant `I` the step keeps),
F4's plain `load t p al` (`instL4`: `memTyL t`, `opdL4 p`, not volatile, `md = {}`, not atomic,
`sp = {}`) in an environment and its renaming, with no unread bytes (`accessFree`'s fast path), is
related by `VR c`, given: the registers hold no `.noprov` pointer at the top (`hnp`, from
`TopNPReachU_stmt`), the operand's globals are below `c.g` (`opdG`, from `Func.wf`), and
`ByteReadOk` at every `.val` pointer the unlinked operand evaluates to at `sU` (`hrd`, from
`byteReadReach_stmt RdLoad`). -/
def loadBody_stmt : Prop :=
  ∀ (I : StartLinkRel.SInv) (c : Cut) (k : Off) (δ : Nat) (startFn : FnId) (oU oL : Orc)
    (fn : Func) (l : Label) (tU tL : Target) (ρ : Env) (t : Ty) (p : Opd) (al : Nat)
    (Z : List (BlockId × Nat)) (sU sL : St),
    Equiv.Corr.memTyL t = true → Equiv.Corr.opdL4 p = true → opdG c.g p = true →
    (∀ (n : Nat) (v : Val), ρ[n]? = some v → TopNP v) →
    StRen c k δ Z startFn sU sL → I Z sU sL →
    (∀ (q : Ptr) (l' : List Event) (s1 : St),
      (haveI : Who := Who.main; (p.eval ρ : M Val)).run oU sU = .ret l' (.ok (.ptr (.val q)), s1) →
      ByteReadOk c.ren Z sU.mem sL.mem q t.storeSize) →
    letI : Who := Who.main
    RRAt I c k δ startFn oU oL (VR c)
      (Inst.exec ρ (.load t p al false {} none {}) [] ({} : SemCfg).fp
        (Inst.i2pSlice fn l (.load t p al false {} none {})) tU : M Val)
      (Inst.exec (ρ.map (renVal c.ren)) (.load t p al false {} none {}) [] ({} : SemCfg).fp
        (Inst.i2pSlice fn l (.load t p al false {} none {})) tL : M Val) Z sU sL

/-! ## The proof -/

section
variable {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **A bind whose first step keeps both states**: the continuation runs at the same pinned
states and `Z`, and learns the unlinked first step's run. -/
theorem RRAt.bind_keep {α β γ ε : Type} {Rv : α → β → Prop} {Rw : γ → ε → Prop} {x : M α}
    {y : M β} {f : α → M γ} {g : β → M ε} {Z : List (BlockId × Nat)} {sU sL : St}
    (hx : RRAt I c k δ startFn oU oL Rv x y Z sU sL)
    (hkU : ∀ l a t, x.run oU sU = .ret l (.ok a, t) → t = sU)
    (hkL : ∀ l b t, y.run oL sL = .ret l (.ok b, t) → t = sL)
    (hf : ∀ a b l, Rv a b → x.run oU sU = .ret l (.ok a, sU) →
      RRAt I c k δ startFn oU oL Rw (f a) (g b) Z sU sL) :
    RRAt I c k δ startFn oU oL Rw (x >>= f) (y >>= g) Z sU sL := by
  constructor
  · intro l r t h
    cases hxr : x.run oU sU with
    | div d => rw [SemM.run_bind_div hxr] at h; cases h
    | ret l1 p =>
      obtain ⟨r1, t1⟩ := p
      obtain ⟨Z1, r1', t1', hy, hR, hs1, hI1⟩ := hx.1 l1 r1 t1 hxr
      cases r1 with
      | error e =>
        cases r1' with
        | ok _ => exact hR.elim
        | error e' =>
          rw [SemM.run_bind_error hxr] at h; cases h
          exact ⟨Z1, _, _, SemM.run_bind_error hy, hR, hs1, hI1⟩
      | ok a =>
        cases r1' with
        | error _ => exact hR.elim
        | ok b =>
          obtain rfl := hkU _ _ _ hxr
          obtain rfl := hkL _ _ _ hy
          rw [SemM.run_bind_ok hxr] at h
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret h
          obtain ⟨Z2, r2, t2, hg, hR2, hs2, hI2⟩ := (hf a b l1 hR hxr).1 l2 r t h2
          exact ⟨Z2, r2, t2, by rw [SemM.run_bind_ok hy, hg]; rfl, hR2, hs2, hI2⟩
  · intro d h
    cases hxr : x.run oU sU with
    | div d0 =>
      rw [SemM.run_bind_div hxr] at h; cases h
      exact SemM.run_bind_div (hx.2 _ hxr)
    | ret l1 p =>
      obtain ⟨r1, t1⟩ := p
      obtain ⟨Z1, r1', t1', hy, hR, hs1, hI1⟩ := hx.1 l1 r1 t1 hxr
      cases r1 with
      | error e => rw [SemM.run_bind_error hxr] at h; cases h
      | ok a =>
        cases r1' with
        | error _ => exact hR.elim
        | ok b =>
          obtain rfl := hkU _ _ _ hxr
          obtain rfl := hkL _ _ _ hy
          rw [SemM.run_bind_ok hxr] at h
          obtain ⟨d', h2, rfl⟩ := StartLinkRel.T_prepend_eq_div h
          rw [SemM.run_bind_ok hy, (hf a b l1 hR hxr).2 d' h2]; rfl
end

section
variable [Who]

/-- **An F4 operand's evaluation keeps the state.** -/
theorem opdEval_keep (ρ : Env) (p : Opd) (h4 : Equiv.Corr.opdL4 p = true) (o : Orc) (s : St)
    (l : List Event) (v : Val) (t : St) (h : (p.eval ρ : M Val).run o s = .ret l (.ok v, t)) :
    t = s := by
  cases p with
  | loc n =>
    cases hv : ρ[n]? with
    | some w => rw [Opd.eval_loc hv, SemM.run_pure] at h; cases h; rfl
    | none => simp only [Opd.eval, hv, throwIllFormed] at h; cases h
  | const cst =>
    rw [Opd.eval_const] at h
    have hk := (UBFreeOracleIndepB.kt_eval_keep (· = s) cst
      (UBFreeOracleIndepB.cblind_of_constL4 cst h4)).run (o := o) (s := s) rfl
    rw [h] at hk; exact hk

omit [Who] in
theorem noPtrTop_renVal (ren : BlockId → BlockId) (v : Val) (hv : Equiv.Sim.InstrF3.NoPtrTop v) :
    Equiv.Sim.InstrF3.NoPtrTop (renVal ren v) := by
  cases v with
  | ptr q => exact hv.elim
  | vec vs =>
    rw [renVal_vec]
    intro w hw q hq
    simp only [List.mem_map] at hw
    obtain ⟨w0, hw0, rfl⟩ := hw
    cases w0 <;> simp at hq
    exact hv _ hw0 _ rfl
  | _ => simp [Equiv.Sim.InstrF3.NoPtrTop]

omit [Who] in
/-- `asPtr` returns only on a pointer, which it returns, and keeps the state. -/
theorem asPtr_run (v : Val) (o : Orc) (s : St) (l : List Event) (q : PPtr) (t : St)
    (h : (Val.asPtr v : M PPtr).run o s = .ret l (.ok q, t)) : v = .ptr q ∧ t = s := by
  cases v with
  | ptr q' => rw [Val.asPtr_ptr, SemM.run_pure] at h; cases h; exact ⟨rfl, rfl⟩
  | _ => simp only [Val.asPtr, throwIllFormed] at h; cases h

omit [Who] in
theorem resolveR_notNoprov (p : PPtr) (hp : ∀ a r s st, p ≠ .noprov a r s st) (n al : Nat) :
    (p.resolveR n al : M (PPtr × Nat)) = pure (p, al) := by
  cases p with
  | val q => rfl
  | noprov a r s st => exact absurd rfl (hp a r s st)
  | poison => rfl

end

section
variable [Who]

omit [Who] in
theorem exRel_load (ren : BlockId → BlockId) (a : Except Outcome Val)
    (h : ∀ v, a = .ok v → Equiv.Sim.InstrF3.NoPtrTop v) :
    ExRel (fun v v' => v' = renVal ren v ∧ Equiv.Sim.InstrF3.NoPtrTop v) a (renVal ren <$> a) := by
  cases a with
  | error e => rfl
  | ok v => exact ⟨rfl, h v rfl⟩

omit [Who] in
theorem noPtrTop_loadViaUB {t : Ty} (hmt : Equiv.Corr.memTyL t = true) (mm : Mem)
    (bar : List (Nat × Nat)) (p : PPtr) (a : Nat) (v : Val)
    (hv : mm.loadViaUB bar {} t p a = .ok v) : Equiv.Sim.InstrF3.NoPtrTop v := by
  obtain ⟨bs, rfl⟩ := UBFreeOracleIndepB.loadViaU_ok_decode
    (UBFreeOracleIndepB.loadViaU_of_loadViaUB_ok hv)
  exact UBFreeOracleIndepAStepMem.noPtrTop_decode t hmt bs

variable {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- The read and the metadata, at a pointer that is not `.noprov`, at independent bars. -/
theorem rrAt_loadTail {t : Ty} (hmt : Equiv.Corr.memTyL t = true) (q : PPtr) (a : Nat)
    (barU barL : List (Nat × Nat)) {Z : List (BlockId × Nat)} {sU sL : St}
    (hS : StRen c k δ Z startFn sU sL) (hI : I Z sU sL)
    (hrd : ∀ q', q = .val q' → ByteReadOk c.ren Z sU.mem sL.mem q' t.storeSize) :
    RRAt I c k δ startFn oU oL (VR c)
      (do let v ← memRead fun mm => (mm.maskUnread q []).loadViaUB barU {} t q a
          ({} : ValMd).apply v : M Val)
      (do let v ← memRead fun mm => (mm.maskUnread (renPPtr c.ren q) []).loadViaUB barL {} t
            (renPPtr c.ren q) a
          ({} : ValMd).apply v : M Val) Z sU sL := by
  refine RRAt.bind (Rv := fun v v' => v' = renVal c.ren v ∧ Equiv.Sim.InstrF3.NoPtrTop v)
    (RRAt.memRead ?_ hS hI) fun v v' Z' t1 t1' hv hs1 hI1 => ?_
  · rw [hS.mem.loadViaUB_pair t q a barU barL hrd]
    refine exRel_load c.ren _ fun v hv => ?_
    simp only [Mem.maskUnread_nil] at hv
    exact noPtrTop_loadViaUB hmt _ _ _ _ _ hv
  · obtain ⟨rfl, hv⟩ := hv
    rw [Equiv.Sim.InstrF3.apply_empty v hv,
      Equiv.Sim.InstrF3.apply_empty _ (noPtrTop_renVal c.ren v hv)]
    exact RRAt.pure rfl hs1 hI1

end

/-- **`loadBody_stmt`, proved.** -/
theorem loadBody : loadBody_stmt := by
  intro I c k δ startFn oU oL fn l tU tL ρ t p al Z sU sL hmt h4 hG hnp hS hI hrd
  letI : Who := Who.main
  simp only [Inst.exec, Bool.false_eq_true, ↓reduceIte, pure_bind, access_mem, memAccess_loadB]
  refine RRAt.bind_keep
    (StartLinkRelCtlStep.rr_opdEval_np rfl hnp p h4 hG Z sU sL hS hI)
    (fun l a t h => opdEval_keep ρ p h4 _ _ _ _ _ h)
    (fun l a t h => opdEval_keep _ p h4 _ _ _ _ _ h) fun v v' l hv hrun => ?_
  obtain ⟨rfl, hv⟩ := hv
  refine RRAt.bind_keep (StartLinkRelCtlStep.rr_asPtr v hv Z sU sL hS hI)
    (fun _ _ _ h => (asPtr_run _ _ _ _ _ _ h).2) (fun _ _ _ h => (asPtr_run _ _ _ _ _ _ h).2)
    fun q q' l2 hq hrun2 => ?_
  obtain ⟨rfl, hq⟩ := hq
  obtain rfl := (asPtr_run _ _ _ _ _ _ hrun2).1
  have hq' : ∀ a r s st, renPPtr c.ren q ≠ .noprov a r s st := by
    intro a r s st h
    cases q with
    | val _ => cases h
    | noprov a' r' s' st' => exact hq a' r' s' st' rfl
    | poison => cases h
  rw [resolveR_notNoprov q hq, resolveR_notNoprov _ hq']
  simp only [pure_bind]
  have hrd' : ∀ q', q = .val q' → ByteReadOk c.ren Z sU.mem sL.mem q' t.storeSize := by
    intro q' e; subst e; exact hrd q' l sU hrun
  cases hb : t.readsAddrBits
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact rrAt_loadTail hmt q _ [] [] hS hI hrd'
  · simp only [↓reduceIte]
    exact RRAt.get_bind (rrAt_loadTail hmt q _ _ _ hS hI hrd')

end Equiv.Whole.StartLinkLoadBody
