import Equiv.Whole.UBFreeOracleIndepAMem
import Equiv.Whole.UBFreeOracleIndepAOps

/-!
# The runs of `fnStep`'s memory arms are copies

`UBFreeOracleIndepAMem.lean`
states the run-level relation `CopyRun` (`.ops`'s `Keeps` with the memory related by `MemCopyOk`
instead of kept equal). This file proves it for the runs of the three memory arms of `fnStep`
(`IR/Sem/Step.lean`) on F4 instructions, at `cfg.bulkLimit = none` (`SemCfg := {}`):

| arm | lemma | result |
|---|---|---|
| `load` (`instL4`: `memTyL t`) | `keeps_load` (memory kept: `Keeps`) | `IntV` (no pointer) |
| `store` (`instL4`: `memTyL t`) | `copyRun_store` (`Mem.storeVia`: `memCopyOk_storeVia`) | `unit` |
| any non-call F4 instruction | `copyRun_exec_vOwned` (the two above plus `.ops`'s `keeps_exec_vOwned`) | `VOwned` |
| `llvm.memcpy`/`memmove`/`memset` (`callL4`) | `copyRun_intrExec` (`Intrinsic.exec`), `copyRun_beginCall_intr` (`beginCall`'s intrinsic arm: `evalCallArgs`, `vaTailTag`, `callResult`) | `.inr unit` |

`invOwn4_fnStep_copy` turns a `CopyRun` fact whose results are `VOwned` into the `InvOwn4` step of
the arm that pushes the result (`invOwn4_pushReg`).

The leaves are `Fixes StG.mem` facts (`mkeeps_*`, the memory twins of `Equiv.Ops.AddrsKeep`'s
`akeeps_*`), combined with the `akeeps_*` through `Keeps.ofFixes`. The only memory writes are
`Mem.storeVia`, `Mem.memcpy`/`memmove`/`memset` and `maskCopied`, each a `MemCopyOk`
(`UBFreeOracleIndepAMem.lean`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepAFrame

set_option autoImplicit false

namespace Equiv.Whole.UBFreeOracleIndepAMem
variable [Who]
omit [Who] in
theorem mkeeps_ub {α : Type} (why : String) : Fixes StG.mem (ub why : M α) := Fixes.throw' _
attribute [local semwalk] mkeeps_ub
theorem mkeeps_checkEffect (p : PPtr) (n : Nat) (w d : Bool) : Fixes StG.mem (checkEffect p n w d : M _) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_checkEffect
theorem mkeeps_checkRead (p : PPtr) (n : Nat) : Fixes StG.mem (checkRead p n : M _) := by
  unfold checkRead; semwalk (disch := rfl)
theorem mkeeps_checkWrite (p : PPtr) (n : Nat) : Fixes StG.mem (checkWrite p n : M _) := by
  unfold checkWrite; semwalk (disch := rfl)
theorem mkeeps_resolveR (p : PPtr) (n al : Nat) (c : Bool) : Fixes StG.mem (p.resolveR n al c : M _) := by
  unfold PPtr.resolveR; semwalk (disch := rfl)
theorem mkeeps_poisonInits (z : Option InitPz) : Fixes StG.mem (poisonInits z : M Unit) := by
  unfold poisonInits; split
  · exact Fixes.pure' _
  · split <;> semwalk (disch := rfl)

namespace Keeps
variable {a : Addrs} {mm : Mem} {α : Type}
omit [Who] in
theorem ofFixes {x : M α} (ha : Fixes StG.addrs x) (hm : Fixes StG.mem x) :
    Keeps a mm (fun _ => True) x := fun o s l r s₁ h1 h2 hx =>
  ⟨(ha.run hx).trans h1, (hm.run hx).trans h2, fun _ _ => trivial⟩
omit [Who] in
theorem get_bind' {P : α → Prop} {k : St → M α}
    (hk : ∀ s : St, s.addrs = a → s.mem = mm → Keeps a mm P (k s)) : Keeps a mm P (get >>= k) := by
  intro o s l r s₁ h1 h2 hx
  rw [run_bind_ok (IR.run_get o s), T.prepend_nil] at hx
  exact hk s h1 h2 o s l r s₁ h1 h2 hx
end Keeps

omit [Who] in
theorem Keeps.memRead' {a : Addrs} {mm : Mem} {α : Type} {P : α → Prop} (f : Mem → Except Outcome α)
    (h : ∀ v, f mm = .ok v → P v) : Keeps a mm P (memRead f : M α) := by
  unfold memRead
  exact Keeps.bind' Keeps.getMem' fun m hm => by subst hm; exact Keeps.liftExcept' _ h

theorem IntV.noPtrTop {v : Val} (h : IntV v) : Equiv.Sim.InstrF3.NoPtrTop v := by
  cases h with
  | int => trivial
  | agg => trivial
  | vec vs hv => intro w hw q hq; subst hq; cases hv _ hw

theorem keeps_load (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) {a : Addrs} {mm : Mem}
    (ρ : Env) (t : Ty) (p : Opd) (al : Nat) (hmt : Equiv.Corr.memTyL t = true) (hp : Equiv.Corr.opdL4 p = true)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    Keeps a mm IntV (do
        let (ur, pz) ← checkInstEffect ρ (.load t p al false {} none {})
        let v ← (Inst.load t p al false {} none {}).exec ρ ur cfg.fp ((Inst.load t p al false {} none {}).i2pSlice fn l) m.target
        checkCasWrite ρ (.load t p al false {} none {}) v
        poisonInits pz
        nosyncLate m (.load t p al false {} none {})
        pure v : M Val) := by
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
      bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
  have hO := keeps_opdEval (a := a) (mm := mm) hρ p hp
  have hR : ∀ q n al, Keeps a mm (fun _ => True) (PPtr.resolveR q n al : M (PPtr × Nat)) :=
    fun q n al => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_resolveR q n al false) (mkeeps_resolveR q n al false)
  refine Keeps.get_bind' fun s _ _ => ?_
  refine Keeps.bind' (Q := fun _ => True) ?_ fun x _ => ?_
  · split
    · exact Keeps.pure' trivial
    · exact Keeps.bind' hO fun v hv => Keeps.bind' (keeps_asPtr hv) fun q _ =>
        Keeps.bind' (hR _ _ _) fun r _ => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_checkRead _ _) (mkeeps_checkRead _ _)
  · refine Keeps.bind' hO fun v hv => Keeps.bind' (keeps_asPtr hv) fun q _ =>
        Keeps.bind' (hR _ _ _) fun r _ => ?_
    have hL : ∀ bar, Keeps a mm IntV (do
        let v ← memRead fun mm => (mm.maskUnread r.fst x.fst).loadViaUB bar { } t r.fst r.snd
        ({ } : ValMd).apply v : M Val) := fun bar =>
      Keeps.bind' (Keeps.memRead' _ fun v hv => intV_loadViaUB hmt hv) fun v hv => by
        rw [Equiv.Sim.InstrF3.apply_empty v hv.noPtrTop]; exact Keeps.pure' hv
    refine Keeps.bind' (Q := IntV) ?_ fun v hv => ?_
    · split
      · exact Keeps.get_bind' fun _ _ _ => hL _
      · exact hL _
    · exact Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_poisonInits _) (mkeeps_poisonInits _))
        fun _ _ => Keeps.pure' hv

namespace CopyRun
variable {a : Addrs} {mm : Mem} {α β : Type}
omit [Who] in
theorem ofKeeps {P : α → Prop} {x : M α} (h : Keeps a mm P x) : CopyRun a mm P x :=
  fun o s l r s₁ ha hm hx =>
    let ⟨h1, h2, h3⟩ := h o s l r s₁ ha hm hx
    ⟨h1, h2 ▸ memCopyOk_refl _, h3⟩
omit [Who] in
theorem bind' {P : β → Prop} {Q : α → Prop} {x : M α} {f : α → M β} (hx : CopyRun a mm Q x)
    (hf : ∀ v mm₁, MemCopyOk mm mm₁ → Q v → CopyRun a mm₁ P (f v)) : CopyRun a mm P (x >>= f) := by
  intro o s l r s₂ ha hm h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ha₁, hm₁, hP⟩ := hx o s l₁ r₁ s₁ ha hm hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      cases h₂
      exact ⟨ha₁, hm₁, fun _ h' => by cases h'⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      obtain ⟨h1, h2, h3⟩ := hf v s₁.mem hm₁ (hP v rfl) o s₁ l₂ r s₂ ha₁ rfl h₂
      exact ⟨h1, hm₁.trans h2, h3⟩
omit [Who] in
theorem keeps_bind' {P : β → Prop} {Q : α → Prop} {x : M α} {f : α → M β} (hx : Keeps a mm Q x)
    (hf : ∀ v, Q v → CopyRun a mm P (f v)) : CopyRun a mm P (x >>= f) := by
  intro o s l r s₂ ha hm h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ha₁, hm₁, hP⟩ := hx o s l₁ r₁ s₁ ha hm hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      cases h₂
      exact ⟨ha₁, hm₁ ▸ memCopyOk_refl _, fun _ h' => by cases h'⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hf v (hP v rfl) o s₁ l₂ r s₂ ha₁ hm₁ h₂
omit [Who] in
theorem get_bind' {P : α → Prop} {k : St → M α}
    (hk : ∀ s : St, s.addrs = a → s.mem = mm → CopyRun a mm P (k s)) : CopyRun a mm P (get >>= k) := by
  intro o s l r s₁ h1 h2 hx
  rw [run_bind_ok (IR.run_get o s), T.prepend_nil] at hx
  exact hk s h1 h2 o s l r s₁ h1 h2 hx
omit [Who] in
theorem mono {P Q : α → Prop} {x : M α} (h : CopyRun a mm P x) (hPQ : ∀ v, P v → Q v) :
    CopyRun a mm Q x := fun o s l r s₁ ha hm hx =>
  let ⟨h1, h2, h3⟩ := h o s l r s₁ ha hm hx
  ⟨h1, h2, fun v hv => hPQ v (h3 v hv)⟩
omit [Who] in
theorem memWrite' (f : Mem → Except Outcome Mem) (h : ∀ mm', f mm = .ok mm' → MemCopyOk mm mm') :
    CopyRun a mm (fun _ => True) (memWrite f : M Unit) := by
  intro o s l r s₁ ha hm hx
  unfold memWrite at hx
  rw [SemM.run_bind, run_getMem] at hx
  simp only [T.ret_bind, T.prepend_nil] at hx
  cases hf : f s.mem with
  | error e =>
    rw [hf] at hx
    simp only [liftExcept_error] at hx
    cases hx; exact ⟨ha, hm ▸ memCopyOk_refl _, fun _ h' => by cases h'⟩
  | ok mm' =>
    rw [hf] at hx
    simp only [liftExcept_ok, pure_bind, setMem_mem] at hx
    have : (modify (·.setMem mm') : M Unit).run o s = .ret [] (.ok (), s.setMem mm') := rfl
    rw [this] at hx; cases hx
    subst hm
    exact ⟨ha, h mm' hf, fun _ _ => trivial⟩
end CopyRun

theorem copyRun_store (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) {a : Addrs} {mm : Mem}
    (ρ : Env) (t : Ty) (v p : Opd) (al : Nat) (hmt : Equiv.Corr.memTyL t = true)
    (hv : Equiv.Corr.opdL4 v = true) (hp : Equiv.Corr.opdL4 p = true)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    CopyRun a mm (· = Val.unit) (do
        let (ur, pz) ← checkInstEffect ρ (.store t v p al false none {})
        let w ← (Inst.store t v p al false none {}).exec ρ ur cfg.fp ((Inst.store t v p al false none {}).i2pSlice fn l) m.target
        checkCasWrite ρ (.store t v p al false none {}) w
        poisonInits pz
        nosyncLate m (.store t v p al false none {})
        pure w : M Val) := by
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
      bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
  have hO := keeps_opdEval (a := a) (mm := mm) hρ
  have hR : ∀ q n al, Keeps a mm (fun _ => True) (PPtr.resolveR q n al : M (PPtr × Nat)) :=
    fun q n al => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_resolveR q n al false) (mkeeps_resolveR q n al false)
  refine CopyRun.get_bind' fun s _ _ => CopyRun.keeps_bind' (Q := fun _ => True) ?_ fun x _ => ?_
  · split
    · exact Keeps.pure' trivial
    · exact Keeps.bind' (hO p hp) fun v hv => Keeps.bind' (keeps_asPtr hv) fun q _ =>
        Keeps.bind' (hR _ _ _) fun r _ => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_checkWrite _ _) (mkeeps_checkWrite _ _)
  refine CopyRun.keeps_bind' (hO v hv) fun w _ => CopyRun.keeps_bind' (hO p hp) fun u hu =>
    CopyRun.keeps_bind' (keeps_asPtr hu) fun q _ => CopyRun.keeps_bind' (hR _ _ _) fun r _ => ?_
  refine CopyRun.bind' (CopyRun.memWrite' _ fun mm' h => memCopyOk_storeVia hmt h) fun _ mm₁ _ _ => ?_
  exact CopyRun.ofKeeps (Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_poisonInits _) (mkeeps_poisonInits _))
        fun _ _ => Keeps.pure' rfl)

open Equiv.Whole.UBFreeOracleIndepAFrame (BlkLive FrameOwns) in
theorem copyRun_exec_vOwned (cfg : SemCfg) (m : Module) (ha : Bool) (fn : Func) (l : Label)
    {a : Addrs} {mm : Mem}
    (ρ : Env) (i : Inst) (hi : Equiv.Corr.instL4 false ha i = true) (hc : ∀ c, i ≠ .call c) {d : Nat}
    (hρ : ∀ (l : Nat) (w : Val), ρ[l]? = some w → VOwned mm d w)
    (hG : ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), a.globals[g]? = some p ∧ p.blk = b) →
      BlkLive mm b ∧ ∀ i, FrameOwns mm i b → i < d) :
    CopyRun a mm (VOwned mm d) (do
        let (ur, pz) ← checkInstEffect ρ i
        let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
        checkCasWrite ρ i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) := by
  have hρ' : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v :=
    fun l w hw => noNoprov_of_vLive (hρ l w hw).1
  by_cases hld : ∃ t p al vol md atm sp, i = .load t p al vol md atm sp
  · obtain ⟨t, p, al, vol, md, atm, sp, rfl⟩ := hld
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, Option.isNone_iff_eq_none] at hi
    obtain ⟨⟨⟨⟨⟨hmt, hp⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hi
    exact CopyRun.ofKeeps ((keeps_load cfg m fn l ρ t p al hmt hp hρ').mono fun _ h => h.vOwned)
  by_cases hst : ∃ t v p al vol atm sp, i = .store t v p al vol atm sp
  · obtain ⟨t, v, p, al, vol, atm, sp, rfl⟩ := hst
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, Option.isNone_iff_eq_none] at hi
    obtain ⟨⟨⟨⟨⟨hmt, hv⟩, hp⟩, rfl⟩, rfl⟩, rfl⟩ := hi
    refine (copyRun_store cfg m fn l ρ t v p al hmt hv hp hρ').mono fun _ h => ?_
    subst h
    exact vOwned_of_noLeaf .unit fun q hq => by cases hq
  exact CopyRun.ofKeeps (keeps_exec_vOwned cfg m ha fn l ρ i hi hc
    (fun t p al vol md atm sp h => hld ⟨t, p, al, vol, md, atm, sp, h⟩)
    (fun t v p al vol atm sp h => hst ⟨t, v, p, al, vol, atm, sp, h⟩) hρ hG)

omit [Who] in
theorem invOwn4_fnStep_copy {fr : FnFrame} {st : List CallFrame} {s s' : St} {x : M Val}
    {o : Orc} {l : List Event} {w : Val}
    (h : InvOwn4 (.exec (.fn fr) st, s))
    (hx : CopyRun s.addrs s.mem (VOwned s.mem (fnCount (.fn fr :: st))) x)
    (hr : x.run o s = .ret l (.ok w, s')) :
    InvOwn4 (.exec (.fn { fr with pc := fr.pc + 1, env := fr.env.push w }) st, s') :=
  let ⟨_, hk, hw⟩ := hx o s l (.ok w) s' rfl rfl hr
  invOwn4_pushReg h hk (hw w rfl)

attribute [local semwalk] mkeeps_ub mkeeps_checkEffect mkeeps_checkRead mkeeps_checkWrite mkeeps_resolveR mkeeps_poisonInits
omit [Who] in
theorem mkeeps_throwIllFormed {α : Type} (w : String) : Fixes StG.mem (throwIllFormed w : M α) := Fixes.throw' _
omit [Who] in
theorem mkeeps_unsupported {α : Type} (w : String) : Fixes StG.mem (unsupported w : M α) := Fixes.throw' _
attribute [local semwalk] mkeeps_throwIllFormed mkeeps_unsupported
omit [Who] in
theorem mkeeps_asInt (w : Nat) (v : Val) : Fixes StG.mem (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; semwalk (disch := rfl)
omit [Who] in
theorem mkeeps_getDefined {w : Nat} (why : String) (x : PVal w) : Fixes StG.mem (x.getDefined why : M _) := by
  unfold PVal.getDefined; semwalk (disch := rfl)
omit [Who] in
theorem mkeeps_liftExcept {α : Type} (e : Except Outcome α) : Fixes StG.mem (IR.liftExcept e : M α) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> semwalk (disch := rfl)
omit [Who] in
theorem mkeeps_getMem : Fixes StG.mem (getMem : M Mem) := by
  unfold getMem; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_liftExcept mkeeps_getMem
omit [Who] in
theorem mkeeps_memRead {α : Type} (f : Mem → Except Outcome α) : Fixes StG.mem (memRead f : M α) := by
  unfold memRead; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_liftExcept mkeeps_memRead
theorem mkeeps_fixedOf (b : BlockId) : Fixes StG.mem (LHeap.access ‹Who› (CReq.fixedOf b) : M _) := by
  simp only [access_mem, memAccess]; semwalk (disch := rfl)
theorem mkeeps_liveOf (b : BlockId) : Fixes StG.mem (LHeap.access ‹Who› (CReq.liveOf b) : M _) := by
  simp only [access_mem, memAccess]; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_asInt mkeeps_getDefined mkeeps_fixedOf mkeeps_liveOf
theorem mkeeps_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) : Fixes StG.mem (checkR p n a acc : M _) := by
  unfold checkR; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_checkR
theorem mkeeps_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes StG.mem (checkAtomicWrite p n : M _) := by
  unfold checkAtomicWrite; semwalk (disch := rfl)
theorem mkeeps_copyOverlapUB (d s : PPtr) (n : Nat) : Fixes StG.mem (copyOverlapUB d s n : M Unit) := by
  unfold copyOverlapUB; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_checkAtomicWrite mkeeps_copyOverlapUB
theorem mkeeps_volatileBulk (vb : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    Fixes StG.mem (volatileBulk vb i d s n : M Unit) := by
  unfold volatileBulk; semwalk (disch := rfl)
theorem mkeeps_volatileAfter (vb : Bool) : Fixes StG.mem (volatileAfter vb : M Unit) := by
  unfold volatileAfter; semwalk (disch := rfl)
theorem mkeeps_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) : Fixes StG.mem (checkInlineRanges i d s n : M Unit) := by
  unfold checkInlineRanges; semwalk (disch := rfl)
theorem mkeeps_memLen (w : Nat) (v : Val) : Fixes StG.mem (memLen w v : M Nat) := by
  unfold memLen; semwalk (disch := rfl)
theorem mkeeps_immBool (v : Val) : Fixes StG.mem (immBool v : M Bool) := by
  unfold immBool; semwalk (disch := rfl)
theorem mkeeps_resolvePd (p : PPtr) (n : Nat) : Fixes StG.mem (p.resolveP n : M PPtr) := by
  unfold PPtr.resolveP; semwalk (disch := rfl)
end Equiv.Whole.UBFreeOracleIndepAMem
namespace Equiv.Whole.UBFreeOracleIndepAMem
variable [Who]
attribute [local semwalk] mkeeps_ub mkeeps_checkEffect mkeeps_checkRead mkeeps_checkWrite mkeeps_resolveR mkeeps_poisonInits
  mkeeps_throwIllFormed mkeeps_unsupported mkeeps_asInt mkeeps_getDefined mkeeps_liftExcept mkeeps_getMem mkeeps_memRead
  mkeeps_fixedOf mkeeps_liveOf mkeeps_checkR mkeeps_checkAtomicWrite mkeeps_copyOverlapUB
theorem mkeeps_fixedR (p : PPtr) : Fixes StG.mem (p.fixedR : M _) := by
  unfold PPtr.fixedR; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_fixedR
theorem mkeeps_applyLeaf (md : ValMd) (v : Val) : Fixes StG.mem (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_applyLeaf
theorem mkeeps_applyPoison (md : ValMd) (v : Val) : Fixes StG.mem (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_applyPoison
theorem mkeeps_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes StG.mem (p.resolveP n c : M PPtr) := by
  unfold PPtr.resolveP; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_resolveP
theorem mkeeps_byvalForbidden (p : Ptr) (n al : Nat) : Fixes StG.mem (byvalForbidden p n al : M Bool) := by
  unfold byvalForbidden; simp only [checkForeign_mem, pure_bind]; semwalk (disch := rfl)
theorem mkeeps_storeBackRead (p : Ptr) (n : Nat) : Fixes StG.mem (storeBackRead p n : M (List Nat)) := by
  unfold storeBackRead; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_byvalForbidden mkeeps_storeBackRead
theorem mkeeps_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes StG.mem (checkDerefBytes what attr p n : M Unit) := by
  unfold checkDerefBytes; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_checkDerefBytes
theorem mkeeps_checkDeref (what : String) (deref orNull : Nat) (v : Val) (as : List ParamAttrs) (pend : Bool) :
    Fixes StG.mem (checkDeref what deref orNull v as pend : M Val) := by
  unfold checkDeref; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_checkDeref
theorem mkeeps_byvalBytes (p : PPtr) (n al : Nat) (ur : List Nat) :
    Fixes StG.mem (LHeap.access ‹Who› (CReq.byvalBytes p n al ur) : M _) := by
  simp only [access_mem, memAccess]; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_byvalBytes
theorem mkeeps_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes StG.mem (abiCheck what as need p : M ArgPre) := by
  unfold abiCheck; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_abiCheck
theorem mkeeps_foldlM {γ δ : Type} {f : γ → δ → M γ} (hf : ∀ a b, Fixes StG.mem (f a b)) :
    ∀ (l : List δ) (a : γ), Fixes StG.mem (l.foldlM f a)
  | [], _ => Fixes.pure' _
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact Fixes.bind (hf a b) fun c => mkeeps_foldlM hf l c
theorem mkeeps_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val) (pend : Bool) :
    Fixes StG.mem (checkAttrsAll what as md v pend : M Val) := by
  unfold checkAttrsAll
  refine Fixes.bind (Fixes.forIn_list (fun _ _ => by semwalk (disch := rfl))) fun _ => ?_
  refine Fixes.bind (mkeeps_foldlM (fun _ _ => by semwalk (disch := rfl)) _ _) fun _ => ?_
  semwalk (disch := rfl)
attribute [local semwalk] mkeeps_checkAttrsAll
theorem mkeeps_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes StG.mem (checkAbi what as v : M _) := by
  unfold checkAbi; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_checkAbi
theorem mkeeps_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes StG.mem (checkArg what as v : M ArgPre) := by
  unfold checkArg; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_checkArg
theorem mkeeps_checkStoreBacks : ∀ xs : List ArgPre, Fixes StG.mem (checkStoreBacks xs : M _)
  | [] => by unfold checkStoreBacks; semwalk (disch := rfl)
  | .val _ :: xs => by have ih := mkeeps_checkStoreBacks xs; unfold checkStoreBacks; semwalk (disch := rfl)
  | .copy .. :: xs => by have ih := mkeeps_checkStoreBacks xs; unfold checkStoreBacks; semwalk (disch := rfl)
  | .storeBack .. :: xs => by have ih := mkeeps_checkStoreBacks xs; unfold checkStoreBacks; semwalk (disch := rfl)
  | .refused _ :: xs => by have ih := mkeeps_checkStoreBacks xs; unfold checkStoreBacks; semwalk (disch := rfl)
theorem mkeeps_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, Fixes StG.mem (raiseRefused pend xs : M _)
  | [] => by unfold raiseRefused; semwalk (disch := rfl)
  | .val _ :: xs => by have ih := mkeeps_raiseRefused pend xs; unfold raiseRefused; semwalk (disch := rfl)
  | .copy .. :: xs => by have ih := mkeeps_raiseRefused pend xs; unfold raiseRefused; semwalk (disch := rfl)
  | .storeBack .. :: xs => by have ih := mkeeps_raiseRefused pend xs; unfold raiseRefused; semwalk (disch := rfl)
  | .refused _ :: _ => by unfold raiseRefused; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_checkStoreBacks mkeeps_raiseRefused
attribute [local semwalk] mkeeps_volatileBulk mkeeps_volatileAfter mkeeps_checkInlineRanges mkeeps_memLen mkeeps_immBool mkeeps_resolvePd mkeeps_checkAtomicWrite
theorem mkeeps_asPtr (v : Val) : Fixes StG.mem (v.asPtr : M PPtr) := by
  unfold Val.asPtr; semwalk (disch := rfl)
attribute [local semwalk] mkeeps_asPtr
omit [Who] in
theorem CopyRun.fix_bind {a : Addrs} {mm : Mem} {α β : Type} {P : β → Prop} {x : M α} {f : α → M β}
    (ha : Fixes StG.addrs x) (hm : Fixes StG.mem x) (hf : ∀ v, CopyRun a mm P (f v)) :
    CopyRun a mm P (x >>= f) :=
  CopyRun.keeps_bind' (Keeps.ofFixes ha hm) fun v _ => hf v
omit [Who] in
theorem CopyRun.fix {a : Addrs} {mm : Mem} {α : Type} {x : M α}
    (ha : Fixes StG.addrs x) (hm : Fixes StG.mem x) : CopyRun a mm (fun _ => True) x :=
  CopyRun.ofKeeps (Keeps.ofFixes ha hm)
omit [Who] in
theorem CopyRun.pure' {a : Addrs} {mm : Mem} {α : Type} {P : α → Prop} {v : α} (h : P v) :
    CopyRun a mm P (pure v : M α) := CopyRun.ofKeeps (Keeps.pure' h)
omit [Who] in
theorem CopyRun.throw_bind {a : Addrs} {mm : Mem} {α β : Type} {P : β → Prop} (e : Outcome)
    {f : α → M β} : CopyRun a mm P ((throw e : M α) >>= f) :=
  CopyRun.keeps_bind' (Q := fun _ => False) (Keeps.throw' e) fun _ h => h.elim
theorem copyRun_accessCopy {a : Addrs} {mm : Mem} (move : Prop) [Decidable move] (d s : PPtr) (n : Nat)
    {vol : Bool} :
    CopyRun a mm (fun _ => True) (LHeap.access ‹Who› (CReq.copy move d s n vol) : M Unit) := by
  rw [access_mem, memAccess_copy]
  split
  · exact CopyRun.memWrite' _ fun _ h => memCopyOk_memmove h
  · exact CopyRun.memWrite' _ fun _ h => memCopyOk_memcpy h
theorem copyRun_accessMaskCopied {a : Addrs} {mm : Mem} (d s : PPtr) (ur : List Nat) :
    CopyRun a mm (fun _ => True) (LHeap.access ‹Who› (CReq.maskCopied d s ur) : M Unit) := by
  rw [access_mem, memAccess_maskCopied]
  exact CopyRun.memWrite' _ fun _ h => by cases h; exact memCopyOk_maskCopied _ _ _ _
theorem copyRun_accessMemset {a : Addrs} {mm : Mem} (d : PPtr) (v : PVal 8) (n : Nat) {vol : Bool} :
    CopyRun a mm (fun _ => True) (LHeap.access ‹Who› (CReq.memset d v n vol) : M Unit) := by
  rw [access_mem, memAccess_memset]
  exact CopyRun.memWrite' _ fun _ h => memCopyOk_memset h
macro "cr_step" : tactic =>
  `(tactic| refine CopyRun.fix_bind (by semwalk (disch := rfl)) (by semwalk (disch := rfl)) fun _ => ?_)

omit [Who] in
theorem CopyRun.throw' {a : Addrs} {mm : Mem} {α : Type} {P : α → Prop} (e : Outcome) :
    CopyRun a mm P (throw e : M α) := CopyRun.ofKeeps (Keeps.throw' e)

/-- **The run of `llvm.memcpy`/`memmove`/`memset`** without the interpreter cap (`bulk = none`,
`cfg = {}`) is a copy (`CopyRun`) and returns `unit` when it returns. -/
theorem copyRun_intrExec {a : Addrs} {mm : Mem} (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) (hb : cfg.bulkLimit = none) (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset) :
    CopyRun a mm (· = Val.unit) (Intrinsic.exec i args fty cfg : M Val) := by
  rcases hi with rfl | rfl | rfl
  · match args with
    | [d, s, n, vol] =>
      simp only [Intrinsic.exec]
      cr_step; cr_step
      split
      · simp only [pure_bind, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        cr_step; cr_step; cr_step; cr_step; cr_step; cr_step
        split
        · cr_step; cr_step
          refine CopyRun.bind' (copyRun_accessCopy _ _ _ _) fun _ mm₁ _ _ => ?_
          cr_step
          split
          · cr_step; exact CopyRun.pure' rfl
          · refine CopyRun.bind' (copyRun_accessMaskCopied _ _ _) fun _ mm₂ _ _ => ?_
            cr_step; exact CopyRun.pure' rfl
        · refine CopyRun.bind' (copyRun_accessCopy _ _ _ _) fun _ mm₁ _ _ => ?_
          cr_step
          simp only [List.isEmpty_nil, ↓reduceIte]
          cr_step; exact CopyRun.pure' rfl
      · exact CopyRun.throw_bind _
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [Intrinsic.exec]; exact CopyRun.throw' _
  · match args with
    | [d, s, n, vol] =>
      simp only [Intrinsic.exec]
      cr_step; cr_step
      split
      · simp only [pure_bind, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        cr_step; cr_step; cr_step; cr_step; cr_step; cr_step
        split
        · cr_step; cr_step
          refine CopyRun.bind' (copyRun_accessCopy _ _ _ _) fun _ mm₁ _ _ => ?_
          cr_step
          split
          · cr_step; exact CopyRun.pure' rfl
          · refine CopyRun.bind' (copyRun_accessMaskCopied _ _ _) fun _ mm₂ _ _ => ?_
            cr_step; exact CopyRun.pure' rfl
        · refine CopyRun.bind' (copyRun_accessCopy _ _ _ _) fun _ mm₁ _ _ => ?_
          cr_step
          simp only [List.isEmpty_nil, ↓reduceIte]
          cr_step; exact CopyRun.pure' rfl
      · exact CopyRun.throw_bind _
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [Intrinsic.exec]; exact CopyRun.throw' _
  · match args with
    | [d, v, n, vol] =>
      simp only [Intrinsic.exec]
      cr_step; cr_step
      split
      · simp only [pure_bind, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        cr_step; cr_step; cr_step; cr_step
        split
        · cr_step; cr_step
          refine CopyRun.bind' (copyRun_accessMemset _ _ _) fun _ mm₁ _ _ => ?_
          exact CopyRun.pure' rfl
        · cr_step
          refine CopyRun.bind' (copyRun_accessMemset _ _ _) fun _ mm₁ _ _ => ?_
          exact CopyRun.pure' rfl
      · exact CopyRun.throw_bind _
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [Intrinsic.exec]; exact CopyRun.throw' _

/-- `checkArg` at a call site without attributes (`callL4`) gives a plain value. -/
theorem keeps_checkArg_plain {a : Addrs} {mm : Mem} (what : String) (v : Val) :
    Keeps a mm (fun x => ∃ w, x = ArgPre.val w) (checkArg what [{}, {}] v : M ArgPre) := by
  unfold checkArg
  refine Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_checkAttrsAll _ _ _ _ _) (mkeeps_checkAttrsAll _ _ _ _ _))
    fun w _ => ?_
  unfold checkAbi
  have h0 : ([{}, {}] : List ParamAttrs).any (·.abiAction) = false := rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  rw [argPre_eq_val (by decide)]
  exact Keeps.pure' ⟨_, rfl⟩

/-- The check pass of the arguments of an F4 call without attributes. -/
theorem keeps_checkCallArgs_plain {a : Addrs} {mm : Mem} {ρ : Env}
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {}) →
      Keeps a mm (fun pre => ∃ vs : List Val, pre = vs.map ArgPre.val)
        (checkCallArgs ρ [] i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact Keeps.pure' ⟨[], rfl⟩
  | i, ⟨t, o, at'⟩ :: as, h => by
    obtain ⟨ho, hat⟩ := h _ List.mem_cons_self
    simp only at ho hat; subst hat
    unfold checkCallArgs
    rw [show ([] : List ParamAttrs).getD i {} = {} from rfl]
    refine Keeps.bind' (keeps_opdEval hρ o ho) fun v _ => ?_
    refine Keeps.bind' (keeps_checkArg_plain _ v) fun x hx => ?_
    refine Keeps.bind' (keeps_checkCallArgs_plain hρ (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun xs hxs => ?_
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨ws, rfl⟩ := hxs
    exact Keeps.pure' ⟨w :: ws, rfl⟩

/-- `evalCallArgs` of an F4 intrinsic call (no attributes, no charge, no pending refusal). -/
theorem keeps_evalCallArgs_plain {a : Addrs} {mm : Mem} (cfg : SemCfg) {ρ : Env}
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) (args : List Arg)
    (h : ∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {}) :
    Keeps a mm (fun _ => True) (evalCallArgs cfg 0 ρ [] 0 args none : M (List Val)) := by
  unfold evalCallArgs
  refine Keeps.bind' (keeps_checkCallArgs_plain hρ 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind, Equiv.Sim.L.raiseRefused_vals, pure_bind,
    chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals]
  exact Keeps.pure' trivial

/-- **`beginCall` at an F4 memory-intrinsic call** (`callL4`: `llvm.memcpy`/`memmove`/`memset`, no
attributes, not `tail`) without the interpreter cap: a copy, whose result is the inline value
`unit`. -/
theorem copyRun_beginCall_intr {a : Addrs} {mm : Mem} (cfg : SemCfg) (hb : cfg.bulkLimit = none)
    (m : Module) (fn : Func) (ρ : Env) (c : Call) (ha : Bool) (hc : Equiv.Corr.callL4 ha c = true)
    (hci : ∃ i, c.callee = .intrinsic i)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    CopyRun a mm (· = .inr Val.unit) (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨i, hci⟩ := hci
  subst hci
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
    hR, vaTailTag, pure_bind, hb]
  refine CopyRun.keeps_bind' (keeps_evalCallArgs_plain cfg hρ args fun x hx =>
    ⟨(hargs x hx).1.2, (hargs x hx).2⟩) fun vs _ => ?_
  refine CopyRun.bind' (copyRun_intrExec i vs fty cfg hb hi) fun v mm₁ _ hv => ?_
  subst hv
  rw [Equiv.Sim.MemIntrSite.callResult_unit hat, pure_bind]
  exact CopyRun.pure' rfl

/-! ## Rule 6 -/

/-- A `call void @llvm.memset.p0.i64(ptr %0, i8 %1, i64 %2, i1 false)` site, as `callL4` admits it. -/
def memsetCallEx : Call :=
  { callee := .intrinsic .memset, fty := { params := [.ptr 0, .int 8, .int 64, .int 1], ret := .void },
    args := [⟨.ptr 0, .loc 0, {}⟩, ⟨.int 8, .loc 1, {}⟩, ⟨.int 64, .loc 2, {}⟩,
      ⟨.int 1, .const (.int 1 0), {}⟩] }

/-- Instance: `copyRun_beginCall_intr` at the memset site, `cfg = {}`, every premise closed. -/
example (a : Addrs) (mm : Mem) (m : Module) (fn : Func) :
    CopyRun a mm (· = .inr Val.unit) (beginCall {} m fn #[] memsetCallEx : M (CallTarget ⊕ Val)) :=
  copyRun_beginCall_intr {} rfl m fn #[] memsetCallEx true (by decide) ⟨_, rfl⟩
    (fun _ _ h => by simp at h)

/-- Mutation: the same site marked `tail` is outside `callL4`, so `hc` fails (an intrinsic `tail`
call is not in F4; `callOkD4`'s `memIntrNoTail`). -/
example : Equiv.Corr.callL4 true { memsetCallEx with tail := .tail } = false := by decide

end Equiv.Whole.UBFreeOracleIndepAMem
