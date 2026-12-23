import Equiv.Whole.UBFreeOracleIndepAFnStep
import Equiv.Whole.UBFreeOracleIndepANoFragEnv

/-!
# A defined function's step keeps `NoFragAt`

`noFragFnStepCase_of` gives
`NoFragFnStepCase` from three reach invariants and one named hypothesis:

* `invOwn4_stmt` (`UBFreeOracleIndepARoute`'s (a)) and `auxReach_stmt`: the registers carry no address
  without provenance (`NoNoprov`, for `keeps_*`) and are owned (`VOwned`, for `takeJump_ok`);
* `BeginCallOwnCase`: `beginCall` at a defined or declared callee
  keeps every byte (`MemKeeps`);
* `NoFragIntrCase` (**named here**): `beginCall` at `llvm.memcpy`/`memmove`/`memset` keeps
  `NoFragAt A`. `copyRun_beginCall_intr` only gives `MemCopyOk`, whose fragment clause allows a
  fragment copied out of the argv blocks `A`; that the source avoids `A` is the no-argv-source
  argument (`EnvAvoidReach` with `argvUnused`), not proved here.

The arms (the walk is `UBFreeOracleIndepAFnStep.fnStep_case_of`):

| arm | memory | lemma |
|---|---|---|
| call, intrinsic | `NoFragAt` kept | `NoFragIntrCase` |
| call, defined/declared | `MemKeeps` (`beginCall`, `hideFrame`) | `BeginCallOwnCase`, `memKeeps_hideMem` |
| `alloca` | `charge` (`MemKeeps`), then `Mem.alloca` (contents unchanged) | `allocaStep_ok`, `Mem.alloca_eq_ok` |
| `load`, other non-call | kept | `keeps_load`, `keeps_exec` |
| `store` (`memTyL t`) | bytes of `IR.encode t v` (no fragment) | `fragRun_store` (`notFrag_encode`) |
| `br`/`condBr`/`switch` | kept | `takeJump_ok` |
| `ret` | `popFrame` (contents unchanged) | `leave_ret_ok`, `Mem.popFrame_eq_ok` |

`FragKeep mm mm'` (every byte of `mm'` is the byte of `mm` at the same place, or no fragment) is
the run relation for the store arm; `FragRun` is `.mem`'s `CopyRun` with it.

No circularity: `invOwn4_stmt` and `auxReach_stmt` are proved by their own inductions on `ReachL`
(`invOwn4_of_reach`, `auxReach_of_cases`), whose cases do not use `NoFragReach`.
-/

namespace Equiv.Whole.UBFreeOracleIndepANoFragFn

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole FVM.SemM
open Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepAOps
open Equiv.Whole.UBFreeOracleIndepAMem Equiv.Whole.UBFreeOracleIndepAFnStep
open Equiv.Whole.UBFreeOracleIndepANoFrag Equiv.Whole.UBFreeOracleIndepANoFragEnv
open Equiv.Whole.UBFreeOracleIndepB (NotFrag EnvAvoidL)

set_option autoImplicit false

/-! ## The byte relation of the store arm

`FragKeep` (with `fragKeep_refl`, `FragKeep.trans`) is in `UBFreeOracleIndepAEnvCase.lean`, in this
namespace: the environment step's `MemKeepsE` uses it too (`Libc.errnoStore`).
`noFragAt_fragKeep` is in `UBFreeOracleIndepANoFragEnv.lean`, in this namespace, for the same
reason. -/

/-- **A store at a memory type of F4** writes no fragment. -/
theorem fragKeep_storeVia {mm mm' : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (ht : Equiv.Corr.memTyL t = true) (h : mm.storeVia sp t p v a = .ok mm') : FragKeep mm mm' := by
  obtain ⟨b0, o0, rfl⟩ := UBFreeOracleIndepB.storeVia_ok_write h
  intro b o
  rw [Mem.byteAt_writeBytes]
  split
  · exact .inr (UBFreeOracleIndepB.notFrag_encode t ht v _ (List.getElem_mem _))
  · exact .inl rfl

/-- `popFrame` keeps every byte. -/
theorem noFragAt_popFrame {A : List BlockId} {mm mm' : Mem} (h : NoFragAt A mm)
    (hp : mm.popFrame = .ok mm') : NoFragAt A mm' := fun b hb k => by
  obtain ⟨_, _, -, -, -, -, hc, -⟩ := Mem.popFrame_eq_ok hp
  have := h b hb k
  unfold Mem.byteAt at this ⊢
  rw [hc]; exact this

/-- `Mem.alloca` keeps every byte (it only pushes a block and records it in the frame). -/
theorem noFragAt_alloca {A : List BlockId} {mm mm' : Mem} {size al c : Nat} {d : Bool} {p : Ptr}
    (h : NoFragAt A mm) (hal : mm.alloca size al d c = .ok (p, mm')) : NoFragAt A mm' := by
  obtain ⟨_, _, _, -, -, -, -, rfl⟩ := Mem.alloca_eq_ok hal
  exact h

/-! ## Runs that keep `FragKeep` -/

/-- **A run that writes no new fragment**: `CopyRun` (`UBFreeOracleIndepAMem.lean`) with
`FragKeep` in place of `MemCopyOk`. -/
def FragRun (a : Addrs) (mm : Mem) {α : Type} (x : M α) : Prop :=
  ∀ o s l r s₁, s.addrs = a → s.mem = mm → x.run o s = .ret l (r, s₁) →
    s₁.addrs = a ∧ FragKeep mm s₁.mem

namespace FragRun
variable {a : Addrs} {mm : Mem} {α β : Type}

theorem ofKeeps {P : α → Prop} {x : M α} (h : Keeps a mm P x) : FragRun a mm x :=
  fun o s l r s₁ ha hm hx =>
    let ⟨h1, h2, _⟩ := h o s l r s₁ ha hm hx
    ⟨h1, h2 ▸ fragKeep_refl _⟩

theorem bind' {x : M α} {f : α → M β} (hx : FragRun a mm x)
    (hf : ∀ v mm₁, FragKeep mm mm₁ → FragRun a mm₁ (f v)) : FragRun a mm (x >>= f) := by
  intro o s l r s₂ ha hm h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ha₁, hm₁⟩ := hx o s l₁ r₁ s₁ ha hm hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      cases h₂
      exact ⟨ha₁, hm₁⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      obtain ⟨h1, h2⟩ := hf v s₁.mem hm₁ o s₁ l₂ r s₂ ha₁ rfl h₂
      exact ⟨h1, hm₁.trans h2⟩

theorem keeps_bind' {Q : α → Prop} {x : M α} {f : α → M β} (hx : Keeps a mm Q x)
    (hf : ∀ v, Q v → FragRun a mm (f v)) : FragRun a mm (x >>= f) := by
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
      exact ⟨ha₁, hm₁ ▸ fragKeep_refl _⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hf v (hP v rfl) o s₁ l₂ r s₂ ha₁ hm₁ h₂

theorem get_bind' {k : St → M α}
    (hk : ∀ s : St, s.addrs = a → s.mem = mm → FragRun a mm (k s)) : FragRun a mm (get >>= k) := by
  intro o s l r s₁ h1 h2 hx
  rw [run_bind_ok (IR.run_get o s), T.prepend_nil] at hx
  exact hk s h1 h2 o s l r s₁ h1 h2 hx

theorem memWrite' (f : Mem → Except Outcome Mem) (h : ∀ mm', f mm = .ok mm' → FragKeep mm mm') :
    FragRun a mm (memWrite f : M Unit) := by
  intro o s l r s₁ ha hm hx
  rw [run_memWrite] at hx
  cases hf : f s.mem with
  | error e =>
    rw [hf] at hx; cases hx; exact ⟨ha, hm ▸ fragKeep_refl _⟩
  | ok mm' =>
    rw [hf] at hx; cases hx
    subst hm
    exact ⟨ha, h mm' hf⟩
end FragRun

section
variable [Who]

/-- **The `store` arm writes no fragment** (the walk of `copyRun_store`, with `FragKeep`). -/
theorem fragRun_store (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) {a : Addrs} {mm : Mem}
    (ρ : Env) (t : Ty) (v p : Opd) (al : Nat) (hmt : Equiv.Corr.memTyL t = true)
    (hv : Equiv.Corr.opdL4 v = true) (hp : Equiv.Corr.opdL4 p = true)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    FragRun a mm (do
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
  refine FragRun.get_bind' fun s _ _ => FragRun.keeps_bind' (Q := fun _ => True) ?_ fun x _ => ?_
  · split
    · exact Keeps.pure' trivial
    · exact Keeps.bind' (hO p hp) fun v hv => Keeps.bind' (keeps_asPtr hv) fun q _ =>
        Keeps.bind' (hR _ _ _) fun r _ => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_checkWrite _ _) (mkeeps_checkWrite _ _)
  refine FragRun.keeps_bind' (hO v hv) fun w _ => FragRun.keeps_bind' (hO p hp) fun u hu =>
    FragRun.keeps_bind' (keeps_asPtr hu) fun q _ => FragRun.keeps_bind' (hR _ _ _) fun r _ => ?_
  refine FragRun.bind' (FragRun.memWrite' _ fun mm' h => fragKeep_storeVia hmt h) fun _ mm₁ _ => ?_
  exact FragRun.ofKeeps (Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_poisonInits _) (mkeeps_poisonInits _))
        fun _ _ => Keeps.pure' (P := fun _ => True) trivial)

/-- **Every non-call F4 instruction writes no fragment**: `load` and the rest keep the memory,
`store` writes encoded bytes. -/
theorem fragRun_exec (cfg : SemCfg) (m : Module) (ha : Bool) (fn : Func) (l : Label)
    {a : Addrs} {mm : Mem}
    (ρ : Env) (i : Inst) (hi : Equiv.Corr.instL4 false ha i = true) (hc : ∀ c, i ≠ .call c)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    FragRun a mm (do
        let (ur, pz) ← checkInstEffect ρ i
        let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
        checkCasWrite ρ i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) := by
  by_cases hld : ∃ t p al vol md atm sp, i = .load t p al vol md atm sp
  · obtain ⟨t, p, al, vol, md, atm, sp, rfl⟩ := hld
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, Option.isNone_iff_eq_none] at hi
    obtain ⟨⟨⟨⟨⟨hmt, hp⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hi
    exact FragRun.ofKeeps (keeps_load cfg m fn l ρ t p al hmt hp hρ)
  by_cases hst : ∃ t v p al vol atm sp, i = .store t v p al vol atm sp
  · obtain ⟨t, v, p, al, vol, atm, sp, rfl⟩ := hst
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, Option.isNone_iff_eq_none] at hi
    obtain ⟨⟨⟨⟨⟨hmt, hv⟩, hp⟩, rfl⟩, rfl⟩, rfl⟩ := hi
    exact fragRun_store cfg m fn l ρ t v p al hmt hv hp hρ
  exact FragRun.ofKeeps (keeps_exec cfg m ha fn l ρ i hi hc
    (fun t p al vol md atm sp h => hld ⟨t, p, al, vol, md, atm, sp, h⟩)
    (fun t v p al vol atm sp h => hst ⟨t, v, p, al, vol, atm, sp, h⟩) hρ)

end

/-! ## The named hypothesis and the case -/

/-- **`beginCall` at an intrinsic keeps `NoFragAt A`** (named hypothesis). At a reached F4 frame
with no fragment outside `A`, an F4 call of `llvm.memcpy`/`memmove`/`memset` leaves no fragment
outside `A`. `memset` writes `i8`s; `memcpy`/`memmove` copy bytes whose source must avoid `A`
(`FragmentX` `argvUnused`); `copyRun_beginCall_intr` gives only `MemCopyOk`. The frame's
`EnvAvoidL A`, the table's `AddrsA A` and the call's membership in a block of `fn` (for
`funcL4`'s per-block `argvUnused`: `EnvAvoidL` exempts `@main`'s `argv` level) are premises: `noFragFnStepCase_of` supplies them from
`EnvAvoidReach` and `AddrsReach` (`UBFreeOracleIndepAStepMemAcc.lean`), whose own inductions do not
use `NoFragReach` (F4 loads are `memTyL`, so no pointer is read back from memory). -/
def NoFragIntrCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → UBFreeOracleIndepAStepMem.ArgvBlocks m f args A →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → NoFragAt A s.mem →
      UBFreeOracleIndepB.AddrsA A s.addrs →
      ∀ (fn : Func) (c : Call), m.funcs[fr.fn]? = some fn →
        (∃ b ∈ fn.blocks.toList, Inst.call c ∈ b.insts) → EnvAvoidL A fn fr.env →
        Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true → (∃ i, c.callee = .intrinsic i) →
        ∀ l r s', (haveI : Who := Who.main;
            (beginCall {} m fn fr.env c : M (CallTarget ⊕ Val))).run o s = .ret l (.ok r, s') →
          NoFragAt A s'.mem

/-- **`NoFragFnStepCase`**, from the reach invariants `invOwn4_stmt`, `auxReach_stmt`,
`BeginCallOwnCase` and the named `NoFragIntrCase`. -/
theorem noFragFnStepCase_of (hInv : invOwn4_stmt) (hAux : UBFreeOracleIndepAAux.auxReach_stmt)
    (hBC : BeginCallOwnCase) (hEA : UBFreeOracleIndepAStepMem.EnvAvoidReach)
    (hAA : UBFreeOracleIndepAStepMem.AddrsReach) (hIntr : NoFragIntrCase) : NoFragFnStepCase := by
  intro m f args o A hC hB fr st s hx hN l y s' hrun
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have hI : InvOwn4 (.exec (.fn fr) st, s) := by
    obtain ⟨p, file, hset, hst, hlib⟩ := id hC
    exact hInv p m file hset f args hst o hlib _ hx
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, hs1⟩ := func?_run h1
  rw [hs1] at hr1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, hs2⟩ := block?_run h2
  rw [hs2] at hr2
  clear hrun hr1 h1 h2
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  obtain ⟨hins, hterm⟩ := blockL4_of hm hfn (Array.mem_of_getElem? hb)
  have hG := UBFreeOracleIndepAAux.hG_of_globOk (hAux m f args o hC _ hx).2
    (fnCount (.fn fr :: st))
  have hρ := env_owned hI
  have hρN : ∀ (l : Nat) (w : Val), fr.env[l]? = some w → NoNoprov w :=
    fun l w hw => noNoprov_of_vLive (hρ l w hw).1
  dsimp only at hG
  split at hr2
  · rename_i c hc
    have hiL : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true :=
      List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
    obtain ⟨_, r, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    by_cases hci : ∃ i, c.callee = .intrinsic i
    · have hN3 := hIntr m f args o A hC hB fr st s hx hN (hAA m f args o A hC hB _ hx) fn c hfe
        ⟨_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb), List.mem_of_getElem? hc⟩
        (hEA m f args o A hC hB fr st s hx fn hfe) hiL hci _ _ _ h3
      obtain ⟨-, -, hr⟩ := copyRun_beginCall_intr {} rfl m fn fr.env c _ hiL hci hρN o s _ _ s3
        rfl rfl h3
      cases hr _ rfl
      dsimp only at h4; rw [run_pure] at h4; cases h4
      exact hN3
    · obtain ⟨tgt, rfl, hk3, -⟩ := hBC m f args o hC fr st s hx hI fn c hfe hiL
        (fun i h => hci ⟨i, h⟩) _ _ _ h3
      obtain ⟨-, -, hbv⟩ := attrs_of hm hfn
      dsimp only at h4
      split at h4
      · obtain ⟨_, _, s4, _, h5, h6⟩ := run_bind_ok_inv h4
        rw [Equiv.Sim.L.run_hideFrame hbv] at h5; cases h5
        obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h6
        cases retAttrs_run h7
        rw [run_pure] at h8; cases h8
        exact noFragAt_keeps hN (hk3.trans (UBFreeOracleIndepAFnStep.memKeeps_hideMem s3 true))
      · obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h4
        cases retAttrs_run h7
        rw [run_pure] at h8; cases h8
        exact noFragAt_keeps hN hk3
  · rename_i t cw count al sd hc
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.alloca t cw count al sd) = true :=
      List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, Bool.not_eq_true'] at hiL
    obtain ⟨⟨-, hcnt⟩, hsd⟩ := hiL
    subst hsd
    obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    rw [run_pure] at h4; cases h4
    obtain ⟨B, n, size, al', c, mm1, p, hch, hal, -⟩ := allocaStep_ok hcnt hρN h3
    exact noFragAt_alloca (noFragAt_keeps hN (memKeeps_charge hch)) hal
  · rename_i i hnc hna hc
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) i = true :=
      List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
    have hr3 : ((do
        let (ur, pz) ← checkInstEffect fr.env i
        let v ← i.exec fr.env ur ({} : SemCfg).fp (i.i2pSlice fn fr.blk) m.target
        checkCasWrite fr.env i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) >>= fun v =>
          (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) : M StepRes)).run o s
        = .ret l2 (.ok y, s') := by
      simpa only [bind_assoc, pure_bind] using hr2
    obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr3
    rw [run_pure] at h4; cases h4
    exact noFragAt_fragKeep hN
      (fragRun_exec {} m _ fn fr.blk fr.env i hiL (fun c h => hnc c h) hρN o s _ _ _ rfl rfl h3).2
  · obtain ⟨hpa, hra, -⟩ := attrs_of hm hfn
    split at hr2
    · rename_i j hj
      obtain ⟨_, cf, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      rw [run_pure] at h4; cases h4
      rw [hj] at hterm
      exact noFragAt_eq hN (takeJump_ok hρ hG hterm h3).1
    · rename_i c t e hc
      rw [hc] at hterm
      simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
      obtain ⟨⟨hco, ht⟩, he⟩ := hterm
      obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨ha3, hm3, -⟩ := keeps_opdEval (a := s.addrs) (mm := s.mem) hρN c
        (opdL4_of_opdL c hco) o s _ _ s3 rfl rfl h3
      obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      have hm4 : s4.mem = s3.mem := (mkeeps_asCond 1 _ cv0).run h5
      have ha4 : s4.addrs = s3.addrs := (Equiv.Ops.AddrsKeep.akeeps_asCond 1 _ cv0).run h5
      obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
      rw [run_pure] at h8; cases h8
      have e : s4.mem = s.mem := hm4.trans hm3
      have ea : s4.addrs = s.addrs := ha4.trans ha3
      rw [← e] at hρ; rw [← e, ← ea] at hG
      exact noFragAt_eq hN ((takeJump_ok hρ hG (by split <;> assumption) h7).1.trans e)
    · rename_i w c dflt cs hc
      rw [hc] at hterm
      simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
      obtain ⟨⟨hco, hjd⟩, hcs⟩ := hterm
      obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨ha3, hm3, -⟩ := keeps_opdEval (a := s.addrs) (mm := s.mem) hρN c
        (opdL4_of_opdL c hco) o s _ _ s3 rfl rfl h3
      obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      have hm4 : s4.mem = s3.mem := (mkeeps_asCond w _ cv0).run h5
      have ha4 : s4.addrs = s3.addrs := (Equiv.Ops.AddrsKeep.akeeps_asCond w _ cv0).run h5
      obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
      rw [run_pure] at h8; cases h8
      have hjj : Equiv.Corr.jumpL4 (((cs.find? (·.1 == cv)).map (·.2)).getD dflt) = true := by
        cases hf : cs.find? (·.1 == cv) with
        | none => simpa using hjd
        | some p => simpa using List.all_eq_true.mp hcs p (List.mem_of_find?_eq_some hf)
      have e : s4.mem = s.mem := hm4.trans hm3
      have ea : s4.addrs = s.addrs := ha4.trans ha3
      rw [← e] at hρ; rw [← e, ← ea] at hG
      exact noFragAt_eq hN ((takeJump_ok hρ hG hjj h7).1.trans e)
    · obtain ⟨-, hp⟩ := leave_ret_ok (varargs_of hm hfn) hpa hra hr2
      exact noFragAt_popFrame hN hp
    · rename_i op hc
      rw [hc] at hterm
      obtain ⟨_, v0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨-, hm3, -⟩ := keeps_opdEval (a := s.addrs) (mm := s.mem) hρN op hterm o s _ _ s3
        rfl rfl h3
      obtain ⟨_, v, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      rw [hra, checkAttrs_empty] at h5
      have hm4 : s4.mem = s3.mem := (UBFreeOracleIndepAReachResume.mfix_applyPoison v0).run h5
      obtain ⟨-, hp⟩ := leave_ret_ok (varargs_of hm hfn) hpa hra h6
      exact noFragAt_popFrame (noFragAt_eq hN (hm4.trans hm3)) hp
    · exact absurd hr2 (by simp [ub, SemM.run_throw])
    all_goals (rename_i hc; rw [hc] at hterm; simp [Equiv.Corr.termL4] at hterm)

/-! ## The assembly, with the open cases named -/

/-- **`NoFragReach` from the closed cases**: start (`noFragStartCase`), environment step
(`noFragEnvStepCase`) and function step (`noFragFnStepCase_of`), with the reach invariants and
the other cases (`NoFragIntrCase`, init, the two resumes) as premises.

Those cases are now proved: init and the two resumes in `UBFreeOracleIndepANoFragResume`
(`noFragReach_of`), `NoFragIntrCase` in `UBFreeOracleIndepANoFragIntr`. This is an intermediate
step of the assembly; consumers should cite
`UBFreeOracleIndepANoFragAll.noFragReach_of_inv`, which has no `UBFreeOracleIndepANoFrag` case open. -/
theorem noFragReach_of_open (hInv : invOwn4_stmt) (hAux : UBFreeOracleIndepAAux.auxReach_stmt)
    (hBC : BeginCallOwnCase) (hEA : UBFreeOracleIndepAStepMem.EnvAvoidReach)
    (hAA : UBFreeOracleIndepAStepMem.AddrsReach) (hIntr : NoFragIntrCase)
    (hI : NoFragInitCase) (hR : NoFragFnResumeCase) (hER : NoFragEnvResumeCase) :
    UBFreeOracleIndepAStepMem.NoFragReach :=
  noFragReach_of_cases hI (noFragFnStepCase_of hInv hAux hBC hEA hAA hIntr) noFragEnvStepCase hR hER

end Equiv.Whole.UBFreeOracleIndepANoFragFn
