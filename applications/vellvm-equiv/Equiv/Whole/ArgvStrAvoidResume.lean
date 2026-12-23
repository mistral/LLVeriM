import Equiv.Whole.ArgvStrAvoidCases
import Equiv.Whole.UBFreeOracleIndepBResume

/-!
# The L-side half of the `argv` lock: a result returning to a function frame

`FnResumeCase` (`ArgvStrAvoid`): `fnResume m fr (.ret v)` (`IR/Sem/Step.lean:1334`) keeps `StrAvAt`.

| step of `fnResume` | premise | how `StrAvAt` is kept |
|---|---|---|
| `releaseCopies fr.copyCharge` | `copyCharge = 0` (`FrameF4`) | `pure ()` |
| `m.func? fr.fn` | a lookup | no `.ok` run if missing |
| `if fr.tail then hideFrame fn ρ false` | no `byval` parameter (`byvalFree_of_avCtx`) | `St.hideMem` changes only the `hidden`/`noModRef` flags (`EscKeep`) |
| `callResult` | `R.callResult_plain`: three `applyPoison {}` | reads only; a pointer leaf is kept or poisoned (`rets_checkAttrsAll_off`) |
| `fr.k = .inst` | not `invoke` (`FrameF4`) | the new register `w` is `ValOff`, `callArgs := []` |
| `.unwind e` | excluded by `StrShape.noUnwind` | none |

The caller's shape is the named premise `ResumeShapeStmt` (every reached `.ret r (.fn fr :: st)` has
`UBFreeOracleIndepB.FrameF4 fr`), proved by a second `ReachL` induction as the A route's
`UBFreeOracleIndepAStack.resumeF4_of_reach`. The address table is kept by `akeeps_fnResume`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.UBFreeOracleIndepB (FrameF4 applyLeaf_empty_int' applyLeaf_empty_ptr)

/-! ## The caller's shape (named premise) -/

/-- **A reached return goes to an F4-shaped caller** (`UBFreeOracleIndepB.FrameF4`: not an
`invoke`, a call site without attributes or metadata, arguments without attributes, no `byval` copy
charged, empty callee return and late attributes). F6 calls are `callL5`-shaped (no attributes or
metadata) and F6 callees have no parameter or return attributes (`FactsF6.hA_of_inF6`). -/
def ResumeShapeStmt : Prop :=
  ∀ m f o sb, AvCtx m f o sb → ∀ x, ReachL m f (argcArgsL "todo") o x →
    ∀ r fr st, x.1 = .ret r (.fn fr :: st) → FrameF4 fr

/-- In the setting, no defined function has a `byval` parameter (`hA_of_inF6`, through
`FuncRel.paramAttrs_empty`, as in `CallDefF6`). -/
theorem byvalFree_of_avCtx {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    fn.paramAttrs.all (·.byval.isNone) = true := by
  obtain ⟨p, fn0, l, s1, ⟨hp, ⟨⟨ws, hCW⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨-, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d (List.mem_of_getElem? hd)
  have h := hR.paramAttrs_empty hpa1
  rw [List.all_eq_true] at h ⊢
  intro a ha
  have h' := h a ha
  simp only [decide_eq_true_eq] at h'
  subst h'; rfl

/-! ## Memory: flag updates keep what F2/F7 and the bound read -/

/-- A memory change that keeps the contents, the frames, the block count and every block's
`escaped` flag. -/
structure EscKeep (mm mm' : Mem) : Prop where
  contents : mm'.contents = mm.contents
  frames : mm'.frames = mm.frames
  size : mm'.blocks.size = mm.blocks.size
  esc : ∀ b k, mm'.meta? b = some k → ∃ k0, mm.meta? b = some k0 ∧ k.escaped = k0.escaped

theorem escKeep_refl (mm : Mem) : EscKeep mm mm :=
  ⟨rfl, rfl, rfl, fun _ k h => ⟨k, h, rfl⟩⟩

theorem EscKeep.trans {m1 m2 m3 : Mem} (h1 : EscKeep m1 m2) (h2 : EscKeep m2 m3) : EscKeep m1 m3 :=
  ⟨h2.contents.trans h1.contents, h2.frames.trans h1.frames, h2.size.trans h1.size,
    fun b k h => by
      obtain ⟨k1, hk1, e1⟩ := h2.esc b k h
      obtain ⟨k0, hk0, e0⟩ := h1.esc b k1 hk1
      exact ⟨k0, hk0, e1.trans e0⟩⟩

theorem escKeep_modifyMeta (mm : Mem) (b : BlockId) (g : BlockMeta → BlockMeta)
    (hg : ∀ k, (g k).escaped = k.escaped) : EscKeep mm (mm.modifyMeta b g) := by
  refine ⟨Mem.contents_modifyMeta mm b g, Mem.frames_modifyMeta mm b g,
    Mem.size_modifyMeta mm b g, fun b' k h => ?_⟩
  rw [Mem.meta?_modifyMeta] at h
  split at h
  · cases hm : mm.meta? b' with
    | none => rw [hm] at h; cases h
    | some k0 => rw [hm] at h; cases h; exact ⟨k0, rfl, hg k0⟩
  · exact ⟨k, h, rfl⟩

theorem escKeep_foldl (g : BlockId → BlockMeta → BlockMeta) (hg : ∀ b k, (g b k).escaped = k.escaped) :
    ∀ (bs : List BlockId) (mm : Mem), EscKeep mm (bs.foldl (fun m b => m.modifyMeta b (g b)) mm)
  | [], mm => escKeep_refl mm
  | b :: bs, mm =>
    (escKeep_modifyMeta mm b (g b) (hg b)).trans (escKeep_foldl g hg bs (mm.modifyMeta b (g b)))

theorem escKeep_setFrameHidden (mm : Mem) (h : Bool) : EscKeep mm (mm.setFrameHidden h) := by
  unfold Mem.setFrameHidden
  split
  · exact escKeep_refl mm
  · exact escKeep_foldl (fun _ k => { k with hidden := h }) (fun _ _ => rfl) _ mm

theorem escKeep_setNoModRef (mm : Mem) (bs : List BlockId) (v : Bool) :
    EscKeep mm (mm.setNoModRef bs v) :=
  escKeep_foldl (fun _ k => { k with noModRef := v }) (fun _ _ => rfl) bs mm

/-- **A tail frame's hide or reveal** (`St.hideMem`) changes only the `hidden`/`noModRef` flags. -/
theorem escKeep_hideMem (s : St) (h : Bool) : EscKeep s.mem (s.hideMem h) :=
  (escKeep_setFrameHidden s.mem h).trans (escKeep_setNoModRef _ _ h)

/-! ## Values: the call result check keeps a value or poisons its pointer leaves -/

/-- `mapM` relates results to inputs index by index (copy of main's
`UBFreeOracleIndepAReachInit.rets_mapM_idx`). -/
theorem rets_mapM_idx {α β : Type} {R : α → β → Prop} {g : α → M β} (hg : ∀ a, Rets (R a) (g a)) :
    ∀ xs : List α, Rets (fun ys : List β => ∀ (i : Nat) (y : β), ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y)
      (xs.mapM g)
  | [] => by
    rw [List.mapM_nil]
    exact Rets.pure fun i y h => by simp at h
  | x :: xs => by
    rw [List.mapM_cons]
    refine Rets.bind_of (hg x) fun y hy => Rets.bind_of (rets_mapM_idx hg xs) fun ys hys => ?_
    refine Rets.pure fun i z hz => ?_
    cases i with
    | zero => cases hz; exact ⟨x, rfl, hy⟩
    | succ i => exact hys i z hz

section
variable [Who]

omit [Who] in
/-- A memory read leaves the memory alone (copy of main's `mfix_memRead`). -/
theorem mfix_memRead {α : Type} (g : Mem → Except Outcome α) :
    Fixes (StG.mem (H := Mem)) (memRead g : M α) :=
  Fixes.of_run fun o s l r s' h => by rw [run_memRead] at h; cases h; rfl

/-- `applyLeaf {}` only reads memory (copy of main's `mfix_applyLeaf`). -/
theorem mfix_applyLeaf (v : Val) : Fixes (StG.mem (H := Mem)) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact Fixes.pure' _
  | ptr p => rw [applyLeaf_empty_ptr]; exact mfix_memRead _
  | _ => exact Fixes.pure' _

/-- `applyPoison {}` only reads memory (copy of main's `mfix_applyPoison`). -/
theorem mfix_applyPoison (v : Val) : Fixes (StG.mem (H := Mem)) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Fixes.bind (Fixes.mapM_list (g := fun v => (ValMd.applyLeaf {} v : M Val)) mfix_applyLeaf)
      fun _ => Fixes.pure' _
  | _ => simp only [ValMd.applyPoison]; exact mfix_applyLeaf _

/-- The F6 call result check writes no memory (copy of main's `mfix_checkAttrsAll`). -/
theorem mfix_checkAttrsAll (v : Val) :
    Fixes (StG.mem (H := Mem)) (checkAttrsAll "call result" [{}, {}] {} v : M Val) := by
  rw [UBFreeOracleIndepB.R.checkAttrsAll_empty]
  exact Fixes.bind (mfix_applyPoison v) fun a => Fixes.bind (mfix_applyPoison a) fun b =>
    mfix_applyPoison b

/-- `applyLeaf {}` keeps `ValOff`: a pointer leaf is kept or poisoned. -/
theorem rets_applyLeaf_off (A : List BlockId) (v : Val) :
    Rets (fun w => ValOff A v → ValOff A w) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact Rets.pure id
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    intro o s l a s' h hv
    rw [run_memRead] at h
    cases h
    split
    · exact hv
    · exact .ptr _ trivial
  | _ => exact Rets.pure id

theorem rets_applyPoison_off (A : List BlockId) (v : Val) :
    Rets (fun w => ValOff A v → ValOff A w) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    refine Rets.bind_of (rets_mapM_idx (rets_applyLeaf_off A) vs) fun ws hws => Rets.pure ?_
    intro hv
    cases hv with
    | vec _ hvs =>
      refine .vec _ fun w hw => ?_
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
      obtain ⟨a, ha, haw⟩ := hws i w hi
      exact haw (hvs a (List.mem_of_getElem? ha))
  | _ => simp only [ValMd.applyPoison]; exact rets_applyLeaf_off A _

/-- **The F6 call result check keeps `ValOff`.** -/
theorem rets_checkAttrsAll_off (A : List BlockId) (v : Val) :
    Rets (fun w => ValOff A v → ValOff A w) (checkAttrsAll "call result" [{}, {}] {} v : M Val) := by
  rw [UBFreeOracleIndepB.R.checkAttrsAll_empty]
  exact Rets.bind_of (rets_applyPoison_off A v) fun a ha => Rets.bind_of (rets_applyPoison_off A a)
    fun b hb => fun o s l c s' h hv => rets_applyPoison_off A b o s l c s' h (hb (ha hv))

end

/-! ## The case -/

/-- **`FnResumeCase` from the caller's shape.** -/
theorem fnResumeCase_of (hRS : ResumeShapeStmt) : FnResumeCase := by
  intro m f o sb hc x hx hI ⟨r, fr, st, hx1⟩ l x' hm
  letI : Who := Who.main
  obtain ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := hRS m f o sb hc x hx r fr st hx1
  have hSh : StrShape m x := by
    obtain ⟨_, _, _, _, _, _, _, hreach⟩ := hc
    exact (hreach x hx).2.1
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h
  subst hx1
  obtain ⟨y, h1, h2⟩ := run_map_ok h
  obtain ⟨v, rfl⟩ := hSh.noUnwind _ _ _ rfl
  have hR : ValOff (argvBlks sb) v := hI.regs.ret _ _ rfl
  simp only [sem] at h1
  have hadd : s'.addrs = s.addrs := (Equiv.Ops.AddrsKeep.akeeps_fnResume m fr _).run h1
  have hk' : fr.k = .inst := by
    cases e : fr.k with
    | inst => rfl
    | invoke n u => exact absurd e (hk n u)
  have hfrm : CallFrame.fn fr ∈ cfgFrames (MState.ret (Ret.ret v) (.fn fr :: st)) :=
    List.mem_cons_self ..
  unfold fnResume at h1
  rw [hcc, releaseCopies_zero, pure_bind] at h1
  cases hf : m.funcs[fr.fn]? with
  | none =>
    simp only [Module.func?, hf] at h1
    obtain ⟨l1, u1, s1, l2, h1', -⟩ := run_bind_ok_inv h1
    cases h1'
  | some fn =>
    rw [func?_of hf, pure_bind] at h1
    dsimp only at h1
    rw [hcr, hcl, UBFreeOracleIndepB.R.callResult_plain v hsa hsr hmd harg, hk'] at h1
    have key : ∀ (s0 : St) (l0 : List Event) (g : Val → M (CallFrame ⊕ Ret)),
        (∀ w o1 s1 l1 y1 s2, (g w).run o1 s1 = .ret l1 (.ok y1, s2) → s2 = s1 ∧
          ∃ fr' : FnFrame, y1 = .inl (.fn fr') ∧ fr'.fn = fr.fn ∧ fr'.env = fr.env.push w ∧
            fr'.callArgs = []) →
        ((checkAttrsAll "call result" [{}, {}] {} v : M Val) >>= g).run o s0 = .ret l0 (.ok y, s') →
        EscKeep s.mem s0.mem → StrAvAt m sb (c', s') := by
      intro s0 l0 g hg hr0 hk0
      obtain ⟨l1, w, s1, l2, h1', h2'⟩ := run_bind_ok_inv hr0
      have hm1 : s1.mem = s0.mem := (mfix_checkAttrsAll v).run h1'
      have hw : ValOff (argvBlks sb) w := rets_checkAttrsAll_off _ v o s0 l1 w s1 h1' hR
      obtain ⟨hs2, fr', hy, hfn, henv, hca⟩ := hg w o s1 l2 y s' h2'
      subst hy
      simp only [FVM.retK_inl, Sum.inl.injEq] at h2
      subst h2
      have hk1 : EscKeep s.mem s'.mem := by rw [hs2, hm1]; exact hk0
      refine ⟨by rw [hk1.size]; exact hI.bound, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hadd ▸ hI.addrs, ?_⟩
      · intro fr0 hfr0 k u hu
        simp only [cfgFrames, List.mem_cons] at hfr0
        rcases hfr0 with h0 | h0
        · cases h0
          rw [henv, Array.getElem?_push] at hu
          split at hu
          · cases hu; exact .inl hw
          · rcases hI.regs.env fr hfrm k u hu with h3 | ⟨hl, h3⟩
            · exact .inl h3
            · exact .inr ⟨hfn ▸ hl, h3⟩
        · exact hI.regs.env fr0 (List.mem_cons_of_mem _ h0) k u hu
      · intro fr0 hfr0 u hu
        simp only [cfgFrames, List.mem_cons] at hfr0
        rcases hfr0 with h0 | h0
        · cases h0; rw [hca] at hu; cases hu
        · exact hI.regs.callArgs fr0 (List.mem_cons_of_mem _ h0) u hu
      · intro e he
        simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at he
        exact hI.regs.envArgs e (List.mem_cons_of_mem _ he)
      · intro c0 st0 h0; cases h0
      · intro r0 st0 h0; cases h0
      · intro b o' hb
        show ByteOff _ (Mem.byteAt _ b o')
        unfold Mem.byteAt
        rw [hk1.contents]
        exact hI.mem.frag b o' hb
      · intro b hb k hk2
        obtain ⟨k0, hk0, he⟩ := hk1.esc b k hk2
        rw [he]; exact hI.mem.notEscaped b hb k0 hk0
      · intro fr0 hfr0
        rw [hk1.frames] at hfr0
        exact hI.stack fr0 hfr0
    have hbv := byvalFree_of_avCtx hc hf
    simp only at h1
    split at h1
    · obtain ⟨l1, u1, s1, l2, h1a, h2a⟩ := run_bind_ok_inv h1
      rw [Equiv.Sim.L.run_hideFrame hbv] at h1a
      simp only [T.ret.injEq, Prod.mk.injEq] at h1a
      obtain ⟨-, -, rfl⟩ := h1a
      refine key _ _ _ ?_ h2a (escKeep_hideMem s false)
      intro w o1 s1 l1 y1 s2 h0
      simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h0
      obtain ⟨-, rfl, rfl⟩ := h0
      exact ⟨rfl, _, rfl, rfl, rfl, rfl⟩
    · refine key _ _ _ ?_ h1 (escKeep_refl _)
      intro w o1 s1 l1 y1 s2 h0
      simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h0
      obtain ⟨-, rfl, rfl⟩ := h0
      exact ⟨rfl, _, rfl, rfl, rfl, rfl⟩

end Equiv.Whole.ArgvStrEq
