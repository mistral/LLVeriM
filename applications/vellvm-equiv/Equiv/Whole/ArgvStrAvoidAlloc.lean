import Equiv.Whole.ArgvStrAvoidKeep
import Equiv.Whole.ArgvStrAvoidResume
import Equiv.Whole.UBFreeOracleIndepAAuxGlobFnStepMem
import Equiv.Whole.UBFreeOracleIndepAEnvAvoidStep
import Equiv.Whole.ArgvStrAvoidOps

/-!
# The L-side half of the `argv` lock: `alloca` and environment steps

Two of `ArgvStrAvoid`'s cases, as stated there (no restatement):

* `allocaCase : AllocaCase`: `fnStep` at an `alloca` (`IR/Sem/Step.lean:1240`). The count operand
  is an F4 operand (`allocaCount_opdL4`: `CorrP`'s `InstRel.alloca` gives a `CountRel` count, an
  `i32 1` constant or an `OpdRel` operand at an integer type), so `allocaStep_ok_any` gives a stack
  charge (`charge_ok_eq`: contents and block records unchanged) and a `Mem.alloca` (`alloca_eq_ok`:
  one block pushed at the old count, contents unchanged). The new register is a pointer to the old
  block count, which is above `sb + 1` (`StrAvAt.bound`), so it is off the `argv` blocks; the old
  blocks keep their records, so `notEscaped` is kept. F6, F7 and the bound come from
  `ArgvStrAvoidKeep` (`strAddrs_step`, `strStack_step`, `size_step`).
* `envStepCase : EnvStepCase`: an environment frame acting for `puts`/`putchar`/`malloc`/`free`
  (F8's `StrShape.envDecl`, via `DeclsBuiltin`) or exiting (`exitStep`). Exit processing runs no
  handler (`handlers_reachL`) and returns the value the frame held (`StrRegs.envArgs`). A started
  frame, `.hang` and `exit`'s `beginExit` keep the frame's arguments. The built-in's own run
  (`exec_off`) writes no fragment and keeps every old block's `escaped` flag (`MemEsc`: `malloc_esc`,
  `free_esc`; the output calls and a failing `malloc` at most store `errno`, `nf_stdio` /
  `MemEsc.trans_writeNF`) and returns a value off the `argv` blocks.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false
namespace Equiv.Whole.ArgvStrEq
open Equiv.Corr (OpdRel CountRel InstRel CodeRel ConstRel)

theorem opdL4_of_countRel {m : Module} {sc ce cw} {o : Opd} (h : CountRel m sc ce cw o) :
    Equiv.Corr.opdL4 o = true := by
  cases h with
  | none => rfl
  | some ho =>
    cases ho with
    | loc _ => rfl
    | const hc =>
      cases hc with
      | zero ht hz => cases ht; cases hz <;> rfl
      | _ => first | rfl | (rename_i ht; cases ht; rfl)

theorem codeRel_get' {m : Module} : ∀ {sc code} {is : List Inst}, CodeRel m sc code is →
    ∀ {pc : Nat} {i : Inst}, is[pc]? = some i → ∃ sc' id ins md, InstRel m sc' id ins md i
  | _, _, _, .nil, _, _, h => by simp at h
  | _, _, _, .cons hI _ _, 0, _, h => by simp at h; subst h; exact ⟨_, _, _, _, hI⟩
  | _, _, _, .cons _ _ hs, pc + 1, _, h => codeRel_get' hs (pc := pc) (by simpa using h)

theorem allocaCount_opdL4 {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    {f : FnId} {fn : Func} {bk : Label} {b : Block} {pc : Nat} {t : Ty} {cw : Nat} {count : Opd}
    {al : Nat} {sd : Bool} (hfn : m.funcs[f]? = some fn) (hb : fn.blocks[bk]? = some b)
    (hi : b.insts[pc]? = some (.alloca t cw count al sd)) : Equiv.Corr.opdL4 count = true := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨d, w, -, -, hR⟩ := Equiv.Whole.CallGlue.Forall3.get hw.funcs (by simpa using hfn)
  obtain ⟨bid, vb, -, -, sc0, -, -, -, hC, -⟩ := hR.blocks bk b hb
  obtain ⟨sc', id, ins, md, hI⟩ := codeRel_get' hC hi
  cases hI with
  | op h => nomatch h
  | alloca _ _ hcnt _ => exact opdL4_of_countRel hcnt

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)

theorem charge_ok_eq {mm mm' : Mem} {B : Option Nat} {n : Nat} (h : mm.charge B n = .ok mm') :
    mm'.contents = mm.contents ∧ mm'.blocks = mm.blocks := by
  unfold Mem.charge at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem argv_lt {sb N : Nat} (h : sb + 1 < N) {b : Nat} (hb : b ∈ argvBlks sb) : b < N := by
  simp only [argvBlks, List.mem_cons, List.mem_nil_iff, or_false] at hb
  omega

theorem blk_notArgv {sb N : Nat} (h : sb + 1 < N) : N ∉ argvBlks sb := fun hb =>
  Nat.lt_irrefl _ (argv_lt h hb)

theorem allocaCase : AllocaCase := by
  intro m f o sb hc x hx hI ⟨fr, st, hx1, t0, cw0, n0, al0, sd0, hhd⟩ l x' hm
  letI : Who := Who.main
  have hadd := strAddrs_step hc hm hI.addrs
  have hstk := strStack_step hm hI.bound hI.stack
  have hsz := size_step hm
  obtain ⟨pp, fn0, l1, s1, hS, -, -, -⟩ := hc
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h hsz hadd hstk ⊢
  subst hx1
  obtain ⟨y, h1, h2⟩ := run_map_ok h
  simp only [sem] at h1
  unfold fnStep at h1
  obtain ⟨_, fn, s1', _, h1a, hr1⟩ := run_bind_ok_inv h1
  obtain ⟨hfe, e1⟩ := UBFreeOracleIndepAFnStep.func?_run h1a
  obtain ⟨_, b, s2, l2, h2a, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, e2⟩ := UBFreeOracleIndepAFnStep.block?_run h2a
  rw [e2, e1] at hr2
  have hi : b.insts[fr.pc]? = some (.alloca t0 cw0 n0 al0 sd0) := by
    simpa [headInst, hfe, hb] using hhd
  rw [hi] at hr2
  simp only at hr2
  obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
  rw [SemM.run_pure] at h4
  cases h4
  simp only [FVM.execK_inl, Sum.inl.injEq] at h2
  subst h2
  have hcnt := allocaCount_opdL4 hS.2.1 hfe hb hi
  obtain ⟨B, n, size, al', c0, mm1, q, hch, hal, rfl⟩ :=
    UBFreeOracleIndepAAux.allocaStep_ok_any hcnt h3
  obtain ⟨hc1, hb1⟩ := charge_ok_eq hch
  obtain ⟨frm, frs, xx, -, -, -, hq, hm'⟩ := Mem.alloca_eq_ok hal
  have hqb : q.blk = s.mem.blocks.size := by rw [hq, hb1]
  have hcont : s'.mem.contents = s.mem.contents := by rw [hm', hc1]
  have hmeta : ∀ b0, b0 < s.mem.blocks.size → s'.mem.meta? b0 = s.mem.meta? b0 := by
    intro b0 hb0
    rw [hm']
    simp only [Mem.meta?, hb1]
    rw [Array.getElem?_push_lt hb0, Array.getElem?_eq_getElem hb0]
  have hB : sb + 1 < s.mem.blocks.size := hI.bound
  have hfrm : CallFrame.fn fr ∈ cfgFrames (MState.exec (CallFrame.fn fr) st) := List.mem_cons_self ..
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hadd, hstk⟩
  · exact Nat.lt_of_lt_of_le hB hsz
  · intro fr0 hfr0 k u hu
    simp only [cfgFrames, List.mem_cons] at hfr0
    rcases hfr0 with h0 | h0
    · cases h0
      simp only at hu
      rw [Array.getElem?_push] at hu
      split at hu
      · cases hu
        refine .inl (.ptr _ ?_)
        show q.blk ∉ argvBlks sb
        rw [hqb]
        exact blk_notArgv hB
      · exact hI.regs.env fr hfrm k u hu
    · exact hI.regs.env fr0 (List.mem_cons_of_mem _ h0) k u hu
  · intro fr0 hfr0 u hu
    simp only [cfgFrames, List.mem_cons] at hfr0
    rcases hfr0 with h0 | h0
    · cases h0; exact hI.regs.callArgs fr hfrm u hu
    · exact hI.regs.callArgs fr0 (List.mem_cons_of_mem _ h0) u hu
  · intro e he
    simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at he
    exact hI.regs.envArgs e (List.mem_cons_of_mem _ he)
  · intro c0 st0 h0; cases h0
  · intro r0 st0 h0; cases h0
  · intro b0 o0 hb0
    show ByteOff _ (Mem.byteAt _ b0 o0)
    unfold Mem.byteAt
    rw [hcont]
    exact hI.mem.frag b0 o0 hb0
  · intro b0 hb0 k hk
    have hlt : b0 < s.mem.blocks.size := by
      exact argv_lt hB hb0
    change s'.mem.meta? b0 = some k at hk
    rw [hmeta b0 hlt] at hk
    exact hI.mem.notEscaped b0 hb0 k hk

/-! ## The environment step

Exit processing with no handler (`handlers_reachL`, a `ReachL` induction as main's
`UBFreeOracleIndepAEnvFacts.handlers_of_reach`, for the `"todo"` set-up) returns the result the frame
held; a started frame, `.hang` and `exit`'s `beginExit` keep the frame's arguments and hold no new
result. A built-in's own run (`exec_off`) writes no fragment and keeps every old block's `escaped` flag
(`MemEsc`): `malloc` pushes one block (`malloc_esc`), `free` sets `live` (`free_esc`), and the output
calls and a failing `malloc` at most store `errno`, an `i32` with no fragment byte (`nf_stdio`,
`MemEsc.trans_writeNF`; `Libc.errnoStore`, llvm2lean IR/Sem/Libc/Base.lean:366-402). Its
result is off the `argv` blocks: `malloc`'s null (`null_off`) or fresh block (above `sb + 1`),
`free`'s `void`, an output call's `int`. -/

/-- A memory change that writes no pointer fragment (every byte is the old one or no fragment,
`FragKeep`), keeps every old block's `escaped` flag, and does not shrink the block table. A
failing built-in stores the error number into the `errno` object (`Libc.errnoSet` →
`errnoStore`, llvm2lean IR/Sem/Libc/Base.lean:366-402), an `i32` initialiser whose bytes are no
fragment: so the bytes are `FragKeep`, not equal. -/
structure MemEsc (mm mm' : Mem) : Prop where
  bytes : UBFreeOracleIndepANoFragFn.FragKeep mm mm'
  size : mm.blocks.size ≤ mm'.blocks.size
  esc : ∀ b, b < mm.blocks.size → ∀ k, mm'.meta? b = some k →
    ∃ k0, mm.meta? b = some k0 ∧ k.escaped = k0.escaped

theorem MemEsc.of_contents {mm mm' : Mem} (h : mm'.contents = mm.contents) :
    UBFreeOracleIndepANoFragFn.FragKeep mm mm' :=
  fun b o => .inl (by unfold Mem.byteAt; rw [h])

theorem MemEsc.refl (mm : Mem) : MemEsc mm mm :=
  ⟨UBFreeOracleIndepANoFragFn.fragKeep_refl mm, Nat.le_refl _, fun _ _ k h => ⟨k, h, rfl⟩⟩

theorem MemEsc.congr_right {a b c : Mem} (h : MemEsc a b) (e : c = b) : MemEsc a c := e ▸ h

theorem MemEsc.of_escKeep {mm mm' : Mem} (h : EscKeep mm mm') : MemEsc mm mm' :=
  ⟨MemEsc.of_contents h.contents, by rw [h.size]; exact Nat.le_refl _, fun b _ k hk => h.esc b k hk⟩

/-- `MemEsc` then a write that keeps the block table and writes no fragment (`MemWriteNF`). -/
theorem MemEsc.trans_writeNF {m1 m2 m3 : Mem} (h : MemEsc m1 m2)
    (hw : UBFreeOracleIndepAEnvCase.MemWriteNF m2 m3) : MemEsc m1 m3 :=
  ⟨h.bytes.trans hw.bytes, by rw [hw.blocks]; exact h.size,
    fun b hb k hk => h.esc b hb k (by rw [← hw.meta? b]; exact hk)⟩

theorem StrMem.of_esc {sb : BlockId} {mm mm' : Mem} (hB : sb + 1 < mm.blocks.size)
    (h : StrMem sb mm) (he : MemEsc mm mm') : StrMem sb mm' :=
  ⟨fun b o hb => by
    rcases he.bytes b o with e | n
    · rw [e]; exact h.frag b o hb
    · revert n; cases Mem.byteAt mm' b o <;>
        simp_all [ByteOff, Equiv.Whole.UBFreeOracleIndepB.NotFrag],
   fun b hb k hk => by
    obtain ⟨k0, h0, e0⟩ := he.esc b (argv_lt hB hb) k hk
    rw [e0]
    exact h.notEscaped b hb k0 h0⟩

/-- **`malloc`** (`Mem.malloc`): null and no change, or one block pushed at the old count. -/
theorem malloc_esc {mm mm' : Mem} {fam : Fam} {size align c : Nat} {sc : Bool} {p : Ptr}
    (h : mm.malloc fam size align sc c = .ok (p, mm')) :
    MemEsc mm mm' ∧ (p = Ptr.null ∨ p.blk = mm.blocks.size) := by
  unfold Mem.malloc at h
  split at h
  · cases h; exact ⟨MemEsc.refl _, .inl rfl⟩
  · obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
    refine ⟨⟨MemEsc.of_contents rfl, ?_, ?_⟩, .inr rfl⟩
    · simp
    · intro b hb k hk
      refine ⟨k, ?_, rfl⟩
      simp only [Mem.meta?] at hk ⊢
      rw [Array.getElem?_push_lt hb] at hk
      simpa [hb] using hk

/-- **`free`** (`Mem.free`): no change, or the block's `live` flag set. -/
theorem escKeep_memFree {mm mm' : Mem} {fam : Fam} {p : PPtr} (h : mm.free fam p = .ok mm') :
    EscKeep mm mm' := by
  unfold Mem.free at h
  repeat' (split at h)
  all_goals first
    | (cases h; exact escKeep_refl _)
    | (cases h; exact escKeep_modifyMeta _ _ _ (fun _ => rfl))
    | cases h

/-- A returned run keeps `EscKeep` (the `escaped`-flag analogue of main's `MK`). -/
def EK {α : Type} (x : M α) : Prop :=
  ∀ o s l a s', x.run o s = .ret l (.ok a, s') → EscKeep s.mem s'.mem

theorem EK.of_fixes {α : Type} {x : M α} (h : Fixes StG.mem x) : EK x :=
  fun _ s _ _ s' hr => by rw [show s'.mem = s.mem from h.run hr]; exact escKeep_refl _

theorem EK.bind {α β : Type} {x : M α} {f : α → M β} (hx : EK x) (hf : ∀ a, EK (f a)) :
    EK (x >>= f) := fun o s l b s' hr => by
  obtain ⟨_, a, s1, _, h1, h2⟩ := run_bind_ok_inv hr
  exact (hx o s _ a s1 h1).trans (hf a o s1 _ b s' h2)

theorem ek_free {w : Who} (fam : Fam) (p : PPtr) :
    EK (LHeap.access (H := Mem) w (.free fam p)) := fun o s l a s' hr => by
  simp only [access_mem, memAccess] at hr
  rw [run_memWrite] at hr
  split at hr
  · rename_i mm' hm; cases hr; exact escKeep_memFree hm
  · cases hr

section FreeWalk
attribute [local semwalk] UBFreeOracleIndepAEnvCase.mk_liftExcept UBFreeOracleIndepAEnvCase.mk_ub
  UBFreeOracleIndepAEnvCase.mk_unsupported UBFreeOracleIndepAEnvCase.mk_ill
  UBFreeOracleIndepAEnvCase.mk_memRead UBFreeOracleIndepAEnvCase.mk_acc_fixedOf
  UBFreeOracleIndepAEnvCase.mk_acc_liveOf UBFreeOracleIndepAEnvCase.mk_acc_actMark
  UBFreeOracleIndepAEnvCase.mk_acc_actExit UBFreeOracleIndepAEnvCase.mk_fixedR
  UBFreeOracleIndepAEnvCase.mk_resolveR UBFreeOracleIndepAEnvCase.mk_resolveP
  UBFreeOracleIndepAEnvFacts.mk_freeGuard UBFreeOracleIndepAEnvFacts.mk_asPtr

theorem ek_freeChecked [Who] (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    EK (Libc.freeChecked dc fam p nr : M Unit) := by
  unfold Libc.freeChecked
  refine EK.bind (EK.of_fixes (by keeps)) fun p => ?_
  refine EK.bind (EK.of_fixes (by keeps)) fun c => ?_
  refine EK.bind (EK.of_fixes (by keeps)) fun why => ?_
  refine EK.bind (ek_free _ _) fun _ => ?_
  exact EK.of_fixes (by keeps)

/-- **`free`'s run** keeps the contents, frames, count and `escaped` flags, and returns `void`
(main's `UBFreeOracleIndepAEnvFacts.free_run`, at `EscKeep`). -/
theorem free_esc [Who] (e : EnvFrame) (dc : Decl) (as : List Val) {o : Orc} {s s' : St}
    {l : List Event} {r : Libc.Res}
    (h : (Libc.execAlloc {} .free e dc as : M Libc.Res).run o s = .ret l (.ok r, s')) :
    EscKeep s.mem s'.mem ∧ r = .ret .unit := by
  unfold Libc.execAlloc at h
  split at h
  all_goals first
    | (exfalso; simp_all; done)
    | (simp only [throwIllFormed] at h; cases h)
    | skip
  obtain ⟨_, p, s1, _, h1, h⟩ := run_bind_ok_inv h
  have e1 : s1.mem = s.mem := (UBFreeOracleIndepAEnvFacts.mk_asPtr _).run h1
  obtain ⟨_, _, s2, _, h2, h⟩ := run_bind_ok_inv h
  rw [SemM.run_pure] at h; cases h
  exact ⟨e1 ▸ ek_freeChecked _ _ _ _ _ _ _ _ _ h2, rfl⟩
end FreeWalk

section
variable [Who]

omit [Who] in
theorem rets_outEnd_off (A : List BlockId) (e : EnvFrame) :
    Rets (fun x : Option Libc.Res => ∀ r, x = some r → ∀ v, r = .ret v → ValOff A v)
      (Libc.outEnd? e : M _) := by
  unfold Libc.outEnd?
  refine Rets.bind fun k => ?_
  split <;> exact Rets.pure (by intro r hr v hv; simp_all)

/-- An output call returns an `int` (main's `rets_stdio_av`, at `ValOff`). -/
theorem rets_stdio_off (A : List BlockId) (e : EnvFrame) (dc : Decl) (f : Libc.Fn) (as : List Val)
    (hf : f = .puts ∨ f = .putchar) :
    Rets (fun r : Libc.Res => ∀ v, r = .ret v → ValOff A v)
      (Libc.execStdio {} f e dc as : M Libc.Res) := by
  unfold Libc.execStdio
  split
  · refine Rets.bind fun _ => Rets.bind fun bs => Rets.bind_of (rets_outEnd_off A e) fun x hx => ?_
    cases x with
    | some r => exact Rets.pure (hx r rfl)
    | none =>
      refine Rets.bind fun y => ?_
      split
      · exact Rets.pure fun v hv => by cases hv; exact .int _ _
      · exact Rets.bind fun _ => Rets.pure fun v hv => by cases hv; exact .int _ _
  · refine Rets.bind fun _ => Rets.bind_of (rets_outEnd_off A e) fun x hx => ?_
    cases x with
    | some r => exact Rets.pure (hx r rfl)
    | none =>
      refine Rets.bind fun y => ?_
      split
      · exact Rets.pure fun v hv => by cases hv; exact .int _ _
      · exact Rets.bind fun _ => Rets.pure fun v hv => by cases hv; exact .int _ _
  · exfalso; simp at hf
  · exact Rets.throw _

/-- **An F6 built-in's own run** keeps `MemEsc` and returns a value off the `argv` blocks. -/
theorem exec_off {m : Module} {sb : BlockId} {fn : Libc.Fn}
    (hf : fn = .malloc ∨ fn = .free ∨ fn = .puts ∨ fn = .putchar) (e : EnvFrame) (dc : Decl)
    (as : List Val) {o : Orc} {s1 s2 : St} {mm : Mem} {l : List Event} {r : Libc.Res}
    (h1 : 1 ≤ sb) (hm : s1.mem = mm) (hB : sb + 1 < mm.blocks.size)
    (h : (Libc.exec {} m fn e dc as : M Libc.Res).run o s1 = .ret l (.ok r, s2)) :
    MemEsc mm s2.mem ∧ ∀ v, r = .ret v → ValOff (argvBlks sb) v := by
  subst hm
  rcases hf with rfl | rfl | rfl | rfl
  · obtain ⟨fam, size, align, sc, c, q, mm1, hq, hs, rfl⟩ :=
      UBFreeOracleIndepAEnvFacts.malloc_run e dc as h
    obtain ⟨hE, hq'⟩ := malloc_esc hq
    refine ⟨?_, fun v hv => ?_⟩
    · rcases hs with hs | ⟨-, hw⟩
      · exact hE.congr_right hs
      · exact hE.trans_writeNF hw
    cases hv
    refine .ptr _ ?_
    show q.blk ∉ argvBlks sb
    rcases hq' with rfl | hq'
    · exact null_off h1
    · rw [hq']; exact blk_notArgv hB
  · obtain ⟨hk, rfl⟩ := free_esc e dc as h
    exact ⟨MemEsc.of_escKeep hk, fun v hv => by cases hv; exact .unit⟩
  · have hF := UBFreeOracleIndepAEnvFacts.nf_stdio e dc .puts as (.inl rfl) o s1 l r s2 h
    exact ⟨(MemEsc.refl _).trans_writeNF hF,
      rets_stdio_off _ e dc .puts as (.inl rfl) o s1 l r s2 h⟩
  · have hF := UBFreeOracleIndepAEnvFacts.nf_stdio e dc .putchar as (.inr rfl) o s1 l r s2 h
    exact ⟨(MemEsc.refl _).trans_writeNF hF,
      rets_stdio_off _ e dc .putchar as (.inr rfl) o s1 l r s2 h⟩
end

/-- **No exit handler at a reached configuration** of the `"todo"` run (main's
`UBFreeOracleIndepAEnvFacts.handlers_of_reach`, whose `InSetting` is the `mainArgsL` set-up): the
set-up keeps `St.init`'s exit state (`keeps_initModule`, `keeps_argvSetupL`), and each machine step
keeps "no handler". -/
theorem handlers_reachL {m : Module} {f : FnId} {o : Orc} (hdb : Equiv.Corr.DeclsBuiltin m)
    {x : MCfg} (hx : ReachL m f (argcArgsL "todo") o x) : x.2.atexit.handlers = [] := by
  induction hx with
  | start h =>
    have hF : Fixes StG.atexit (mainSetupG m f (argcArgsL "todo") : M CallTarget) := by
      unfold mainSetupG
      exact Fixes.bind (@keeps_initModule Who.main m) fun _ =>
        Fixes.bind (Fixes.bind (@UBFreeVC.keeps_argvSetupL Who.main "todo") fun _ => Fixes.pure' _)
          fun _ => Fixes.pure' _
    have := hF.run h
    simp only at this ⊢
    rw [this]; rfl
  | @step x x' l hx hm ih =>
    letI : Who := Who.main
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    have P := fun {α : Type} (x : M α) (hP : Preserves (fun s => s.atexit.handlers = []) x)
      {a : α} {l} (hr : x.run o s = .ret l (.ok a, s')) =>
        UBFreeOracleIndepAEnvFacts.Preserves.ok hP ih hr
    match c, h with
    | .call cc st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_init {} m cc) (fun a => a.handlers = [])) h1
    | .exec (.fn fr) st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_fnStep {} m fr) (fun a => a.handlers = [])) h1
    | .exec (.env e) st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (UBFreeVCNoHandlers.envStep_noHandlersLib {} hdb e) h1
    | .ret r [], h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_fnResume m fr r) (fun a => a.handlers = [])) h1
    | .ret r (.env e :: st), h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (envResume_noHandlers e r) h1

/-- A declaration of an F6 module has no parameter attributes (`HeapDeclF4.paramAttrs_empty`). -/
theorem paramAttrs_nil_of_inF6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {d : DeclId} {dc : Decl} (hd : m.decls[d]? = some dc) :
    ∀ a ∈ dc.paramAttrs, a = {} := by
  have hdo := Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp
  obtain ⟨ws, hC⟩ := hc.1
  have hm : dc ∈ m.decls.toList := by
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hd
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  exact Equiv.Sim.HeapDeclF4.paramAttrs_empty hr (List.all_eq_true.1 hdo vd (List.mem_filter.1 hvd).1)

open Equiv.Whole.UBFreeOracleIndepAEnvCase (mk_prelude mk_acc_actMark mk_exitLimits mk_br
  mk_pending mk_beginExit rets_beginExit)

/-- **`EnvStepCase`** (proved). -/
theorem envStepCase : EnvStepCase := by
  intro m f o sb hc x hx hI ⟨e, st, hx1⟩ l x' hm
  letI : Who := Who.main
  have hadd := strAddrs_step hc hm hI.addrs
  have hstk := strStack_step hm hI.bound hI.stack
  have hsz := size_step hm
  have h1sb := sb_pos_av hc
  obtain ⟨pp, fn0, l0, sI, hS, -, -, -⟩ := hc
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hS.2.1.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hS.1)
  have hhd := handlers_reachL hdb hx
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h hsz hadd hstk hhd ⊢
  subst hx1
  have hB : sb + 1 < s.mem.blocks.size := hI.bound
  have hE := hI.regs.envArgs e (List.mem_cons_self ..)
  have keyE : ∀ e' : EnvFrame, e'.args = e.args →
      (∀ w, e'.exit = some (.ret w) → ValOff (argvBlks sb) w) → MemEsc s.mem s'.mem →
      c' = .exec (.env e') st → StrAvAt m sb (c', s') := by
    intro e' hargs hexit hme hc'
    subst hc'
    refine ⟨Nat.lt_of_lt_of_le hB hsz, ⟨?_, ?_, ?_, ?_, ?_⟩, StrMem.of_esc hB hI.mem hme, hadd,
      hstk⟩
    · intro fr hfr k w hw
      simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at hfr
      exact hI.regs.env fr (List.mem_cons_of_mem _ hfr) k w hw
    · intro fr hfr w hw
      simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at hfr
      exact hI.regs.callArgs fr (List.mem_cons_of_mem _ hfr) w hw
    · intro e'' he''
      simp only [cfgFrames, List.mem_cons] at he''
      rcases he'' with he'' | he''
      · cases he''
        exact ⟨fun w hw => hE.1 w (hargs ▸ hw), hexit⟩
      · exact hI.regs.envArgs e'' (List.mem_cons_of_mem _ he'')
    · intro c0 st0 h0; cases h0
    · intro r0 st0 h0; cases h0
  have keyR : ∀ v, ValOff (argvBlks sb) v → MemEsc s.mem s'.mem →
      c' = .ret (.ret v) st → StrAvAt m sb (c', s') := by
    intro v hv hme hc'
    subst hc'
    refine ⟨Nat.lt_of_lt_of_le hB hsz, ⟨?_, ?_, ?_, ?_, ?_⟩, StrMem.of_esc hB hI.mem hme, hadd,
      hstk⟩
    · intro fr hfr k w hw
      exact hI.regs.env fr (List.mem_cons_of_mem _ hfr) k w hw
    · intro fr hfr w hw
      exact hI.regs.callArgs fr (List.mem_cons_of_mem _ hfr) w hw
    · intro e'' he''
      exact hI.regs.envArgs e'' (List.mem_cons_of_mem _ he'')
    · intro c0 st0 h0; cases h0
    · intro r0 st0 h0; cases h0; exact hv
  obtain ⟨y, h1, h2⟩ := run_map_ok h
  simp only [sem] at h1
  cases hex : e.exit with
  | some how =>
    have hE' : (envStep {} m e : M StepRes) = exitStep m e how := by
      unfold envStep; simp only [hex]
    rw [hE'] at h1
    unfold exitStep at h1
    obtain ⟨_, a, sA, _, hA, hB2⟩ := run_bind_ok_inv h1
    rw [run_get] at hA; cases hA
    simp only [hhd] at hB2
    cases how with
    | main =>
      simp only [throwIllFormed] at hB2
      exact absurd (show (throw _ : M StepRes).run o s = _ from hB2) (by rw [SemM.run_throw]; simp)
    | status c0 => simp only at hB2; exact absurd hB2 (by rw [SemM.run_throw]; simp)
    | ret v =>
      rw [SemM.run_pure] at hB2; cases hB2
      simp only [FVM.execK_ret, Sum.inl.injEq] at h2
      exact keyR v (hE.2 v hex) (MemEsc.refl _) h2.symm
  | none =>
    cases hd : m.decls[e.decl]? with
    | none =>
      exfalso
      simp only [envStep, hex, Module.decl?, hd] at h1
      obtain ⟨_, _, _, _, hA, -⟩ := run_bind_ok_inv h1
      exact absurd (show (throw _ : M Decl).run o s = _ from hA) (by rw [SemM.run_throw]; simp)
    | some dc =>
      obtain ⟨fn, hbi, hf⟩ := hdb _ _ hd
      have hpa := paramAttrs_nil_of_inF6 hS.1 hS.2.1 hd
      have hr : m.replaces? fn = none := by rcases hf with rfl | rfl | rfl | rfl <;> rfl
      simp only [envStep, hex, Module.decl?, hd, hbi, hr, pure_bind] at h1
      cases hst : e.started with
      | true =>
        simp only [hst, ↓reduceIte] at h1
        rw [SemM.run_pure] at h1; cases h1
        simp only [FVM.execK_inl, Sum.inl.injEq] at h2
        exact keyE e rfl hE.2 (MemEsc.refl _) h2.symm
      | false =>
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨_, as, s1, _, hA, hrun⟩ := run_bind_ok_inv h1
        have e1 : s1.mem = s.mem := (mk_prelude fn e dc).run hA
        obtain ⟨_, s0, s2, _, hg, hrun⟩ := run_bind_ok_inv hrun
        rw [run_get] at hg; cases hg
        obtain ⟨_, r, s5, _, hw, hrun⟩ := run_bind_ok_inv hrun
        unfold withLimits at hw
        obtain ⟨_, mk, s3, _, ha, hw⟩ := run_bind_ok_inv hw
        have e3 : s3.mem = s1.mem := (mk_acc_actMark _).run ha
        obtain ⟨_, _, s3', _, hmd, hw⟩ := run_bind_ok_inv hw
        rw [run_modify] at hmd; cases hmd
        obtain ⟨_, r', s4, _, hxr, hw⟩ := run_bind_ok_inv hw
        obtain ⟨_, _, s6, _, hel, hw⟩ := run_bind_ok_inv hw
        rw [SemM.run_pure] at hw; cases hw
        have e6 : s5.mem = s4.mem := (mk_exitLimits _).run hel
        have hX := exec_off hf e dc as h1sb (mm := s.mem)
          (by simp only [StG.setActs]; rw [e3, e1]) hB hxr
        have hX5 : MemEsc s.mem s5.mem := hX.1.congr_right e6
        cases r with
        | ret v =>
          simp only at hrun
          obtain ⟨_, v1, s7, _, hbr, hr2⟩ := run_bind_ok_inv hrun
          have e7 : s7.mem = s5.mem := (mk_br e dc as v hpa).run hbr
          have hv1 : v1 = v := by
            unfold builtinResult at hbr
            rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hpa] at hbr
            split at hbr
            · obtain ⟨_, _, _, _, hu, _⟩ := run_bind_ok_inv hbr
              exact absurd (show (throw _ : M Unit).run o s5 = _ from hu)
                (by rw [SemM.run_throw]; simp)
            · simp only [pure_bind, SemM.run_pure] at hbr; cases hbr; rfl
          subst hv1
          obtain ⟨_, _, s8, _, hpe, hr3⟩ := run_bind_ok_inv hr2
          have e8 : s8.mem = s7.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hr3; cases hr3
          simp only [FVM.execK_ret, Sum.inl.injEq] at h2
          exact keyR v1 (hX.2 v1 rfl) (hX5.congr_right (e8.trans e7)) h2.symm
        | exit c0 =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hr2⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          have e9 : s'.mem = s8.mem := (mk_beginExit e _).run hr2
          have hy := rets_beginExit e (.status c0) _ _ _ _ _ hr2
          subst hy
          simp only [FVM.execK_inl, Sum.inl.injEq] at h2
          exact keyE _ (by rfl) (by intro w hw; simp at hw) (hX5.congr_right (e9.trans e8))
            h2.symm
        | trap =>
          exfalso
          simp only at hrun
          obtain ⟨_, _, s8, _, -, hr2⟩ := run_bind_ok_inv hrun
          exact absurd (show (throw _ : M StepRes).run o s8 = _ from hr2)
            (by rw [SemM.run_throw]; simp)
        | hang =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hrun; cases hrun
          simp only [FVM.execK_inl, Sum.inl.injEq] at h2
          exact keyE _ (by rfl) (by intro w hw; first | simp at hw | exact hE.2 w hw)
            (hX5.congr_right e8) h2.symm
        | next c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
          rw [SemM.run_pure] at hrun; cases hrun
          simp only [FVM.execK_inl, Sum.inl.injEq] at h2
          exact keyE _ (by rfl) (by intro w hw; first | simp at hw | exact hE.2 w hw)
            (hX5.congr_right e8) h2.symm

end Equiv.Whole.ArgvStrEq
