import Equiv.Whole.WalkLibF4At
import Equiv.Whole.MallocTickAt
import Equiv.Whole.LibOkExactF4Stmt
import Equiv.Whole.LibCallL4

/-!
# `malloc`'s answer at the pinned cursor, from `LibCallOkAt`

`WalkLibF4At.MallocOkAt` asks `o.int (tick s .int) ≠ 1` at every `MidBlockF4S … s` cursor whose next
instruction is a `malloc` call. With the pinned statement (`LibOkExactF4Stmt`), the per-call premise
is `LibCallOkAt m o cl.fn ρ isr s` at the cursor's own witnesses (the caller `fn`, `TailOk tk`, the
state after `hideIf fn ρ (tailB tk)`). Here that premise **proves** the answer:

* `mallocOk_pin`: at `MidBlockF4At … lb b isp isr ρ s` with `x.top.code = i :: c`, `i` a `malloc`
  call, `LibCallOkAt m o cl.fn ρ isr s` gives `o.int (tick s .int) ≠ 1`. The proof:
  - `isr` starts with LLVM2Lean's call `⟨.external d, fty, [a], {}, {}, tk, {}, cc⟩` of `@malloc`, of
    the shape `LibCallOkAt` takes (the same steps as `NoFrag4SitesAt.mallocCall_sim4E_at`'s preamble:
    `InstRel.call`, `heapDeclOk`, the annotations, `memIntrAnnOk_tailTr`). Its tail kind is `none` or
    `notail` (`heapNoTail`), so `TailOk` holds and the hide is `hideIf_false`: the frame's state is `s`;
  - its argument is an `i64` literal, which evaluates at `ρ`, `s` to `.int 64 (.val nb)` with no
    events and is plain (`LibCallL4.plainV_int`);
  - `LibCallOkAt` gives `LibStepOk` at the environment frame the call pushes, at `s`
    (`attrs := dc.attrs.meet {}`), which is a `MallocTickAt.MallocFrame` (`EnvPlain.meet_empty`,
    `heapDecl_walk4_a`'s `paramAttrs`, `ActsF4`'s plain activations, `heapEnv_of_corr`);
  - `MallocTickAt.libStepOk_malloc` turns it into the answer.

  The frame's `params`/`attrs` come from F4's built-in declaration (`heapDecl_walk4_a`) and the call
  site's `dc.attrs.meet {}`.
* `MallocOkPin`: `MallocOkAt` at the pinned witnesses with the premise `LibCallOkAt`;
  `mallocOkPin_holds`: it holds at every F4 segment (no oracle hypothesis).
* `midBlockF4S_of_at`: the pinned fact is an instance of `MidBlockF4S … s`.
* `walk_step4_lib_pin`: `WalkLibF4At.walk_step4_lib_at` at a pinned cursor, with `LibCallOkAt` in
  place of the `malloc` answer.

**Status:** proved, no `sorry`. Rule 6: `mallocOk_pin` adds no hypothesis about the answer beyond
`LibCallOkAt`, whose non-vacuity at a `malloc` frame is `MallocTickAt`'s instance and mutation
(`malloc_frame_inst`: at `heapProg`'s `@malloc` frame, `LibChoiceOk` holds at `Orc.zero` and fails at
the oracle answering `1`). The block-relation premises are those of `walk_step4_lib_at` (reviewed).
-/

namespace Equiv.Whole.MallocOkPin

open Equiv.Whole.RelF4
open Equiv.Whole.LibOkExactF4Stmt (MidBlockF4At LibCallOkAt)
open Equiv.Whole.WalkLibF4At (MidBlockF4S walk_step4_lib_at)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The pinned block fact is `MidBlockF4S … s` (the same body, witnesses reordered). -/
theorem midBlockF4S_of_at {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
    {cv : SegV} {cl : SegL} {inv : Env → Mem → Prop} {x? : Option VPos}
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (h : MidBlockF4At q μ F m o genv w d dead cv cl inv x? lb b isp isr ρ s) :
    MidBlockF4S q μ F m o genv w d dead cv cl inv x? s :=
  let ⟨vb, sc0, pre, rest, st, h⟩ := h
  ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, h⟩

open Equiv.Sim.MallocSim4 in
/-- **`malloc`'s answer at a pinned cursor**: `LibCallOkAt` at the cursor's `ρ isr s` gives
`o.int (tick s .int) ≠ 1` when the next instruction is a `malloc` call. -/
theorem mallocOk_pin (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hLC : LibCallOkAt m o cl.fn ρ isr s)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hli : GlueF4.libIntr? i = some (string.ofString "malloc")) :
    o.int (HasTicks.tick s .int) ≠ 1 := by
  letI : Who := Who.main
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hM
  obtain ⟨-, hcx, -, -⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmdc hCR' =>
  rename_i iL isr'
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hw := WalkSideF3.wf_walk3 hC hH.1 hb hins
  obtain ⟨hrepM, -, hthr⟩ := Equiv.Sim.HeapEnvF4.heapEnv_of_corr hC hD
  obtain ⟨hdc, hdeclM, -⟩ := heapDecl_walk4_a q ws m hC hD hL
  obtain ⟨hokM, -⟩ := heapCallOk_walk4 q d hD hdm hbm him
  have hcall := hokM hli
  -- the preamble of `NoFrag4SitesAt.mallocCall_sim4E_at`
  obtain ⟨xid, dt, fname, t, n, anns, pa, rfl, rfl, hn0, han, hpaI⟩ := mallocCallOk_parts hcall
  have hfn : fname = string.ofString "malloc" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hli
    revert hli
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  have hint := lookup_malloc
  cases hI with
  | call hCl =>
  rename_i cc0
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := cc0
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hCl
  cases hfe
  simp only at hcn hcal hty hA hfaR hrs hmd htail hcc
  -- the callee: a declaration
  obtain ⟨d, dc, rfl, hd, hnm⟩ : ∃ d dc, callee = .external d ∧ m.decls[d]? = some dc ∧
      string.ofString dc.name = string.ofString "malloc" := by
    cases hcal with
    | defined _ _ =>
      have := Equiv.Corr.callNameOk_defined hcn; rw [hint] at this; cases this
    | external hd hnm => exact ⟨_, _, rfl, hd, hnm⟩
    | intrinsic hmi =>
      have h0 : Equiv.Corr.memIntr? (string.ofString "malloc") = none := by
        unfold Equiv.Corr.memIntr?; rw [hint]
      rw [h0] at hmi; cases hmi
  have hname : dc.name = "malloc" := Equiv.Corr.ofString_inj hnm
  have hb : dc.builtin? = some .malloc := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "malloc" = some .malloc by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.int 64], .ptr, false⟩ := Equiv.Sim.FreeSim4.builtin?_ty hb
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hpa0⟩ := hdeclM d dc hd hb
  have hrt : dc.attrs.returnsTwice = false := hin.returnsTwice
  -- the annotations
  have hfa := Equiv.Corr.memIntrAnnOk_fun han
  have hra := Equiv.Corr.memIntrAnnOk_ret han
  have hra0 : ann_ret_attributes anns = [] := List.isEmpty_iff.1 hra
  have htk : tk = .none ∨ tk = .notail := htail ▸ Equiv.Corr.memIntrAnnOk_tailTr han
  rw [hfa] at hfaR
  have hcattrs : cattrs = {} := Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  simp only [Equiv.Corr.calleeAttrs, hd] at hrs hA
  obtain ⟨hcr, hra'⟩ := hrs.nil_eq
  subst hcattrs hcr hmd
  -- the argument: an `i64` literal
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  obtain ⟨hpsa, -⟩ := hps.immarg_eq hpaI
  generalize hav : a.val = av at hO
  cases hO with
  | const hc =>
  cases hc with
  | @int sz _ =>
  have hpar : dc.ty.params = [a.ty] := by
    simp only [Equiv.Corr.CallTyRel, hdty] at hty
    simpa [hdty] using hty.2
  have h64 : sz.toNat = 64 := by
    rw [hdty] at hpar
    have h1 := tyRel_int_inv hta
    simp only [List.cons.injEq, and_true] at hpar
    rw [← hpar] at h1
    exact (LLVM2Lean.IR.Ty.int.inj h1).symm
  -- `LibCallOkAt` at the call: `LibStepOk` at the `malloc` frame, at `s`
  have hpa : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have htb : LibOkExactF4Stmt.tailB tk = false := by
    rcases htk with rfl | rfl <;> rfl
  obtain ⟨stk, hok⟩ := hLC d dc dc.ty [a] tk cc isr' [.int 64 (.val (Equiv.Corr.litBV 64 n))] rfl
    (by rcases htk with rfl | rfl <;> (intro h; cases h)) hd rfl (by rw [hdty]) (by simp [hpsa]) hpa hra' hrt rfl
    (by
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
      subst hp
      refine ⟨?_, LibCallL4.plainVAt_of (LibCallL4.plainV_int _) o s⟩
      simp only [hav, const_int_64 n _ h64, LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_int]
      rfl)
    [] s (by rw [htb]; exact LibOkExactF4Stmt.hideIf_false cl.fn ρ o s)
  exact MallocTickAt.libStepOk_malloc (st := stk)
    ⟨hd, hb, hrepM, rfl, rfl, hin.meet_empty, ⟨_, rfl⟩, hpa0,
      Equiv.Ops.HeapSite.hK_of_plain hAc.1, hthr⟩ hok

/-- **The pinned per-position `malloc` premise**: `WalkLibF4At.MallocOkAt` at the cursor's pinned
witnesses, with the per-call premise `LibCallOkAt` (the statement's d1) in place of a free
oracle condition. -/
def MallocOkPin (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos) (lb : Label) (b : Block) (isp isr : List Inst) (ρ : Env) (s : St),
    HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s →
    LibCallOkAt m o cl.fn ρ isr s →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
      GlueF4.libIntr? i = some (string.ofString "malloc") → o.int (HasTicks.tick s .int) ≠ 1

/-- **`MallocOkPin` holds at every F4 segment** (`mallocOk_pin`): no oracle hypothesis. -/
theorem mallocOkPin_holds (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) :
    MallocOkPin q ws m F genv o w d cv cl :=
  fun _ _ _ _ _ _ _ _ hH _ hM hLC i c hcode hli =>
    mallocOk_pin q ws m F genv o hC hD hL hH hM hLC i c hcode hli

/-- **The walk's library leaf at a pinned cursor**: `WalkLibF4At.walk_step4_lib_at` at
`MidBlockF4At … lb b isp isr ρ s`, with `LibCallOkAt m o cl.fn ρ isr s` in place of the `malloc`
answer (`mallocOk_pin`). The OS pin `hos` at `s` is `walk_step4_lib_at`'s. -/
theorem walk_step4_lib_pin (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hos : s.os.started = false)
    (hLC : LibCallOkAt m o cl.fn ρ isr s)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n) :
    RelF4LockAt.WalkOut4 q m F genv o μ x w d cv cl c :=
  walk_step4_lib_at q ws m F genv o hC hD hL hH hS hG hGLog hLib (midBlockF4S_of_at hM) hos i c hcode
    hnc n hli (fun hn => mallocOk_pin q ws m F genv o hC hD hL hH hM hLC i c hcode (hn ▸ hli))

end Equiv.Whole.MallocOkPin
