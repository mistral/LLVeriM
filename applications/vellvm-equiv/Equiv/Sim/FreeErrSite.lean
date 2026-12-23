import Equiv.Sim.FreePoisonSite
import Equiv.Ops.HeapCallClose

/-!
# A `free` whose `Mem.free` fails, at a real call site

The error direction of `NoFrag4Sites.freeCall_sim4X`: the same call-site premises, with the freed
local holding Vellvm's `(addr, some [aid])`, mapped to a `malloc` block `b` from `addr`
(`HeapRoots.RootVal`'s facts), and `Mem.free` of `blockPtr b addr addr` an error. Then LLVM2Lean's
block step at the call stops with that error and no events, whatever the rest of the block.

* `free_env_err`: the `free` declaration's environment step passes `Mem.free`'s error through
  (`freeExec_run`'s guards are passed as in `free_env_ok`: plain activations, no `nofree`).
* `freeSite_err`: the call target, through `FreePoison.call_env_err` and
  `FreePoison.run_blockStep_call_err`.
* `freeCall_err4`: at a call site related by `InstRel` (the shape `freeCallOk`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Ops

/-- **A block start is not at the address 0** in a well-formed memory (llvm2lean's
`deallocArg`, `Libc/Base.lean:306`, sends only address 0 to null): a pointer
at offset 0 into a
block other than the null block has a nonzero address (`Mem.Placed.base`,
`Layout.Static.nonnull`), or none if the block is missing. The sibling of
`addrOf_ne_zero_of_free` without its `free` premise, for `free`'s error direction. -/
theorem addrOf_blockStart_ne_zero {m : Mem} {q : Ptr} (hw : m.Wf) (hb : q.blk ≠ 0)
    (hoff : q.off = 0) : m.addrOf q ≠ some 0 := by
  cases hk : m.meta? q.blk with
  | none => simp [Mem.addrOf, hk]
  | some k =>
    have hnz := (hw.placed.base q.blk k hk hb).nonnull
    simp only [Mem.addrOf, hk, hoff, Option.map_some, ne_eq, Option.some.injEq]
    intro h; apply hnz
    have h' : k.addr = 0 := by simpa using h
    simp [h']

end Equiv.Ops

namespace Equiv.Ops.HeapSite
variable [Who]

/-- **`free`'s environment step passes `Mem.free`'s error through** (the error direction of
`free_env_ok`). -/
theorem free_env_err (m : Module) (e : EnvFrame) (dc : Decl) (q : Ptr) (a : BitVec 64) (o : Orc)
    (s : St) (err : Outcome)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.ptr (.val q)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (hp : (PPtr.val q).addr? s.mem = some a) (ha0 : a ≠ 0)
    (hq : q ≠ Ptr.null)
    (hff : (pushed e.attrs s).freeForbiddenVia q.blk (some q) = false)
    (hcut : ∀ m : Mem, ((pushed e.attrs s).setMem m).extFreeCut? q.blk = none)
    (hfam : ∀ k fam, s.mem.fixedOf q.blk = some k → k.kind = .heap fam → fam = .malloc)
    (hr : s.mem.free .malloc (.val q) = .error err) :
    ∃ s', (envStep {} m e : M StepRes).run o s = .ret [] (.error err, s') := by
  have hpa0 : (paramAt dc.paramAttrs 0).nofree = false ∧
      (paramAt dc.paramAttrs 0).nofreeobj = false := by
    rw [paramAt_of_empty hpa]; exact ⟨rfl, rfl⟩
  have hx := freeExec_run {} e dc q o (pushed e.attrs s) hq hpa0 hff hcut hfam
    (by rw [show (pushed e.attrs s).mem = s.mem from rfl, ← PPtr.addr?_val, hp]; simpa using ha0)
  rw [show (pushed e.attrs s).mem = s.mem from rfl, hr] at hx
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    free_prelude e dc q a o s ha hargs hpa hK hp, withLimits, exitLimits, Libc.Res.endsRun,
    Libc.exec, run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
  simp [freeOut]

end Equiv.Ops.HeapSite

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (InstRel)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg DeclId)
open FVM (Orc)
open Equiv.Sim.FreeSim4

namespace Equiv.Sim.FreeErr

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

variable [Who]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl CallTarget Term) in
open Equiv.Ops (blockPtr) in
open Equiv.Ops.HeapSite (PlainActs NofreeYoung) in
/-- **A `free` whose `Mem.free` fails, at a call site** (`NoFrag4Sites.freeCall_sim4X`'s premises,
with the freed local's value `(addr, some [aid])`, `aid` mapped to a `malloc` block `b` from `addr`,
and `Mem.free` of `blockPtr b addr addr` an error `err`): LLVM2Lean's block step at the call stops
with `err` and no events, at every callee table that calls declarations as `Module.call` does. -/
theorem freeCall_err4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .free = none)
    (hok : freeCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hplain : PlainActs s.acts)
    {x : local_id} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId}
    (hx : freeArg? ins = some x)
    (hlx : Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hι : μ.ι.blockOf aid = some (b, addr)) (hb0 : b ≠ 0)
    (hyoung : NofreeYoung s.acts b)
    (hk : ∃ k, s.mem.meta? b = some k)
    (hfam : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → fam = .malloc)
    (hz : s.mem.addrOf (blockPtr b addr addr) ≠ some 0)
    {err : LLVM2Lean.IR.Outcome}
    (hr : s.mem.free .malloc (.val (blockPtr b addr addr)) = .error err) :
    ∃ s', ∀ (call : CallTarget → M Ret), DeclCallOk m o call → ∀ (t : Term) (rest : List Inst),
      (blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ (.call c :: rest))).run o s =
        .ret [] (.error err, s') := by
  obtain ⟨n, fname, x0, anns, pa, rfl, rfl, han, hpaI⟩ := freeCallOk_parts hok
  simp only [freeArg?, Option.some.injEq] at hx
  subst hx
  have hfn : fname = string.ofString "free" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hlib
    revert hlib
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  have hint := lookup_free
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c
  cases hI with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  cases hfe
  simp only at hcn hcal hty hA hfaR hrs hmd htail hcc
  obtain ⟨d, dc, rfl, hd, hnm⟩ : ∃ d dc, callee = .external d ∧ m.decls[d]? = some dc ∧
      string.ofString dc.name = string.ofString "free" := by
    cases hcal with
    | defined _ _ =>
      have := Equiv.Corr.callNameOk_defined hcn; rw [hint] at this; cases this
    | external hd hnm => exact ⟨_, _, rfl, hd, hnm⟩
    | intrinsic hmi =>
      have h0 : Equiv.Corr.memIntr? (string.ofString "free") = none := by
        unfold Equiv.Corr.memIntr?; rw [hint]
      rw [h0] at hmi; cases hmi
  have hname : dc.name = "free" := Equiv.Corr.ofString_inj hnm
  have hb : dc.builtin? = some .free := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "free" = some .free by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.ptr], .void, false⟩ := builtin?_ty hb
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hnf, hpa0⟩ := hdecl d dc hd hb
  have hat0 := hin.meet_empty
  have hnf0 : (dc.attrs.meet {}).nofree = false := by simp [LLVM2Lean.IR.FnAttrs.meet, hnf]
  have hrt : dc.attrs.returnsTwice = false := hin.returnsTwice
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
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  obtain ⟨hpsa, -⟩ := hps.immarg_eq hpaI
  generalize hav : a.val = av at hO
  cases hO with
  | const hc => cases hc
  | loc hsc =>
  rename_i lvl
  obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x0 hsc
  have hlx' : Maps.lookup x0 l = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) := hlx
  rw [hlx'] at hl; cases hl
  cases hv with
  | ptr _ _ hq =>
  cases hq with
  | alloc _ _ b' base' hb' =>
  rw [hι] at hb'; cases hb'
  have hqn : blockPtr b addr addr ≠ LLVM2Lean.IR.Ptr.null := by
    intro h'; exact hb0 (congrArg LLVM2Lean.IR.Ptr.blk h')
  obtain ⟨k, hkb⟩ := hk
  have hp : (LLVM2Lean.IR.PPtr.val (blockPtr b addr addr)).addr? s.mem =
      some (k.addr + (blockPtr b addr addr).off) := by
    simp [LLVM2Lean.IR.PPtr.addr?, LLVM2Lean.IR.Mem.addrOf, hkb]
  have hfam' : ∀ k fam, s.mem.fixedOf (blockPtr b addr addr).blk = some k →
      k.kind = .heap fam → fam = .malloc := by
    intro k fam hk hkind
    simp only [LLVM2Lean.IR.Mem.fixedOf, Option.map_eq_some_iff] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    exact hfam k' fam hk' hkind
  have hq : (s.mem.addrOf (blockPtr b addr addr)).isSome := by
    rw [← LLVM2Lean.IR.PPtr.addr?_val, hp]; rfl
  have hpa' : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have hev' : ∀ p ∈ [a].zip [Val.ptr (.val (blockPtr b addr addr))],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
        Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
    intro p hp'
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp'
    subst hp'
    have hρ' : ρ[lvl]? = some (.ptr (.val (blockPtr b addr addr))) := hρ
    refine ⟨?_, Equiv.Sim.HeapCallSim4.plainVAt_ptr hq⟩
    simp only [hav, LLVM2Lean.IR.Opd.eval_loc hρ']
    rfl
  have htl : (tk == .tail || tk == .musttail) = false := by rcases htk with rfl | rfl <;> rfl
  have hR' : (CallTarget.retAttrs m ⟨.decl d, [.ptr (.val (blockPtr b addr addr))],
      [a].map (·.ty), {}⟩ : M _).run o s = .ret [] (.ok {}, s) := by
    simp only [CallTarget.retAttrs, LLVM2Lean.IR.Code.retAttrs,
      Equiv.Sim.HeapCallSim4.decl?_of hd, pure_bind, hra']; rfl
  obtain ⟨s', hs'⟩ := Equiv.Ops.HeapSite.free_env_err m
    { decl := d, args := [.ptr (.val (blockPtr b addr addr))], argTys := [a].map (·.ty),
      attrs := dc.attrs.meet {} } dc (blockPtr b addr addr) _ o s err hd hb hrep rfl rfl hat0 rfl
    hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) hp
    (fun h0 => hz (by rw [← LLVM2Lean.IR.PPtr.addr?_val, hp, h0])) hqn
    (Equiv.Ops.HeapSite.hff_of_plain hplain hnf0 hyoung _)
    (Equiv.Ops.HeapSite.hcut_of_plain hplain _ b) hfam' hr
  refine ⟨s', ?_⟩
  intro call hc t rest
  simp only [LLVM2Lean.IR.instsB]
  exact Equiv.Sim.FreePoison.run_blockStep_call_err
    (Equiv.Sim.HeapCallSim4.beginCall_decl hd rfl (by rw [hdty]) (by simp [hpsa]) hpa' hra' hrt (by simp) hev')
    htl hR' ((hc _ _ _ _ _).trans
      (Equiv.Sim.FreePoison.call_env_err m d dc _ _ {} o s s' _ _ hd hs'))

end Equiv.Sim.FreeErr
