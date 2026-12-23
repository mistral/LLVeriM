import Equiv.Whole.WalkOkF6
import Equiv.Whole.WildPairsF6Push
import Equiv.Sim.MemIntrSim4
import Equiv.Sim.MemIntrSiteNull
import Equiv.Sim.MemIntrF6Copy
import Equiv.Sim.MemIntrF6Set

/-!
# The memory-intrinsic call site at F6 (`CodeSim6A`)

The F6 twin of `Sim.MemIntrSim4.memIntrSite_core4X`. The per-instruction F6 steps
(`Sim.MemIntrF6Copy.memcpy_step6`/`memmove_step6`, `Sim.MemIntrF6Set.memset_step6`/
`memset_poison_step6`) relate Vellvm's handler to LLVM2Lean's `Intrinsic.exec` by
`MemResultRel.Strict` at `MemF6 ∧ LocalsLive4 ∧ GlobalsLive4`. `memIntrSite_core6` lifts such a
relation to `WalkOkF6.CodeSim6A 0`: an ok step with result `(μ, l, ρ.push .unit, σ', s.setMem m')`,
or UB on both sides.

Compared with F4's core there is no `hcanon`/`hF3` premise: `MemF6` comes whole from the step (its
lock is per byte and there is no `nofrag`), and `CodeLeaf6` holds because the locals do not change.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Bridge (MemMap VState)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkOkF6 (CodeSim6A CodeOk6A LocalsLive6 CodeLeaf6)
open Equiv.Sim.MemIntrSim4 (VRun_memIntr4 VRun_memIntr_ub4 blockStep_intrAt)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.MemIntrSim6

/-- `LocalsLive6` reads only the block records (`meta?`), so a step that keeps them keeps it. -/
theorem LocalsLive6.of_metaSame {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {wild : Bool} (h : LocalsLive6 μ m ex l ρ wild)
    (hms : Equiv.Ops.MetaSame m m') : LocalsLive6 μ m' ex l ρ wild := by
  have hm : m'.meta? = m.meta? := funext hms
  refine ⟨fun x v hx hex p hp => ?_, h.2⟩
  have := h.1 x v hx hex p hp
  cases wild <;>
  · unfold Equiv.Whole.WalkOkF6.LivePtr6 Equiv.Whole.WalkOkF6.StackPtr6 Equiv.Sim.LocalsLive4.HeapPtr
      Equiv.Sim.LocalsLive4.GlobalPtr at this ⊢
    rw [hm]; exact this

/-- `LocalsLive6` with a new register that holds no provenance-free pointer. -/
theorem LocalsLive6.push {μ : MemMap} {m : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {w : Val} {wild : Bool} (h : LocalsLive6 μ m ex l ρ wild)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) : LocalsLive6 μ m ex l (ρ.push w) wild := by
  cases wild
  case true => exact ⟨h.1, trivial⟩
  refine ⟨h.1, fun u hu => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact h.2 u hu
  · exact hw

/-- `Ops.memsetOut` is injective. -/
theorem memsetOut_inj {s : St} {r r' : Except LLVM2Lean.IR.Outcome (Unit × LLVM2Lean.IR.Mem)}
    (h : Equiv.Ops.memsetOut s r = Equiv.Ops.memsetOut s r') : r = r' := by
  rcases r with e | ⟨⟨⟩, m⟩ <;> rcases r' with e' | ⟨⟨⟩, m'⟩ <;>
    simp only [Equiv.Ops.memsetOut] at h
  · cases h; rfl
  · cases h
  · cases h
  · have := congrArg (fun t => match t with | .ret _ (_, s') => s'.mem | _ => m) h
    simp only at this
    exact congrArg (fun x => Except.ok ((), x)) this

section Block
variable [Who]

open Equiv.Sim.MemIntrSite in
open LLVM2Lean.IR (FnTy Arg CallConv TailKind Outcome) in
/-- **`MemIntrSim4.memIntrSite_core4X` at F6.** The result relation is the F6 steps'
(`MemF6 ∧ LocalsLive4 ∧ GlobalsLive4` at the same `μ`); the conclusion is `CodeSim6A 0 Side`, and
`hP` gives `Side` at the ok result. -/
theorem memIntrSite_core6 {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg}
    {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hL0 : LocalsLive6 μ s.mem ex l ρ wild) (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (i : LLVM2Lean.IR.Intrinsic) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (r : Except Outcome (Unit × LLVM2Lean.IR.Mem))
    (hx : (LLVM2Lean.IR.Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s r)
    (hS : Equiv.Ops.MemResultRel.Strict (fun (σ', _) (_, m') => MemF6 μ σ' m' wild Ad)
      (Equiv.Ops.runMemE (memHandler fam bs) σ) r)
    (hV : (∃ σ', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', ()) ∧ VFrameStep σ σ') ∨
      ∃ e, Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ub e)
    (hLm : ∀ m', r = .ok ((), m') → Equiv.Ops.MetaSame s.mem m' ∧ m'.frames = s.mem.frames)
    (hP : ∀ σ' m', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', ()) → r = .ok ((), m') →
      MemF6 μ σ' m' wild Ad → Side μ l (ρ.push .unit) σ' (s.setMem m')) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  have hx' := hx
  have hdvs' : ∀ st : FusedS, locals st = l → globals st = genv →
      args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
        some (bs.map .DVALUE_Base) :=
    fun st h h' => by rw [h, h']; exact hdvs
  generalize hR : Equiv.Ops.runMemE (memHandler fam bs) σ = R at hS hV hP
  revert hLm hP hx'
  cases hS with
  | ub msg why =>
    intro _ hx' _
    refine .inr ⟨msg, why, s, ?_, ?_⟩
    · intro T O r _ hlaw va kv st hs1 hs2 hs3
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      exact VRun_memIntr_ub4 r hlaw n dt fname args anns md va fam hint hfam hpa hfa (fun _ => kv ()) st bs hl
        (hdvs' st hs2 hs3) msg (by rw [hs1]; exact hR)
    · intro call t rest
      simp only [List.singleton_append, LLVM2Lean.IR.instsB]
      exact blockStep_intrAt hat htk hlen hev _ hx'
  | oom e =>
    intro _ _ _
    exfalso
    rcases hV with ⟨_, h, -⟩ | ⟨_, h⟩ <;> cases h
  | val a b hab =>
    intro hLm hx' hP
    obtain ⟨σ', u⟩ := a
    obtain ⟨u', m'⟩ := b
    cases u; cases u'
    have hL' : (Except.ok ((), m') : Except Outcome (Unit × LLVM2Lean.IR.Mem)) = .ok ((), m') := rfl
    have hMF := hab
    have hVf : VFrameStep σ σ' := by
      rcases hV with ⟨_, h, hf⟩ | ⟨_, h⟩
      · cases h; exact hf
      · cases h
    obtain ⟨hms, hfr'⟩ := hLm m' hL'
    have hLf : LFrameStep s (s.setMem m') := by
      obtain ⟨fr, frs, hf⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
        cases h : s.mem.frames with
        | nil => exact absurd h hfr
        | cons fr frs => exact ⟨fr, frs, rfl⟩
      exact ⟨⟨fr, fr, frs, hf, by show m'.frames = _; rw [hfr', hf]⟩, rfl, rfl, rfl, rfl, rfl⟩
    have hms' : ∀ b k, s.mem.meta? b = some k → m'.meta? b = some k := fun b k h => (hms b).trans h
    refine .inl ⟨μ, l, ρ.push .unit, σ', s.setMem m', ⟨MemMap.Le.refl μ, ?_, hMF,
      LocalsLive6.push (LocalsLive6.of_metaSame hL0 hms) (by simp [Equiv.Whole.RelF3.valNoprov]),
      AllocaNew.refl _ _ _ _, AllocaFresh.single (fun _ _ h => by cases h),
      Equiv.Whole.GlueF6Step.CodeKeep6.of4 (Equiv.Sim.CodeSim4.CodeKeep4.of3 (CodeKeep.same hms'
        (fun fr h b hb => ⟨fr, by show fr ∈ m'.frames.head?; rw [hfr']; exact h, hb⟩)
        (fun fr h b hb => ⟨fr, by rw [← hfr']; exact h, hb⟩))),
      hVf, hLf, ?_, ?_, ?_⟩, rfl, hP σ' m' rfl hL' hMF⟩
    · have := Equiv.Whole.WildPairsF6.EnvRel6.push_none (t := LLVM2Lean.IR.Ty.void) (w := .unit) hE
      simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy, hret] using this
    · intro T O r va kv st hs1 hs2 hs3
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      have := VRun_memIntr4 r n dt fname args anns md va fam hint hfam hpa hfa hra hmd (fun _ => kv ()) st bs hl
        (hdvs' st hs2 hs3) σ' () (by rw [hs1]; exact hR)
      rw [← hs2]
      exact this
    · intro call t rest
      simp only [List.singleton_append, LLVM2Lean.IR.instsB]
      exact blockStep_intrAt hat htk hlen hev _ hx'
    · intro x v hx hex addr aid hp
      exact .inl ⟨x, v, addr, hx, hex, hp⟩

end Block

/-! ## The four sites -/

section Sites
variable [Who]
open Equiv.Sim.MemIntrSite
open LLVM2Lean.IR (FnTy Arg CallConv TailKind Outcome Intrinsic)
open Equiv.Ops (MemInv blockPtr)

/-- **The `llvm.memcpy` call site at F6** (`MemIntrSim4.memcpySite_sim4X` at `MemF6`, without
`hsrc`): overlapping ranges are UB on both sides, otherwise `MemF6` holds at the new states
(`MemIntrF6Copy.MemF6.memcpy`). -/
theorem memcpySite_sim6 {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg}
    {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad) (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ []) (gs) (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memcpy)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : ∀ σ' m', Equiv.Ops.runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]),
        .DVALUE_Pointer (sa, some [said]), .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ = .raise_ret (σ', ()) →
      s.mem.memcpy (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) nb.toNat = .ok m' →
      MemF6 μ σ' m' wild Ad → Side μ l (ρ.push .unit) σ' (s.setMem m')) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memcpy, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  refine memIntrSite_core6 hE hL0 hfr n dt fname args anns md .Intr_memcpy hint (Or.inl rfl) hpa hfa hra hmd
    [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]), .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs .memcpy fty largs cc [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev
    ((s.mem.memcpy (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) nb.toNat).map ((), ·)) ?_
    ((MemInv.memcpy μ gs σ s.mem hM.inv hpad da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
      hslo hsoff lsz len vsz vol nb.toNat hn hdacc hsacc hnopad).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL hI => by
        obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
        exact Equiv.Sim.MemIntrF6Copy.MemF6.memcpy hM hI da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
          hslo hsoff lsz len vsz vol nb.toNat hn hr (fun h0 => (hsacc h0).notDead) hL') ?_ ?_ ?_
  · rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inr (.inl rfl)) _ _ hbulk, Equiv.Ops.copyExec_run .memcpy (.inl rfl) fty w ta tb td hp _ _ nb cfg.fp o s hfree]
    simp only [show (Intrinsic.memcpy = Intrinsic.memmove) = False from by simp, ite_false]
  · have hMc := Equiv.Ops.runMemE_memcpy σ da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl
    show (∃ σ', Equiv.Ops.runMemE (handle_memcpy _) σ = _ ∧ _) ∨ ∃ e, Equiv.Ops.runMemE (handle_memcpy _) σ = _
    by_cases hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1 ∧
        sa.toInt ≤ da.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1)
    · rw [hMc.1 hc]; exact readWrite_cases hM.inv.rel da sa daid said _
    · exact .inr (hMc.2 hc)
  · intro m' hL
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
    have hc := Equiv.Sim.MemIntrF6Copy.copyL_memcpy hL'
    exact ⟨hc.metaSame, hc.frames⟩
  · intro σ' m' hr hL hMF
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
    exact hP σ' m' hr hL' hMF

/-- **The `llvm.memmove` call site at F6** (`MemIntrSim4.memmoveSite_sim4X` at `MemF6`, without
`hsrc`; `MemIntrF6Copy.MemF6.memmove`). -/
theorem memmoveSite_sim6 {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg}
    {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad) (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memmove)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : ∀ σ' m', Equiv.Ops.runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]),
        .DVALUE_Pointer (sa, some [said]), .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ = .raise_ret (σ', ()) →
      s.mem.memmove (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) nb.toNat = .ok m' →
      MemF6 μ σ' m' wild Ad → Side μ l (ρ.push .unit) σ' (s.setMem m')) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memmove, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  refine memIntrSite_core6 hE hL0 hfr n dt fname args anns md .Intr_memmove hint (Or.inr (Or.inl rfl))
    hpa hfa hra hmd
    [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]), .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs .memmove fty largs cc [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev
    ((s.mem.memmove (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) nb.toNat).map ((), ·)) ?_
    ((MemInv.memmove μ σ s.mem hM.inv da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
      hslo hsoff lsz len vsz vol nb.toNat hn hdacc hsacc hnopad).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL hI => by
        obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
        exact Equiv.Sim.MemIntrF6Copy.MemF6.memmove hM hI da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
          hslo hsoff lsz len vsz vol nb.toNat hn hr (fun h0 => (hsacc h0).notDead) hL') ?_ ?_ ?_
  · rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inr (.inr rfl)) _ _ hbulk, Equiv.Ops.copyExec_run .memmove (.inr rfl) fty w ta tb td hp _ _ nb cfg.fp o s hfree]
    simp only [ite_true]
  · show (∃ σ', Equiv.Ops.runMemE (handle_memmove _) σ = _ ∧ _) ∨ ∃ e, Equiv.Ops.runMemE (handle_memmove _) σ = _
    rw [Equiv.Ops.runMemE_memmove σ da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl]
    exact readWrite_cases hM.inv.rel da sa daid said _
  · intro m' hL
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
    have hc := Equiv.Sim.MemIntrF6Copy.copyL_memmove hL'
    exact ⟨hc.metaSame, hc.frames⟩
  · intro σ' m' hr hL hMF
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
    exact hP σ' m' hr hL' hMF

/-- **The `llvm.memset` call site at F6, `i8` value** (`MemIntrSim4.memsetSite_sim4X` at `MemF6`;
`MemIntrF6Set.MemF6.memset`). -/
theorem memsetSite_sim6 {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg}
    {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad) (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ []) (gs) (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base (.DVALUE_I 8 v),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base)), .int 8 (.val (Equiv.Bridge.Int.toBV 8 v)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : ∀ σ' m', Equiv.Ops.runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]),
        .DVALUE_I 8 v, .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ = .raise_ret (σ', ()) →
      s.mem.memset (.val (blockPtr b addr base)) (.val (Equiv.Bridge.Int.toBV 8 v)) nb.toNat = .ok m' →
      MemF6 μ σ' m' wild Ad → Side μ l (ρ.push .unit) σ' (s.setMem m')) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  refine memIntrSite_core6 hE hL0 hfr n dt fname args anns md .Intr_memset hint (Or.inr (Or.inr rfl))
    hpa hfa hra hmd
    [.DVALUE_Pointer (addr, some [aid]), .DVALUE_I 8 v, .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs .memset fty largs cc [.ptr (.val (blockPtr b addr base)), .int 8 (.val (Equiv.Bridge.Int.toBV 8 v)),
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev
    ((s.mem.memset (.val (blockPtr b addr base)) (.val (Equiv.Bridge.Int.toBV 8 v)) nb.toNat).map ((), ·))
    (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inl rfl) _ _ hbulk]
        exact Equiv.Ops.memsetExec_run' fty w ta tb td hp _ _ nb cfg.fp o s hfree)
    ((MemInv.memset μ gs σ s.mem hM.inv hpad addr aid b base hι hlo hoff v lsz len vsz vol
      nb.toNat hn hacc).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL hI => by
        obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
        exact Equiv.Sim.MemIntrF6Set.MemF6.memset hM hI addr aid b base hι hlo hoff v lsz len vsz vol _ _
          hn hr hL') ?_ ?_ ?_
  · rw [show memHandler .Intr_memset = handle_memset from rfl, Equiv.Ops.runMemE_memset_i8]; exact writeBytes_cases hM.inv.rel addr aid _
  · intro m' hL
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
    have hc := Equiv.Sim.MemIntrF6Set.copyL_memset hL'
    exact ⟨hc.metaSame, hc.frames⟩
  · intro σ' m' hr hL hMF
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
    exact hP σ' m' hr hL' hMF

/-- **The `llvm.memset` call site at F6, `poison` value** (`MemIntrSim4.memsetSite_sim4_poisonX` at
`MemF6`; `MemIntrF6Set.MemF6.memset_poison`). -/
theorem memsetSite_sim6_poison {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg}
    {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad) (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ []) (gs) (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base .DVALUE_Poison,
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base)), .int 8 .poison,
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : ∀ σ' m', Equiv.Ops.runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]),
        .DVALUE_Poison, .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ = .raise_ret (σ', ()) →
      s.mem.memset (.val (blockPtr b addr base)) .poison nb.toNat = .ok m' →
      MemF6 μ σ' m' wild Ad → Side μ l (ρ.push .unit) σ' (s.setMem m')) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  refine memIntrSite_core6 hE hL0 hfr n dt fname args anns md .Intr_memset hint (Or.inr (Or.inr rfl))
    hpa hfa hra hmd
    [.DVALUE_Pointer (addr, some [aid]), .DVALUE_Poison, .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs .memset fty largs cc [.ptr (.val (blockPtr b addr base)), .int 8 .poison,
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev
    ((s.mem.memset (.val (blockPtr b addr base)) .poison nb.toNat).map ((), ·))
    (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inl rfl) _ _ hbulk]
        exact Equiv.Ops.memsetExec_run' fty w ta tb td hp _ _ nb cfg.fp o s hfree)
    ((MemInv.memset_poison μ gs σ s.mem hM.inv hpad addr aid b base hι hlo hoff lsz len vsz vol
      nb.toNat hn hacc).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL hI => by
        obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
        exact Equiv.Sim.MemIntrF6Set.MemF6.memset_poison hM hI addr aid b base hι hlo hoff lsz len vsz vol _ _
          hn hr hL') ?_ ?_ ?_
  · rw [show memHandler .Intr_memset = handle_memset from rfl, Equiv.Ops.runMemE_memset_poison]
    exact writeBytes_cases hM.inv.rel addr aid _
  · intro m' hL
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
    have hc := Equiv.Sim.MemIntrF6Set.copyL_memset hL'
    exact ⟨hc.metaSame, hc.frames⟩
  · intro σ' m' hr hL hMF
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
    exact hP σ' m' hr hL' hMF

/-- **A memory-intrinsic call that does nothing on both sides** (`MemIntrSiteNull.memIntrSite_noop4X`
at F6): Vellvm's handler returns `σ` unchanged (`hR`), LLVM2Lean's `Intrinsic.exec` keeps the memory
(`hx`), and `MemF6` carries over as it is. -/
theorem memIntrSite_noop6 {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg}
    {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad) (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (i : Intrinsic) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hx : (Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s (.ok ((), s.mem)))
    (hR : Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ, ()))
    (hP : Side μ l (ρ.push .unit) σ (s.setMem s.mem)) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  refine memIntrSite_core6 hE hL0 hfr n dt fname args anns md fam hint hfam hpa hfa hra hmd bs hl hdvs
    i fty largs cc vs hret hbulk hat htk hlen hev (.ok ((), s.mem)) hx ?_
    (.inl ⟨σ, hR, fun _ fr h => ⟨fr, h⟩⟩) (fun m' h => by cases h; exact ⟨fun _ => rfl, rfl⟩) ?_
  · rw [hR]; exact .val (σ, ()) ((), s.mem) hM
  · intro σ' m' h h' _
    rw [hR] at h; cases h; cases h'; exact hP

/-- **A memory-intrinsic call that is UB on both sides** (`MemIntrSiteNull.memIntrSite_bothUB4X` at
F6): Vellvm's handler raises UB (`hR`), LLVM2Lean's `Intrinsic.exec` stops with UB (`hx`). -/
theorem memIntrSite_bothUB6 {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg}
    {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (i : Intrinsic) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (why : String)
    (hx : (Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s (.error (.ub why)))
    (msg : string) (hR : Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ub msg) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  refine memIntrSite_core6 hE hL0 hfr n dt fname args anns md fam hint hfam hpa hfa hra hmd bs hl hdvs
    i fty largs cc vs hret hbulk hat htk hlen hev (.error (.ub why)) hx ?_ (.inr ⟨msg, hR⟩)
    (fun m' h => by cases h) (fun σ' m' h => by rw [hR] at h; cases h)
  rw [hR]; exact .ub msg why

/-! ### Length `0`, `poison` length, `poison`/`null` operands (`MemIntrSiteNull`'s C cases at F6) -/

open Equiv.Sim.MemIntrSite (FillV PtrArgV BadV OpdV)
open Equiv.Sim.MemIntrSiteNull (BadL PtrL BadPair CopyFam memsetExec_run_ptrL memset_len0 memcpy_len0
  memmove_len0 memset_bad_ub memcpy_bad_ub memmove_bad_ub)

/-- **`llvm.memset` at length `0`, or through a `poison`/`null` destination** (`CodeSim6A` twin of
`MemIntrSiteNull.memsetSite_C4X`). Vellvm's arguments are `d` (an `addr_opd4` operand,
`OpdV`), a fill value `x`, the length and the volatile flag; LLVM2Lean's are `q` (`PtrL`), any
`i8` value, `nb` (the same length) and `i1 0`. Either the length is `0` (both sides do nothing, any
destination), or the destination is no allocation's on both sides (`BadV d`, `BadL q`: both sides
are UB at a non-zero length). -/
theorem memsetSite_C6 {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad) (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (d x : dvalue_base) (hd : OpdV d) (hx : FillV x)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base d, .DVALUE_Base x, .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q : LLVM2Lean.IR.PPtr) (hq : PtrL q)
    (v : LLVM2Lean.IR.PVal 8) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hcase : nb.toNat = 0 ∨ (BadV d ∧ BadL q))
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .int 8 v, .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : Side μ l (ρ.push .unit) σ (s.setMem s.mem)) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  have hx' := memsetExec_run_ptrL fty w ta tb td hp q hq v nb cfg.fp o s hfree
  have hpd : PtrArgV d := by
    rcases hd with (rfl | ⟨a, rfl⟩) | ⟨a, i, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  by_cases h0 : nb.toNat = 0
  · refine memIntrSite_noop6 hE hM hL0 hfr n dt fname args anns md .Intr_memset hint (Or.inr (Or.inr rfl))
      hpa hfa hra hmd [d, x, .DVALUE_I lsz len, .DVALUE_I vsz vol] hl hdvs .memset fty largs cc
      [.ptr q, .int 8 v, .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev ?_ ?_ hP
    · rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inl rfl) _ _ hbulk, hx', h0, memset_len0]; rfl
    · exact Equiv.Sim.MemIntrSite.runMemE_memset_len0 σ d x hpd hx lsz len vsz vol (hn ▸ h0)
  · obtain ⟨hbd, hbq⟩ := hcase.resolve_left h0
    obtain ⟨why, hw⟩ := memset_bad_ub s.mem q hbq v nb.toNat h0
    obtain ⟨msg, hR⟩ := Equiv.Sim.MemIntrSite.runMemE_memset_bad_ub σ d x hbd hx lsz len vsz vol
      (hn ▸ h0) hM.inv.rel
    exact memIntrSite_bothUB6 hE hL0 hfr n dt fname args anns md .Intr_memset hint
      (Or.inr (Or.inr rfl)) hpa hfa hra hmd [d, x, .DVALUE_I lsz len, .DVALUE_I vsz vol] hl hdvs
      .memset fty largs cc [.ptr q, .int 8 v, .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk
      hlen hev why (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inl rfl) _ _ hbulk, hx', hw]; rfl) msg hR

/-- **`llvm.memset` with a `poison` length** (`CodeSim6A` twin of
`MemIntrSiteNull.memsetSite_lenPoison4X`): UB on both sides, whatever the destination. -/
theorem memsetSite_lenPoison6 {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (d x : dvalue_base) (hx : FillV x) (vsz : positive) (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base d, .DVALUE_Base x, .DVALUE_Base .DVALUE_Poison, .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q : LLVM2Lean.IR.PPtr) (v : LLVM2Lean.IR.PVal 8)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .int 8 v, .int w .poison, .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  obtain ⟨msg, hR⟩ := Equiv.Sim.MemIntrSite.runMemE_memset_lenPoison σ d x hx vsz vol
  exact memIntrSite_bothUB6 hE hL0 hfr n dt fname args anns md .Intr_memset hint
    (Or.inr (Or.inr rfl)) hpa hfa hra hmd [d, x, .DVALUE_Poison, .DVALUE_I vsz vol] hl hdvs
    .memset fty largs cc [.ptr q, .int 8 v, .int w .poison, .int 1 (.val 0)] hret hbulk hat htk
    hlen hev _ (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inl rfl) _ _ hbulk]
                   exact Equiv.Ops.memsetExec_run_lenPoison fty w ta tb td hp q v cfg.fp o s) msg hR

/-- **`llvm.memcpy`/`memmove` at length `0`, or with a `poison`/`null` operand** (`CodeSim6A` twin
of `MemIntrSiteNull.copySite_C4X`). Vellvm's pointer arguments `da`/`sa` are
`addr_opd4` operands (`OpdV`), LLVM2Lean's `q`/`r` (`PtrL`). Either the length is `0` (both sides
do nothing), or one operand is no allocation's on both sides (both sides UB at a non-zero
length). -/
theorem copySite_C6 {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad) (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam) (ov : Bool) (i : Intrinsic) (hfi : CopyFam ov fam i)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da sa : dvalue_base) (hd : OpdV da) (hs : OpdV sa)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base da, .DVALUE_Base sa, .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q r : LLVM2Lean.IR.PPtr) (hq : PtrL q) (hr : PtrL r)
    (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hcase : nb.toNat = 0 ∨ (BadV da ∧ BadL q) ∨ (BadV sa ∧ BadL r))
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .ptr r, .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : Side μ l (ρ.push .unit) σ (s.setMem s.mem)) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  have hx' := Equiv.Ops.copyExec_run_pp i hfi.intr fty w ta tb td hp q r hq hr nb cfg.fp o s hfree
  have hpv : ∀ a, OpdV a → PtrArgV a := by
    rintro a ((rfl | ⟨x, rfl⟩) | ⟨x, y, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  by_cases h0 : nb.toNat = 0
  · refine memIntrSite_noop6 hE hM hL0 hfr n dt fname args anns md fam hint hfi.fam
      hpa hfa hra hmd [da, sa, .DVALUE_I lsz len, .DVALUE_I vsz vol] hl hdvs i fty largs cc
      [.ptr q, .ptr r, .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev ?_ ?_ hP
    · rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inr hfi.intr) _ _ hbulk, hx', h0, memcpy_len0, memmove_len0]; split <;> rfl
    · rw [hfi.handler]
      exact Equiv.Sim.MemIntrSite.runMemE_transfer_len0 σ ov da sa (hpv _ hd) (hpv _ hs) lsz len vsz vol
        (hn ▸ h0)
  · have hc := hcase.resolve_left h0
    have hbL : BadPair q r := by
      rcases hc with ⟨-, hb⟩ | ⟨-, hb⟩
      · exact .inl ⟨hb, hr⟩
      · exact .inr ⟨hq, hb⟩
    obtain ⟨why, hw⟩ : ∃ why, (if i = .memmove then s.mem.memmove q r nb.toNat
        else s.mem.memcpy q r nb.toNat) = .error (.ub why) := by
      split
      · exact memmove_bad_ub s.mem q r hbL _ h0
      · exact memcpy_bad_ub s.mem q r hbL _ h0
    obtain ⟨msg, hR⟩ := Equiv.Sim.MemIntrSite.runMemE_transfer_bad_ub σ ov da sa hd hs
      (hc.imp (·.1) (·.1)) lsz len vsz vol (hn ▸ h0) hM.inv.rel
    exact memIntrSite_bothUB6 hE hL0 hfr n dt fname args anns md fam hint hfi.fam hpa hfa hra hmd
      [da, sa, .DVALUE_I lsz len, .DVALUE_I vsz vol] hl hdvs i fty largs cc
      [.ptr q, .ptr r, .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev why
      (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inr hfi.intr) _ _ hbulk, hx', hw]; rfl) msg (by rw [hfi.handler]; exact hR)

/-- **`llvm.memcpy`/`memmove` with a `poison` length** (`CodeSim6A` twin of
`MemIntrSiteNull.copySite_lenPoison4X`): UB on both sides, whatever the operands. -/
theorem copySite_lenPoison6 {Side : MemMap → local_env → Env → VState → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam) (ov : Bool) (i : Intrinsic) (hfi : CopyFam ov fam i)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da sa : dvalue_base) (vsz : positive) (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base da, .DVALUE_Base sa, .DVALUE_Base .DVALUE_Poison, .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q r : LLVM2Lean.IR.PPtr)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .ptr r, .int w .poison, .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] wild Ad := by
  obtain ⟨msg, hR⟩ := Equiv.Sim.MemIntrSite.runMemE_transfer_lenPoison σ ov da sa vsz vol
  exact memIntrSite_bothUB6 hE hL0 hfr n dt fname args anns md fam hint hfi.fam hpa hfa hra hmd
    [da, sa, .DVALUE_Poison, .DVALUE_I vsz vol] hl hdvs i fty largs cc
    [.ptr q, .ptr r, .int w .poison, .int 1 (.val 0)] hret hbulk hat htk hlen hev _
    (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inr hfi.intr) _ _ hbulk]
        exact Equiv.Ops.copyExec_run_lenPoison i hfi.intr fty w ta tb td hp q r cfg.fp o s) msg
    (by rw [hfi.handler]; exact hR)

end Sites

end Equiv.Whole.MemIntrSim6
