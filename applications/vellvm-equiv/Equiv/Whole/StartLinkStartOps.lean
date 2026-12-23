import Equiv.Whole.StartLinkPrologue
import Equiv.Whole.ArgvStrChainEnv
import Equiv.Whole.ArgvStrChainExt
import Equiv.Whole.LibCallL4
import Equiv.Whole.LibIOF4
import Equiv.Ops.HeapCallSite
import Equiv.Ops.InitModuleNoOom

/-!
# The start built-ins' steps

The steps `StartLinkPrologue.prologueB_stmt` is made of, between its first step (`machineT_init_fn`,
as `prologueA`) and its last (`mainCallB_stmt`), for the linked module's shape B
(`startB n f main`: `argc` at declaration `n`, `argv` at `n + 1`, StartLinkWfLink.lean:521):

* `callStart_stmt`: the start function's call of a start built-in (`Start.opCall`) suspends its
  frame as `ArgvStrEq.callSusp` (no return attribute, no late claim: `startDecl` has no parameter
  attribute) and pushes the call of the declaration.
* `argcEnv_stmt`: the environment frame of `argc()` (`Libc.execStart .argc`, Start.lean:136) reads
  one environment answer, `1`, and returns `argcV`; only the env counter moves.
* `argvEnv_stmt`: the environment frame of `argv(argc = 1)` (`Libc.startVec 1 false`,
  Start.lean:113-130) reads `1 + len` environment answers (`Libc.startVecAnswers [file]`), draws two
  internal answers, `o.int t` for the strings' block `str` and `o.int (t + 1)` for the pointers'
  block `arr` (`t` the int counter at the step: the step's only internal draws, in block order),
  writes them (`StartLinkPrologue.argvMem`) and returns `arr`.
* `startOpCycle_stmt`: a start built-in's call is 4 silent steps (call, the env frame's `init`,
  its step, `fnResume`), given its env step's result.
* `mainCallB_stmt`: the start function's call of `main` with `argc`, `argv` (`CallF4`) suspends it
  as `startSuspB`.

The resume of the start frame after an env return is `StartLinkPrologue.machineT_resume_plain`
(proved).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkStartOps
set_option autoImplicit false

open Equiv.Whole.StartLinkWf (startB)
open Equiv.Whole.StartLink (StartFileOk)
open Equiv.Whole.StartLinkPrologue (Silent argcV argvMem startSuspB StartShapeB MainPlain)
open Equiv.Whole.ArgvStrEq (callSusp envOf)
open Equiv.Whole.ArgvStrEq.ChainRet (resumeFr)

/-- The call of the start built-in `op` (`Start.opCall`'s `Call`). -/
def opC (op : Libc.StartFn) (d : DeclId) (args : List Opd) : Call :=
  { callee := .external d, fty := op.ty,
    args := (op.ty.params.zip args).map (fun (t, o) => { ty := t, val := o }) }

theorem opCall_eq (op : Libc.StartFn) (d : DeclId) (args : List Opd) :
    Start.opCall op d args = .call (opC op d args) := rfl

/-- The call target of the start built-in `op` at declaration `d` with the argument values `ws`
(`LibCallL4.beginCall_decl`'s). -/
def opT (op : Libc.StartFn) (d : DeclId) (args : List Opd) (ws : List Val) : CallTarget :=
  ⟨.decl d, ws, (opC op d args).args.map (·.ty), {}⟩

/-- The environment frame of that call (`init`, `ArgvStrEq.envOf`). -/
def opEnv (op : Libc.StartFn) (d : DeclId) (args : List Opd) (ws : List Val) : EnvFrame :=
  envOf (opT op d args ws) d (Start.startDecl op)

/-- **The call of a start built-in**: at the start function's instruction `Start.opCall op d args`,
the operands evaluating to the plain values `ws`, one silent step suspends the frame
(`callSusp`) and pushes the call of declaration `d`, at the same state. -/
def callStart_stmt : Prop :=
  ∀ (lm : Module) (o : Orc) (fr : FnFrame) (caller : Func) (b : Block) (op : Libc.StartFn) (d : DeclId)
    (args : List Opd) (ws : List Val) (st : List CallFrame) (s : St),
    lm.funcs[fr.fn]? = some caller → caller.blocks[fr.blk]? = some b →
    b.insts[fr.pc]? = some (Start.opCall op d args) → lm.decls[d]? = some (Start.startDecl op) →
    args.length = op.ty.params.length → ws.length = args.length →
    (∀ (j : Nat) (a : Opd) (w : Val), args[j]? = some a → ws[j]? = some w →
      haveI : Who := Who.main
      Equiv.Sim.InstrF4Mem.EvalsTo fr.env a o s w ∧ Equiv.Sim.CallF3.PlainVS (o := o) s w) →
    machineT {} lm o (.exec (.fn fr) st, s) =
      .ret [] (.inl (.call (opT op d args ws)
        (.fn (haveI : Who := Who.main; callSusp {} fr (opC op d args) ws false) :: st), s))

/-- **`argc()`'s step**: one environment answer `1` at `s.ticks.env`; the result `argcV`; only the
env counter moves. The live activations leave `inaccessiblemem` and `errnomem` unrestricted
(`Act.kindsFree`; the start function's are `{}`'s). -/
def argcEnv_stmt : Prop :=
  ∀ (lm : Module) (o : Orc) (n : Nat) (s : St),
    lm.decls[n]? = some (Start.startDecl .argc) → s.acts.all (·.kindsFree) = true →
    o.env s.ticks.env = 1 →
    (haveI : Who := Who.main; (envStep {} lm (opEnv .argc n [] []) : M StepRes)).run o s =
      .ret [] (.ok (.inr (.inl (.ret argcV))), HasTicks.bump s .env)

/-- The state after `argv(1)`'s step from `s`: the int counter `+ 2`, the env counter
`+ (1 + len)`, the memory `m2` after the two allocations with the `argv` contents written. -/
def argvSt (s : St) (file : String) (str arr : Ptr) (m2 : Mem) : St :=
  { s with ticks := { int := s.ticks.int + 2, env := s.ticks.env + (1 + file.utf8ByteSize) },
           mem := argvMem m2 file str arr }

/-- **`argv(argc = 1)`'s step** (`startVec 1 false`): the env oracle answers
`startVecAnswers [file]` from `s.ticks.env` on; the strings' block is placed from the draw at
`s.ticks.int`, the pointers' block from the next one; both are written (`argvMem`); the result is
the pointers' block. -/
def argvEnv_stmt : Prop :=
  ∀ (lm : Module) (o : Orc) (n : Nat) (s : St) (file : String) (str : Ptr) (m1 : Mem) (arr : Ptr)
    (m2 : Mem),
    lm.decls[n + 1]? = some (Start.startDecl .argv) → s.acts.all (·.kindsFree) = true →
    StartFileOk file →
    (∀ i < (Libc.startVecAnswers [file]).length,
      o.env (s.ticks.env + i) = (Libc.startVecAnswers [file])[i]!) →
    s.mem.allocGlobal (file.utf8ByteSize + 1) 8 false (o.int s.ticks.int) = .ok (str, m1) →
    m1.allocGlobal 16 8 false (o.int (s.ticks.int + 1)) = .ok (arr, m2) →
    (haveI : Who := Who.main;
      (envStep {} lm (opEnv .argv (n + 1) [.loc 0] [argcV]) : M StepRes)).run o s =
      .ret [] (.ok (.inr (.inl (.ret (.ptr (.val arr))))), argvSt s file str arr m2)

/-- **A start built-in's call, whole**: 4 silent steps (`callStart_stmt`; the env frame's `init`,
`ArgvStrEq.machineT_init_decl`; its step, given here as `hE`; `fnResume` of its plain result `v`,
`StartLinkPrologue.machineT_resume_plain`) from the start function at the call to the start
function after it, `v` bound. -/
def startOpCycle_stmt : Prop :=
  ∀ (lm : Module) (o : Orc) (fr : FnFrame) (caller : Func) (b : Block) (op : Libc.StartFn) (d : DeclId)
    (args : List Opd) (ws : List Val) (st : List CallFrame) (s s' : St) (v : Val),
    lm.funcs[fr.fn]? = some caller → caller.blocks[fr.blk]? = some b →
    b.insts[fr.pc]? = some (Start.opCall op d args) → lm.decls[d]? = some (Start.startDecl op) →
    args.length = op.ty.params.length → ws.length = args.length →
    (∀ (j : Nat) (a : Opd) (w : Val), args[j]? = some a → ws[j]? = some w →
      haveI : Who := Who.main
      Equiv.Sim.InstrF4Mem.EvalsTo fr.env a o s w ∧ Equiv.Sim.CallF3.PlainVS (o := o) s w) →
    (haveI : Who := Who.main; (envStep {} lm (opEnv op d args ws) : M StepRes)).run o s =
      .ret [] (.ok (.inr (.inl (.ret v))), s') →
    (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s' v) →
    Silent lm o 4 (.exec (.fn fr) st, s)
      (.exec (.fn (haveI : Who := Who.main; resumeFr (callSusp {} fr (opC op d args) ws false) v)) st,
        s')

/-- **The call of `main`, shape B**: the start function at its instruction 2, scope `argc`, `argv`
(`arr` a block of `s`), calls `main` with them in one silent step, suspended as `startSuspB`. -/
def mainCallB_stmt : Prop :=
  ∀ (lm : Module) (o : Orc) (n : Nat) (f : FnId) (main : Func) (arr : Ptr) (k : BlockMeta)
    (st : List CallFrame) (s : St),
    StartShapeB lm n f main → MainPlain main → s.mem.meta? arr.blk = some k →
    machineT {} lm o (.exec (.fn { fn := Start.startFn lm, blk := 0, pc := 2,
                                   env := #[argcV, .ptr (.val arr)] }) st, s) =
      .ret [] (.inl (.call ⟨.fn f, [argcV, .ptr (.val arr)], [.int 32, .ptr], {}⟩
        (.fn (startSuspB lm f main arr) :: st), s))

/-! ## The proofs -/

theorem startDecl_attrs (op : Libc.StartFn) : (Start.startDecl op).attrs.meet {} = {} := by
  cases op <;> decide
theorem startDecl_paramAttrs (op : Libc.StartFn) : (Start.startDecl op).paramAttrs = [] := rfl
theorem startDecl_builtin (op : Libc.StartFn) : (Start.startDecl op).builtin? = some (.start op) := by
  cases op <;> decide +kernel

theorem start_prelude (op : Libc.StartFn) (e : EnvFrame) (o : Orc) (s : St) (ws : List Val)
    (ha : e.attrs = {}) (hargs : e.args = ws) (hp : Val.hasPoisonList ws = false)
    (hK : s.acts.all (·.kindsFree) = true)
    (hc : (haveI : Who := Who.main; (checkArgs "library call argument" Libc.builtinChecks [] ws : M (List Val))).run o s = .ret [] (.ok ws, s)) :
    (haveI : Who := Who.main; (Libc.prelude (.start op) e (Start.startDecl op) : M (List Val))).run o s = .ret [] (.ok ws, s) := by
  letI : Who := Who.main
  have hk := kindExcluded?_of_kindsFree hK (Libc.Fn.start op).effects
  have h2 : ({} : MemEffects).coversWrites ((Libc.Fn.start op).effectsOn ws) = true := by cases op <;> rfl
  have h3 : ({} : MemEffects).readNoneExcluded? ((Libc.Fn.start op).effectsOn ws) = none := by cases op <;> rfl
  simp [Libc.prelude, ha, hargs, startDecl_paramAttrs, SemM.run_bind, hp, hc, h2, h3]
  simp only [hk]; rfl


theorem argcEnv : argcEnv_stmt := by
  intro lm o n s hd hK he
  letI : Who := Who.main
  have hpre := start_prelude .argc (opEnv .argc n [] []) o s [] (startDecl_attrs _) rfl rfl hK rfl
  have hrep : lm.replaces? (.start .argc) = none := rfl
  have hex : (opEnv .argc n [] []).exit = none := rfl
  have hst : (opEnv .argc n [] []).started = false := rfl
  have hdl : (opEnv .argc n [] []).decl = n := rfl
  have hat : (opEnv .argc n [] []).attrs = {} := startDecl_attrs _
  have hpend : Libc.pending (.start .argc) (opEnv .argc n [] []) (Start.startDecl .argc) s.acts lm = none := by
    have hr : ({} : FnAttrs).mem.readExcluded? ((Libc.Fn.start .argc).effectsOn (opEnv .argc n [] []).args) = none := rfl
    have hs : (Libc.Fn.start .argc).maySync = false := rfl
    simp [Libc.pending, hat, hr, kindReadExcluded?_of_kindsFree hK, hs]
  simp [envStep, hex, hst, hdl, hat, hpend, builtinResult, Module.decl?, hd, startDecl_builtin, SemM.run_bind, hpre, hrep, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, Libc.execStart, Equiv.Whole.LibIOF4.L.run_memRead_size]
  have ht : ∀ a, o.env (HasTicks.tick (s.setActs (({} : FnAttrs).envAct a :: s.acts)) ChoiceKind.env) = 1 := fun _ => he
  simp [ht, Libc.startLimit, Equiv.Whole.LibIOF4.L.exitParams_empty, startDecl_paramAttrs]
  exact ⟨rfl, rfl⟩

theorem opC_args_plain (op : Libc.StartFn) (d : DeclId) (args : List Opd) :
    (opC op d args).args.all (fun a => a.attrs == {}) = true := by
  simp [opC, List.all_map]

theorem callStart : callStart_stmt := by
  intro lm o fr caller b op d args ws st s hf hb hi hd hlen hwl hev
  letI : Who := Who.main
  have hargs_len : (opC op d args).args.length = ws.length := by
    simp [opC, List.length_zip, hlen, hwl]
  have hev' : ∀ p ∈ (opC op d args).args.zip ws, (p.1.val.eval fr.env : M Val).run o s = .ret [] (.ok p.2, s) ∧
      Equiv.Whole.LibCallL4.PlainVAt o s p.2 := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
    have hj1 : j < (opC op d args).args.length := by simp at hj; omega
    have hj2 : j < ws.length := by simp at hj; omega
    have hja : j < args.length := by simp [opC] at hj1; omega
    have hjt : j < op.ty.params.length := by omega
    have hpe : p = ((opC op d args).args[j], ws[j]) := by rw [← hpj]; simp
    subst hpe
    obtain ⟨he, hw⟩ := hev j args[j] ws[j] (by simp [hja]) (by simp [hj2])
    have hv : (opC op d args).args[j].val = args[j] := by simp [opC]
    refine ⟨?_, hw⟩
    rw [hv]
    have := he (fun v => (pure v : M Val))
    simpa using this
  have hbc := Equiv.Whole.LibCallL4.beginCall_decl (cfg := {}) (m := lm) (o := o) (caller := caller)
    (ρ := fr.env) (fty := op.ty) (tk := .none) (cc := none) hd rfl (by cases op <;> rfl) (opC_args_plain op d args)
    (by simp [startDecl_paramAttrs]) rfl (by cases op <;> rfl) hargs_len hev'
  have hs : (fnStep {} lm fr : M StepRes).run o s = .ret [] (.ok (.inr (.inr (opT op d args ws,
      .fn (callSusp {} fr (opC op d args) ws false)))), s) := by
    have hi' : b.insts[fr.pc]? = some (.call ⟨.external d, op.ty, (opC op d args).args, {}, {}, .none, {}, none⟩) := hi
    have hcl : CalleeLate.of lm ws false (.decl d) = {} :=
      Equiv.Whole.LibCallL4.calleeLate_decl hd (by simp [startDecl_paramAttrs])
    have hra : (CallTarget.retAttrs lm (opT op d args ws) : M _) = pure {} := by
      simp only [CallTarget.retAttrs, opT, Code.retAttrs, Equiv.Whole.LibCallL4.decl?_of hd, pure_bind]; rfl
    simp only [fnStep, func?_of hf, block?_of hb, pure_bind, hi']
    rw [run_bind_ret hbc]
    simp only [opT] at hra
    simp only [hra, pure_bind, show ((TailKind.none == .tail || TailKind.none == .musttail) = false) from rfl, Bool.false_eq_true, ↓reduceIte]
    simp only [hcl]
    rfl
  rw [Equiv.Whole.ArgvStrEq.machineT_of_fnStep hs]; rfl

theorem machineT_of_envStep {o : Orc} {m : Module} {e : EnvFrame} {st : List CallFrame} {s s' : St}
    {r : Except Outcome StepRes}
    (h : (haveI : Who := Who.main; (envStep {} m e : M StepRes).run o s) = .ret [] (r, s')) :
    machineT {} m o (.exec (.env e) st, s) = .ret [] (route (Except.map (FVM.execK st) r, s')) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (envStep {} m e : M StepRes).run o s = _
  rw [h]; rfl

theorem opC_attrs (op : Libc.StartFn) (d : DeclId) (args : List Opd) :
    ∀ a ∈ (opC op d args).args, a.attrs = {} := by
  intro a ha; simp only [opC, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; rfl

theorem startOpCycle : startOpCycle_stmt := by
  intro lm o fr caller b op d args ws st s s' v hf hb hi hd hlen hwl hev hE hv
  letI : Who := Who.main
  refine ⟨_, callStart lm o fr caller b op d args ws st s hf hb hi hd hlen hwl hev, ?_⟩
  refine ⟨_, Equiv.Whole.ArgvStrEq.machineT_init_decl (c := opT op d args ws) rfl hd, ?_⟩
  refine ⟨_, machineT_of_envStep hE, ?_⟩
  refine ⟨_, Equiv.Whole.StartLinkPrologue.machineT_resume_plain hf rfl rfl rfl (opC_attrs op d args) hv, rfl⟩

open Equiv.Whole.StartLinkPrologue (mainC) in
theorem plainV_argcV : (haveI : Who := Who.main; Equiv.Sim.InstrF2.PlainV argcV) := by
  letI : Who := Who.main
  intro what _
  unfold checkAttrsAll
  simp [argcV, ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
    ValMd.applyLeaf]
  intro h; exact absurd rfl h

open Equiv.Whole.StartLinkPrologue (mainC) in
open Equiv.Whole.StartLinkWf (tyB) in
theorem mainCallB : mainCallB_stmt := by
  rintro lm o n f main arr k st s ⟨hty, hf, hst, -, -⟩ ⟨hpa, hra, hcc⟩ hk
  letI : Who := Who.main
  have hC : Equiv.Sim.CallF4.CallF4 (o := o) lm #[argcV, .ptr (.val arr)] (mainC f main [.loc 0, .loc 1]) f main
      [argcV, .ptr (.val arr)] s := by
    refine ⟨rfl, hf, rfl, by simp [mainC, hty, tyB], by simp [mainC, hty, tyB], rfl, rfl, rfl,
      hcc, hpa, hra, by simp [mainC, hty, tyB], ?_, ?_⟩
    · intro j a w ha hw
      rcases j with _ | _ | j <;> simp [mainC, hty, tyB] at ha hw <;> subst ha hw <;>
        exact Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc rfl)
    · intro w hw
      simp at hw
      rcases hw with rfl | rfl
      · exact Equiv.Sim.CallF3.plainVS_of_plainV plainV_argcV
      · exact Equiv.Sim.CallF3.plainVS_ptr hk
  have h2 := Equiv.Whole.ArgvStrEq.machineT_call_def (o := o) (st := st)
    (fr := { fn := Start.startFn lm, blk := 0, pc := 2, env := #[argcV, .ptr (.val arr)] }) hst rfl rfl hC (by simp) (by simp)
  rw [h2]
  simp [startSuspB, mainC, hty, tyB]

/-- The bytes of an `[n+1 x i8]` initialiser of the bytes `bs` over a block of its size: `bs`'s
bytes (an `i8` has no padding, and the block has no tail). -/
theorem encodeInit_bytes (bs : List UInt8) (n : Nat) (hn : bs.length = n + 1) :
    encodeInit (.arr (n + 1) (.int 8)) (.agg (bs.map fun b => .int 8 (.val b.toBitVec))) (n + 1) =
      bs.map fun (b : UInt8) => Byte.ofBits (BitVec.ofNat 8 b.toNat) := by
  have he : encode (.arr (n + 1) (.int 8)) (.agg (bs.map fun b => .int 8 (.val b.toBitVec))) =
      bs.map fun (b : UInt8) => Byte.ofBits (BitVec.ofNat 8 b.toNat) := by
    rw [← hn]
    simp [encode, List.map_map, Function.comp_def,
      show (Ty.int 8).allocSize = 1 from rfl, show (Ty.int 8).storeSize = 1 from rfl,
      Byte.poisons, PVal.encode, Bytes.ofRaw]
    clear hn
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [ih]
  obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_eq_add_one hn)
  have hpz : (encode (.arr (n + 1) (.int 8)) (.agg ((x :: xs').map fun b => .int 8 (.val b.toBitVec)))).all (· == Byte.poison) = false := by
    rw [he]; simp [Byte.poison, Byte.ofBits]
  rw [he] at hpz
  simp only [encodeInit, he, hpz, Bool.false_eq_true, ↓reduceIte, Ty.storeSize_arr,
    show (Ty.int 8).allocSize = 1 from rfl]
  simp only [Nat.mul_one, Nat.sub_self, List.replicate_zero, List.append_nil]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Ty.isPad, show (Ty.int 8).allocSize = 1 from rfl, show (Ty.int 8).storeSize = 1 from rfl,
      Nat.mod_one]
    rcases i with _ | i <;> simp

/-- The bytes of a `[2 x ptr]` initialiser over a 16-byte block: the two pointers' bytes. -/
theorem encodeInit_ptr2 (p q : Ptr) :
    encodeInit (.arr 2 .ptr) (.agg [.ptr (.val p), .ptr (.val q)]) 16 =
      encode .ptr (.ptr (.val p)) ++ encode .ptr (.ptr (.val q)) := by
  have he : encode (.arr 2 .ptr) (.agg [.ptr (.val p), .ptr (.val q)]) =
      encode .ptr (.ptr (.val p)) ++ encode .ptr (.ptr (.val q)) := by
    simp [encode, show (Ty.ptr).allocSize = 8 from rfl, show (Ty.ptr).storeSize = 8 from rfl]
  have hpz : (encode .ptr (.ptr (.val p)) ++ encode .ptr (.ptr (.val q))).all (· == Byte.poison) = false := by
    simp [encode, PPtr.encode, Ptr.frags, Byte.poison]
  simp only [encodeInit, he, hpz, Bool.false_eq_true, ↓reduceIte]
  apply List.ext_getElem
  · simp [length_encode, show (Ty.ptr).allocSize = 8 from rfl, show (Ty.ptr).storeSize = 8 from rfl, Ty.storeSize_arr]
  · intro i h1 h2
    simp [Ty.isPad, show (Ty.ptr).allocSize = 8 from rfl, show (Ty.ptr).storeSize = 8 from rfl]
    intro h; have := Nat.mod_lt i (by decide : 8 > 0); omega


/-- The UTF-8 bytes' count. -/
theorem utf8_length (file : String) : file.toUTF8.toList.length = file.utf8ByteSize := by
  rw [Equiv.Corr.ba_toList, Array.length_toList, ByteArray.size_data]; rfl

/-- `chooseEnvs` reads the env answers `ks` from the env counter on and moves only it. -/
theorem run_chooseEnvs_ans (o : Orc) : ∀ (ks : List Nat) (s : St),
    (∀ i < ks.length, o.env (s.ticks.env + i) = ks[i]!) →
    (haveI : Who := Who.main; (chooseEnvs ks.length : M (List Nat))).run o s =
      .ret [] (.ok ks, { s with ticks := ⟨s.ticks.int, s.ticks.env + ks.length⟩ })
  | [], s, _ => by simp [chooseEnvs]
  | k :: ks, s, h => by
    letI : Who := Who.main
    have h0 : o.env s.ticks.env = k := by simpa using h 0 (by simp)
    have ih := run_chooseEnvs_ans o ks (HasTicks.bump s .env) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [HasTicks.bump, HasTicks.ticks, Ticks.bump, Nat.add_assoc, Nat.add_comm 1 i] using this)
    simp only [List.length_cons, chooseEnvs]
    rw [SemM.run_bind_ok (x := (chooseEnv : M Nat)) rfl, T.prepend_nil]
    rw [SemM.run_bind_ok ih, T.prepend_nil, SemM.run_pure]
    simp only [HasTicks.tick, Orc.get_env, HasTicks.ticks, Ticks.get, h0]
    congr 3
    ext <;> simp [Equiv.Whole.F6OracleTick.ticks_bump_env_int] <;> (try show (HasTicks.ticks (HasTicks.bump s .env)).env + _ = _) <;> (try rw [HasTicks.ticks_bump]) <;> simp [Ticks.bump] <;> omega

/-- `startByte` inverts the start answers' encoding (`b - 1`) of a non-NUL byte. -/
theorem startByte_pred (b : UInt8) (hb : b ≠ 0) : Libc.startByte (b.toNat - 1) = b := by
  have h1 : b.toNat < 256 := b.toNat_lt
  have h2 : b.toNat ≠ 0 := fun h => hb (UInt8.toNat_inj.mp (by simpa using h))
  apply UInt8.toNat_inj.mp
  simp only [Libc.startByte]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat - 1 < 255), Nat.sub_add_cancel (by omega)]
  simp

/-- The start answers of one string: its length, then its bytes. -/
theorem startVecAnswers_one (file : String) :
    Libc.startVecAnswers [file] = file.utf8ByteSize :: file.toUTF8.toList.map (·.toNat - 1) := by
  simp [Libc.startVecAnswers]

/-- **`startVec 1 false`'s run**: the `1 + len` env answers, then the two internal draws at
`s.ticks.int` (the strings' block) and `s.ticks.int + 1` (the pointers' block), in block order; the
two `initGlobal` writes and the `return` that follow draw nothing. -/
theorem run_startVec_one (o : Orc) (s : St) (file : String) (str arr : Ptr) (m1 m2 : Mem)
    (hfile : StartFileOk file)
    (hev : ∀ i < (Libc.startVecAnswers [file]).length,
      o.env (s.ticks.env + i) = (Libc.startVecAnswers [file])[i]!)
    (ha1 : s.mem.allocGlobal (file.utf8ByteSize + 1) 8 false (o.int s.ticks.int) = .ok (str, m1))
    (ha2 : m1.allocGlobal 16 8 false (o.int (s.ticks.int + 1)) = .ok (arr, m2)) :
    (haveI : Who := Who.main; (Libc.startVec 1 false : M Libc.Res)).run o s =
      .ret [] (.ok (.ret (.ptr (.val arr))), { s with ticks := { int := s.ticks.int + 2, env := s.ticks.env + (1 + file.utf8ByteSize) }, mem := argvMem m2 file str arr }) := by
  letI : Who := Who.main
  rw [startVecAnswers_one] at hev
  have h0 : o.env s.ticks.env = file.utf8ByteSize := by simpa using hev 0 (by simp)
  obtain ⟨ks, hks⟩ : ∃ ks, ks = file.toUTF8.toList.map (·.toNat - 1) := ⟨_, rfl⟩
  rw [← hks] at hev
  have hkl : ks.length = file.utf8ByteSize := by rw [hks, List.length_map, utf8_length]
  have hE := run_chooseEnvs_ans o ks (HasTicks.bump s .env) (fun i hi => by
      have := hev (i + 1) (by simp; omega)
      simpa [HasTicks.bump, HasTicks.ticks, Ticks.bump, Nat.add_assoc, Nat.add_comm 1 i] using this)
  rw [hkl] at hE
  have hL := hfile.2
  simp only [Libc.startLimit] at hL
  simp [Libc.startVec, Libc.startLimit, chooseEnvs, SemM.run_bind, HasTicks.tick, h0]
  simp only [show ¬ (2097152 < file.utf8ByteSize + 1 + 16) by omega, ite_false]
  rw [SemM.run_bind_ok hE, T.prepend_nil]
  have hq : ∀ x : St, o.get ChoiceKind.int (HasTicks.tick x ChoiceKind.int) = o.int x.ticks.int := fun _ => rfl
  rw [SemM.run_bind_ok (x := (FVM.chooseInt : M Nat)) rfl, T.prepend_nil]
  simp only [hq]
  rw [SemM.run_bind_ok (Equiv.Whole.ArgvStrEq.run_liftMem_ok (by exact ha1)), T.prepend_nil]
  rw [SemM.run_bind_ok (x := (FVM.chooseInt : M Nat)) rfl, T.prepend_nil]
  simp only [hq]
  have ht1 : ∀ x : St, x.ticks = { int := s.ticks.int, env := s.ticks.env + 1 + file.utf8ByteSize } →
      (HasTicks.bump x ChoiceKind.int).ticks.int = s.ticks.int + 1 := by
    intro x hx; rw [Equiv.Whole.F6OracleTick.ticks_bump_int, hx]
  rw [SemM.run_bind_ok (Equiv.Whole.ArgvStrEq.run_liftMem_ok (by
    show m1.allocGlobal 16 8 false (o.int _) = _
    rw [St.ticks_setMem, ht1 _ (by simp [HasTicks.bump, HasTicks.ticks, Ticks.bump])]; exact ha2)), T.prepend_nil]
  have hb : Libc.startBytes [file.utf8ByteSize] (List.map Libc.startByte ks) = file.toUTF8.toList ++ [0] := by
    have : List.map Libc.startByte ks = file.toUTF8.toList := by
      rw [hks, List.map_map]
      conv => rhs; rw [← List.map_id file.toUTF8.toList]
      apply List.map_congr_left
      intro b hb; exact startByte_pred b (hfile.1 b hb)
    simp [Libc.startBytes, this, ← utf8_length]
  obtain ⟨x1, -, hp1, hm1⟩ := Mem.alloc_eq_ok ha1
  obtain ⟨x2, -, hp2, hm2⟩ := Mem.alloc_eq_ok ha2
  have hk1 : ∃ k, m2.meta? str.blk = some k ∧ k.size = file.utf8ByteSize + 1 := by
    subst hm1 hm2 hp1 hp2
    exact ⟨_, by simp only [Mem.meta?]; exact Equiv.Whole.StartLinkPrologue.push2_fst _ _ _, rfl⟩
  have hk2 : ∃ k, m2.meta? arr.blk = some k ∧ k.size = 16 := by
    subst hm1 hm2 hp1 hp2
    exact ⟨_, by simp only [Mem.meta?]; simpa using Equiv.Whole.StartLinkPrologue.push2_snd _ _ _, rfl⟩
  have hso : str.off = 0 := by rw [hp1]
  have hst : str = { str with off := str.off + BitVec.ofNat 64 0 } := by simp
  clear hm1 hm2 hp2 ha1 ha2
  obtain ⟨k1, hk1, hk1s⟩ := hk1
  obtain ⟨k2, hk2, hk2s⟩ := hk2
  rw [hb]
  have hw1 := Equiv.Ops.InitModuleNoOom.initGlobal_ok (m := m2) (b := str.blk)
    (t := .arr (file.utf8ByteSize + 1) (.int 8))
    (v := .agg ((file.toUTF8.toList ++ [0]).map fun (b : UInt8) => Val.int 8 (.val b.toBitVec))) rfl hk1
    (by simp [Ty.admits]; exact utf8_length file)
    (by simp [hk1s, Ty.storeSize_arr, show (Ty.int 8).allocSize = 1 from rfl])
  rw [hk1s, encodeInit_bytes _ _ (by rw [List.length_append, utf8_length]; rfl)] at hw1
  have hw2 := Equiv.Ops.InitModuleNoOom.initGlobal_ok
    (m := m2.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes file)) (b := arr.blk)
    (t := .arr 2 .ptr) (v := .agg [.ptr (.val str), .ptr (.val Ptr.null)]) rfl (by rw [Mem.meta?_writeBytes]; exact hk2)
    (by simp [Ty.admits]) (by simp [hk2s, Ty.storeSize_arr]; exact Nat.le_refl _)
  rw [hk2s, encodeInit_ptr2] at hw2
  have hoff : Libc.startOffsets [file.utf8ByteSize] 0 = [0] := rfl
  have hstr : ({ blk := str.blk, off := str.off + BitVec.ofNat 64 0, tags := str.tags } : Ptr) = str := by
    simp
  simp only [hoff, List.map_cons, List.map_nil, List.cons_append, List.nil_append, hstr]
  rw [SemM.run_bind_ok (by rw [run_memWrite]; simp only [StG.setMem]; rw [hw1]), T.prepend_nil]
  rw [SemM.run_map, run_memWrite]
  simp only [StG.setMem]
  rw [show Equiv.Ops.MemInvLateExamples.strBytes file = List.map (fun (b : UInt8) => Byte.ofBits (BitVec.ofNat 8 b.toNat)) (file.toUTF8.toList ++ [0]) from rfl] at hw2
  rw [hw2]
  rw [T.map_ret]
  simp only [Except.map, argvMem]
  congr 2
  rw [show s.ticks.env + (1 + file.utf8ByteSize) = s.ticks.env + 1 + file.utf8ByteSize by omega]
  rfl

theorem argvEnv : argvEnv_stmt := by
  intro lm o n s file str m1 arr m2 hd hK hfile hev ha1 ha2
  letI : Who := Who.main
  have hsv : ∀ s0 : St, s0.ticks = s.ticks → s0.mem = s.mem →
      (Libc.startVec 1 false : M Libc.Res).run o s0 =
      .ret [] (.ok (.ret (.ptr (.val arr))), { s0 with ticks := { int := s.ticks.int + 2, env := s.ticks.env + (1 + file.utf8ByteSize) }, mem := argvMem m2 file str arr }) := by
    intro s0 ht hm
    have := run_startVec_one o s0 file str arr m1 m2 hfile (by rw [ht]; exact hev) (by rw [hm, ht]; exact ha1) (by rw [ht]; exact ha2)
    rw [this, ht]
  have hpre := start_prelude .argv (opEnv .argv (n+1) [.loc 0] [argcV]) o s [argcV] (startDecl_attrs _) rfl rfl hK rfl
  have hrep : lm.replaces? (.start .argv) = none := rfl
  have hex : (opEnv .argv (n+1) [.loc 0] [argcV]).exit = none := rfl
  have hst : (opEnv .argv (n+1) [.loc 0] [argcV]).started = false := rfl
  have hdl : (opEnv .argv (n+1) [.loc 0] [argcV]).decl = n + 1 := rfl
  have hat : (opEnv .argv (n+1) [.loc 0] [argcV]).attrs = {} := startDecl_attrs _
  have hpend : Libc.pending (.start .argv) (opEnv .argv (n+1) [.loc 0] [argcV]) (Start.startDecl .argv) s.acts lm = none := by
    have hr : ({} : FnAttrs).mem.readExcluded? ((Libc.Fn.start .argv).effectsOn (opEnv .argv (n+1) [.loc 0] [argcV]).args) = none := rfl
    have hs : (Libc.Fn.start .argv).maySync = false := rfl
    simp [Libc.pending, hat, hr, kindReadExcluded?_of_kindsFree hK, hs]
  have hna : (Libc.natArg 32 argcV : M Nat) = pure 1 := rfl
  simp [envStep, hex, hst, hdl, hat, hpend, builtinResult, Module.decl?, hd, startDecl_builtin, SemM.run_bind, hpre, hrep, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, Libc.execStart, Equiv.Whole.LibIOF4.L.run_memRead_size, hna]
  have hsv' := hsv (StG.setActs s (({} : FnAttrs).envAct s.mem.blocks.size :: s.acts)) rfl rfl
  simp [hsv', Equiv.Whole.LibIOF4.L.exitParams_empty, startDecl_paramAttrs]
  rfl

/-- `Silent` runs compose. -/
theorem silent_trans {lm : Module} {o : Orc} : ∀ {a : Nat} {b : Nat} {x y z : MCfg},
    Silent lm o a x y → Silent lm o b y z → Silent lm o (a + b) x z
  | 0, b, x, y, z, h1, h2 => by cases h1; simpa using h2
  | a + 1, b, x, y, z, ⟨x', hx, h1⟩, h2 => by
    rw [Nat.add_right_comm]; exact ⟨x', hx, silent_trans h1 h2⟩

open Equiv.Whole.StartLinkPrologue (enteredSt prologueStB prologueB_stmt) in
open Equiv.Whole.ArgvStrEq (machineT_init_fn) in
open Equiv.Whole.StartLinkWf (tyB) in
/-- **The prologue, shape B** (`StartLinkPrologue.prologueB_stmt`): 10 = 1 + 4 + 4 + 1 silent steps,
the start frame's entry (`machineT_init_fn`), `argc()`'s cycle (`startOpCycle` with `argcEnv`),
`argv(argc)`'s cycle (`startOpCycle` with `argvEnv`: the draws `o.int s1.ticks.int` for `str`,
`o.int (s1.ticks.int + 1)` for `arr`, the step's only int draws) and the call of `main` (`mainCallB`). -/
theorem prologueB : prologueB_stmt := by
  intro lm o n f main s1 file str m1 arr m2 hS hM hfile hact hacts hEnv ha1 ha2
  obtain ⟨hty, hf, hst, hdc, hdv⟩ := hS
  have hok : entryOKr {} (startB n f main) [] {} = true := rfl
  have hrn : rootsNeeded {} (startB n f main) {} [] = false := rfl
  have hA : Equiv.Whole.GlueF6ArgsW.ArgsOKrP6 s1.mem (argPairs (startB n f main).paramAttrs []) false :=
    by simp [argPairs, Equiv.Whole.GlueF6ArgsW.ArgsOKrP6, Equiv.Whole.GlueF3.ArgsOKrP]
  have hnr : NorecOK lm (Start.startFn lm) s1 := NorecOK.of_not_mem (by simp [hact])
  have h1 := machineT_init_fn (o := o) (tys := []) (st := rootStack) hst hok hrn hA hnr
  letI : Who := Who.main
  generalize hsE : enteredSt lm (startB n f main).attrs s1 = sE at ha1
  have hsE' : enterSt {} (Start.startFn lm) ((startB n f main).attrs.meet {}) s1 = sE := hsE
  rw [hsE'] at h1
  have hEt : sE.ticks = s1.ticks := by rw [← hsE']; rfl
  have hK : sE.acts.all (·.kindsFree) = true := by rw [← hsE']; simp [enterSt, hacts]; rfl
  have he0 : o.env sE.ticks.env = 1 := by rw [hEt]; simpa using hEnv 0 (by simp)
  have hb0 : (startB n f main).blocks[0]? = some ((startB n f main).blocks[0]'(by simp [startB])) := by simp
  have hc := startOpCycle lm o (runFr (Start.startFn lm) 0 0 ([] : List Val).toArray) (startB n f main) _ .argc n [] [] rootStack sE
    (HasTicks.bump sE .env) argcV hst hb0 rfl hdc rfl rfl (by simp) (argcEnv lm o n sE hdc hK he0)
    (Equiv.Sim.CallF3.plainVS_of_plainV plainV_argcV)
  generalize hs2 : HasTicks.bump sE .env = s2 at hc
  have h2t : s2.ticks = ⟨s1.ticks.int, s1.ticks.env + 1⟩ := by
    rw [← hs2, ← hEt]; rfl
  have h2m : s2.mem = sE.mem := by rw [← hs2]; rfl
  have hK2 : s2.acts.all (·.kindsFree) = true := by rw [← hs2]; exact hK
  have hev2 : ∀ i < (Libc.startVecAnswers [file]).length,
      o.env (s2.ticks.env + i) = (Libc.startVecAnswers [file])[i]! := by
    intro i hi
    have := hEnv (i + 1) (by simp; omega)
    rw [h2t]; simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
  have hA2 := argvEnv lm o n s2 file str m1 arr m2 hdv hK2 hfile hev2
    (by rw [h2m, h2t]; exact ha1) (by rw [h2t]; exact ha2)
  obtain ⟨x2, -, hp2, hm2⟩ := Mem.alloc_eq_ok ha2
  have hk2 : ∃ k, (argvSt s2 file str arr m2).mem.meta? arr.blk = some k := by
    subst hm2 hp2
    exact ⟨_, by simp only [argvSt, argvMem, Mem.meta?_writeBytes]; simp only [Mem.meta?]; exact Array.getElem?_push_size⟩
  obtain ⟨k2, hk2⟩ := hk2
  have hc2 := startOpCycle lm o
    (resumeFr (callSusp {} (runFr (Start.startFn lm) 0 0 ([] : List Val).toArray)
      (opC .argc n []) [] false) argcV) (startB n f main) _ .argv (n + 1) [.loc 0] [argcV] rootStack s2
    _ (.ptr (.val arr)) hst hb0 rfl hdv rfl rfl
    (by
      intro j a w ha hw
      rcases j with _ | j <;> simp at ha hw
      subst ha hw
      exact ⟨Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc rfl),
        Equiv.Sim.CallF3.plainVS_of_plainV plainV_argcV⟩)
    hA2 (Equiv.Sim.CallF3.plainVS_ptr hk2)
  have hfr2 : resumeFr (callSusp {} (resumeFr (callSusp {} (runFr (Start.startFn lm) 0 0 ([] : List Val).toArray)
      (opC .argc n []) [] false) argcV) (opC .argv (n + 1) [.loc 0]) [argcV] false) (.ptr (.val arr)) =
      { fn := Start.startFn lm, blk := 0, pc := 2, env := #[argcV, .ptr (.val arr)] } := rfl
  rw [hfr2] at hc2
  have hm := mainCallB lm o n f main arr k2 rootStack (argvSt s2 file str arr m2) ⟨hty, hf, hst, hdc, hdv⟩ hM hk2
  have hfin : argvSt s2 file str arr m2 = prologueStB lm n f main s1 file str arr m2 := by
    unfold argvSt prologueStB
    rw [hsE, ← hs2]
    rcases sE with ⟨⟩
    simp only at hEt
    subst hEt
    simp [HasTicks.bump, HasTicks.setTicks, HasTicks.ticks, Ticks.bump]
    exact ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hfin]
  refine ⟨_, h1, ?_⟩
  refine silent_trans (a := 4) (b := 5) hc ?_
  refine silent_trans (a := 4) (b := 1) hc2 ?_
  exact ⟨_, hm, rfl⟩

end Equiv.Whole.StartLinkStartOps
