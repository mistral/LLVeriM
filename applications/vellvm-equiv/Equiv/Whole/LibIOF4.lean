import LLVM2Lean
import Equiv.Bridge.Int
import Equiv.Whole.GlueF4
import Equiv.Ops.HeapCallSite

/-!
# F4 library calls with output: `puts` and `putchar`

The step lemmas `GlueF4.LibStep` needs, at a `LibOk` oracle (`Whole/Defs.lean`: every environment
answer is `0`, so `Libc.outEnd?` neither ends nor blocks the call and `Libc.writeOrFail` writes
everything).

* `L.putchar_call`, `L.puts_call`: LLVM2Lean's `Module.call` of the built-in declaration emits one
  `Event.out 1` with the byte (`putchar`) or the string's bytes and a newline (`puts`, given the
  string read `Libc.cStr`), and returns.
* `V.putchar_call_bytes`: those bytes are `Equiv.V.bytes` of Vellvm's `io_stdout` argument
  (`putchar_denotation`).

The results differ (D-0019: Vellvm returns an `i8`, LLVM2Lean an `i32`), so only the bytes are
related; `LibStep` requires the results to be unused.
-/
open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main

theorem outEnd_run (e : EnvFrame) (o : Orc) (s : St) (h0 : o.env (HasTicks.tick s .env) = 0) :
    (Libc.outEnd? e : M (Option Libc.Res)).run o s = .ret [] (.ok none, HasTicks.bump s .env) := by
  unfold Libc.outEnd?
  rw [SemM.run_bind]
  show (FVM.T.ret [] (Except.ok (o.get .env (HasTicks.tick s .env)), HasTicks.bump s .env) >>= _) = _
  simp [h0, Libc.outAct, EnvAct.decode, EnvAct.ofAnswer]

/-- The C library's output goes to `Libc.outTarget fd` (`Libc/Base.lean:232-234`),
read from the OS state under `Sys.mainOnly` (true for `Who.main`): before the first system call
(`os.started = false`) it is stream `fd` itself (`Libc.OutTo.ofState_unstarted`,
`Libc/Base.lean:222-224`). -/
theorem outTarget_run (fd : Nat) (o : Orc) (s : St) (hos : s.os.started = false) :
    (Libc.outTarget fd : M Libc.OutTo).run o s = .ret [] (.ok (.stream fd), s) := by
  have hm : Sys.mainOnly (inferInstance : Who) = true := rfl
  unfold Libc.outTarget
  rw [if_pos hm, SemM.run_bind]
  show (T.ret [] (Except.ok s.os, s) >>= _) = _
  simp [Libc.OutTo.ofState_unstarted hos]

/-- `Libc.writeOrFail` (`Libc/Base.lean:261-268`) under a zero answer, before the first system call:
one `Event.out 1` with the bytes. -/
theorem writeOrFail_run (out : Array Char) (o : Orc) (s : St) (h0 : o.env (HasTicks.tick s .env) = 0)
    (hos : s.os.started = false) :
    (Libc.writeOrFail out : M (Except Nat Nat)).run o s =
      .ret (if out.isEmpty then [] else [Event.out 1 (out.toList.map (·.toNat.toUInt8))]) (.ok (.ok 0), HasTicks.bump s .env) := by
  unfold Libc.writeOrFail
  rw [SemM.run_bind]
  show (FVM.T.ret [] (Except.ok (o.get .env (HasTicks.tick s .env)), HasTicks.bump s .env) >>= _) = _
  have hos' : (HasTicks.bump s .env).os.started = false := hos
  simp [h0, Libc.write]
  split
  · rfl
  · rw [SemM.run_bind, outTarget_run 1 o _ hos']
    show (T.ret [] _ >>= _) = _
    simp [Libc.emitTo]
    rfl
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
/-- Parameters with no attributes: a declaration whose recorded attributes are all empty. -/
theorem paramAt_of_empty {as : List ParamAttrs} (h : ∀ a ∈ as, a = {}) (i : Nat) :
    paramAt as i = {} := by
  unfold paramAt
  cases hi : as[i]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hi)

/-- The argument checks read the parameter attributes only through `paramAt`, so all-`{}`
attributes check like no attributes. -/
theorem checkArgs_empty (what : String) (f : ParamAttrs → ParamAttrs) {ps : List ParamAttrs}
    (h : ∀ a ∈ ps, a = {}) (args : List Val) :
    (checkArgs what f ps args : M (List Val)) = checkArgs what f [] args := by
  unfold checkArgs
  simp only [paramAt_of_empty h]
  rfl

/-- No parameter attribute breaks a library function's argument effect. -/
theorem breaks_empty (e : Libc.ArgEffect) : e.breaks {} = none := by
  unfold Libc.ArgEffect.breaks; rfl

/-- A `for` loop whose body only yields does nothing. -/
theorem forIn_yield_run (o : Orc) (s : St) :
    ∀ (l : List (ParamAttrs × Nat)) (body : ParamAttrs × Nat → PUnit → M (ForInStep PUnit)),
      (∀ x ∈ l, ∀ u, body x u = pure (ForInStep.yield PUnit.unit)) →
      (forIn l PUnit.unit body : M PUnit).run o s = .ret [] (.ok PUnit.unit, s)
  | [], _, _ => rfl
  | x :: l, body, h => by
    rw [List.forIn_cons, SemM.run_bind, h x List.mem_cons_self]
    show (T.ret [] (Except.ok (ForInStep.yield PUnit.unit), s) >>= _) = _
    simp
    exact forIn_yield_run o s l body (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- No exit processing for parameters with no attributes. -/
theorem exitParams_empty (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (as : List ParamAttrs) (i : Nat), (∀ a ∈ as, a = {}) →
      (exitParams fin unwind arg as i : M Unit) = pure ()
  | [], _, _ => rfl
  | a :: as, i, h => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    simp only [exitParams]
    rw [exitParams_empty fin unwind arg as (i + 1) (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
theorem putchar_run (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc) (s : St)
    (h0 : ∀ n, o.env n = 0) (hos : s.os.started = false) :
    (Libc.execStdio cfg .putchar e dc [.int 32 (.val x)] : M Libc.Res).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))),
          HasTicks.bump (HasTicks.bump s .env) .env) := by
  simp only [Libc.execStdio, Libc.natArg, Val.asInt_int, SemM.run_bind, SemM.run_pure, T.ret_bind,
    T.prepend_nil, outEnd_run e o s (h0 _), writeOrFail_run _ o _ (h0 _) (show (HasTicks.bump s .env).os.started = false from hos)]
  simp
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.V
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Numeric Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.TopLevel
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
theorem putchar_tree (cc : cconv) (dt dt0 : dtyp) (x : Integers.bit_int 32) :
    Vellvm.Semantics.Libraries.putchar_denotation cc dt [(dt0, DVALUE_Base (DVALUE_I 32 x))] =
      Sum.inr <$> (io_stdout [Integers.repr 8 (Integers.unsigned 32 x)] >>= fun _ =>
        pure (DVALUE_Base (DVALUE_I 8 (Integers.repr 8 (Integers.unsigned 32 x))))) := by
  rfl

theorem charOfNat_lt256 (n : Nat) (h : n < 256) : (Char.ofNat n).toNat = n := by
  have : n.isValidChar := Or.inl (by omega)
  simp [Char.ofNat, this, Char.ofNatAux, Char.toNat]

theorem putchar_bytes (x : Integers.bit_int 32) :
    Equiv.V.bytes [Integers.repr 8 (Integers.unsigned 32 x)] =
      [(Char.ofNat ((Equiv.Bridge.Int.toBV 32 x).toNat % 256)).toNat.toUInt8] := by
  simp only [Equiv.V.bytes, List.map, VellvmDriver.Interpreter.char_of_I8]
  rw [Equiv.Bridge.Int.unsigned_repr_toInt, Equiv.Bridge.Int.unsigned_toInt,
    charOfNat_lt256 _ (Nat.mod_lt _ (by decide))]
  congr 2
end Equiv.Whole.LibIOF4.V

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
theorem run_memRead_size (o : Orc) (s : St) :
    (memRead (fun mm => Except.ok mm.blocks.size) : M Nat).run o s =
      .ret [] (.ok s.mem.blocks.size, s) := rfl

theorem putchar_env (m : Module) (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc) (s : St)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .putchar e dc : M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .putchar e dc s.acts m = none) (hos : s.os.started = false) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))))), s') ∧
      s'.mem = s.mem := by
  have hos1 : (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)).os.started = false := hos
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, putchar_run _ _ _ _ _ _ h0 hos1, builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa, hpend]
  rfl
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
theorem run_get_bind {α : Type} (o : Orc) (f : St → M α) (σ : St) :
    (get >>= f).run o σ = (f σ).run o σ := by
  rw [SemM.run_bind]; show (T.ret [] (Except.ok σ, σ) >>= _) = _; simp
theorem putchar_prelude (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc) (s : St)
    (ha : e.attrs = {}) (hargs : e.args = [.int 32 (.val x)]) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hK : s.acts.all (·.kindsFree) = true) :
    (Libc.prelude .putchar e dc : M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s) := by
  have hc : (checkArgs "library call argument" Libc.builtinChecks [] [Val.int 32 (.val x)] :
      M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s) := rfl
  have hk := kindExcluded?_of_kindsFree hK Libc.Fn.putchar.effects
  simp [Libc.prelude, ha, hargs, checkArgs_empty _ _ hpa, SemM.run_bind, hc]
  have h1 : Val.hasPoisonList [Val.int 32 (PVal.val x)] = false := rfl
  have h2 : ({} : MemEffects).coversWrites (Libc.Fn.putchar.effectsOn [Val.int 32 (PVal.val x)]) = true := rfl
  have h3 : ({} : MemEffects).readNoneExcluded? (Libc.Fn.putchar.effectsOn [Val.int 32 (PVal.val x)]) = none := rfl
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, and_self]
  rw [run_get_bind]
  simp [hk]
  rw [show ∀ {α β : Type} (f : α → β) (x : M α), f <$> x = x >>= fun a => pure (f a) from
    fun _ _ => rfl, SemM.run_bind, forIn_yield_run o s _ _ (fun y hy u => by
      obtain ⟨pa, i⟩ := y
      have : pa = {} := hpa _ (List.fst_mem_of_mem_zipIdx hy)
      subst this
      simp only [breaks_empty])]
  rfl
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
theorem pending_none (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (m : Module) (acts : List Act)
    (ha : e.attrs = {}) (hK : acts.all (·.kindsFree) = true) (ht : m.mayRunThreads = false) :
    Libc.pending f e dc acts m = none := by
  have hr : ({} : FnAttrs).mem.readExcluded? (f.effectsOn e.args) = none := by
    have hrw : Access.readwrite.covers Access.read = true := rfl
    simp [MemEffects.readExcluded?, hrw]
  simp [Libc.pending, ha, hr, kindReadExcluded?_of_kindsFree hK, ht]

/-- The call of an environment frame whose step returns. -/
theorem call_env_ret (m : Module) (d : DeclId) (dc : Decl) (vs : List Val) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s s' : St) (es : List Event) (v : Val)
    (hd : m.decls[d]? = some dc)
    (hs : (envStep {} m { decl := d, args := vs, argTys := tys, attrs := dc.attrs.meet site } : M StepRes).run o s =
      .ret es (.ok (.inr (.inl (.ret v))), s')) :
    (Module.call {} m ⟨.decl d, vs, tys, site⟩ : M Ret).run o s = .ret es (.ok (.ret v), s') := by
  unfold Module.call
  rw [callBig_unfold]
  simp only [sem]
  simp [init, Module.decl?, hd]
  rw [iter_unfold]
  simp [bigStep, SemM.run_bind]
  rw [hs]
  simp [bigK, kont, SemM.run_pure]
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
/-- **`putchar(x)` under a zero environment**: the call writes the low byte of `x` to stdout and
returns it (zero-extended to `i32`). -/
theorem putchar_call (m : Module) (d : DeclId) (dc : Decl) (x : BitVec 32) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hat : dc.attrs.meet site = {})
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hos : s.os.started = false) :
    ∃ s', (Module.call {} m ⟨.decl d, [.int 32 (.val x)], tys, site⟩ : M Ret).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))), s') ∧ s'.mem = s.mem := by
  let e : EnvFrame := { decl := d, args := [.int 32 (.val x)], argTys := tys,
                        attrs := dc.attrs.meet site }
  obtain ⟨s', hs⟩ := putchar_env m e dc x o s h0 hd hb hrep rfl rfl
    (putchar_prelude _ dc x o s hat rfl hpa hK) (by show (dc.attrs.meet site).noreturn = false; rw [hat]) hpa
    (pending_none _ _ dc m _ hat hK ht) hos
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs.1, hs.2⟩
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
/-- `Libc.prelude` of `putchar` at a `poison` argument: UB ("poison argument to a library
function", `Libc/Base.lean`'s `prelude`). -/
theorem putchar_prelude_poison (e : EnvFrame) (dc : Decl) (o : Orc) (s : St)
    (hargs : e.args = [Val.poisonOf (.int 32)]) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) :
    (Libc.prelude .putchar e dc : M (List Val)).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) := by
  have hc : (checkArgs "library call argument" Libc.builtinChecks [] [Val.poisonOf (.int 32)] :
      M (List Val)).run o s = .ret [] (.ok [Val.poisonOf (.int 32)], s) := rfl
  have h1 : Val.hasPoisonList [Val.poisonOf (.int 32)] = true := rfl
  simp [Libc.prelude, hargs, checkArgs_empty _ _ hpa, SemM.run_bind, hc, h1]
  rfl

/-- `putchar`'s environment step at a `poison` argument: the prelude's UB. -/
theorem putchar_env_poison (m : Module) (e : EnvFrame) (dc : Decl) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .putchar)
    (hst : e.started = false) (hex : e.exit = none)
    (hargs : e.args = [Val.poisonOf (.int 32)]) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) :
    (envStep {} m e : M StepRes).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) := by
  simp [envStep, hex, Module.decl?, hd, hb, hst, SemM.run_bind,
    putchar_prelude_poison e dc o s hargs hpa]

/-- **`putchar(poison)` is UB in LLVM2Lean** (`Libc.prelude`'s poison-argument check, LLVM2Lean's
side as its own lemma, at any oracle and state). -/
theorem putchar_call_poison (m : Module) (d : DeclId) (dc : Decl) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .putchar)
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) :
    (Module.call {} m ⟨.decl d, [Val.poisonOf (.int 32)], tys, site⟩ : M Ret).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) :=
  Equiv.Ops.HeapSite.call_env_err m d dc _ tys site o s s _ _ hd
    (putchar_env_poison m _ dc o s hd hb rfl rfl rfl hpa)
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.V
open Vellvm.Numeric
local instance : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
/-- **`putchar` writes the same byte on both sides under `LibOk`.** -/
theorem putchar_call_bytes (m : LLVM2Lean.IR.Module) (file : String) (d : LLVM2Lean.IR.DeclId)
    (dc : LLVM2Lean.IR.Decl) (x : Integers.bit_int 32) (tys : List LLVM2Lean.IR.Ty)
    (site : LLVM2Lean.IR.FnAttrs) (o : FVM.Orc) (s : LLVM2Lean.IR.St)
    (hok : Equiv.Whole.LibOk m file o) (hd : m.decls[d]? = some dc)
    (hb : dc.builtin? = some .putchar) (hrep : m.replaces? .putchar = none)
    (hat : dc.attrs.meet site = {}) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hK : s.acts.all (·.kindsFree) = true) (ht : m.mayRunThreads = false)
    (hos : s.os.started = false) :
    ∃ w s', (LLVM2Lean.IR.Module.call {} m
        ⟨.decl d, [.int 32 (.val (Equiv.Bridge.Int.toBV 32 x))], tys, site⟩ :
          LLVM2Lean.IR.M LLVM2Lean.IR.Ret).run o s =
      .ret [LLVM2Lean.IR.Event.out 1 (Equiv.V.bytes [Integers.repr 8 (Integers.unsigned 32 x)])]
        (.ok (.ret w), s') ∧ s'.mem = s.mem := by
  obtain ⟨s', h, hm⟩ :=
    L.putchar_call m d dc (Equiv.Bridge.Int.toBV 32 x) tys site o s hok.2 hd hb hrep hat hpa hK ht hos
  exact ⟨_, s', by rw [h, putchar_bytes]; rfl, hm⟩
end Equiv.Whole.LibIOF4.V

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
/-- **`puts(p)` under a zero environment, given its string read**: the call writes the string's
bytes and a newline to stdout and returns `1`. -/
theorem puts_run (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (p : PPtr) (bs : List UInt8) (o : Orc)
    (s s1 : St) (h0 : ∀ n, o.env n = 0)
    (hc : (Libc.cStr p : M (List UInt8)).run o s = .ret [] (.ok bs, s1)) (hos : s1.os.started = false) :
    (Libc.execStdio cfg .puts e dc [.ptr p] : M Libc.Res).run o s =
      .ret [Event.out 1 (bs ++ [10])]
        (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 1)))),
          HasTicks.bump (HasTicks.bump s1 .env) .env) := by
  simp only [Libc.execStdio, Libc.ptrVal, IR.liftExcept, SemM.run_bind, SemM.run_pure, T.ret_bind,
    T.prepend_nil, hc, outEnd_run e o s1 (h0 _),
    writeOrFail_run _ o _ (h0 _) (show (HasTicks.bump s1 .env).os.started = false from hos)]
  have hb : ∀ b : UInt8, UInt8.ofNat (Libc.byteChar b).toNat = b := fun b => by
    have : (Libc.byteChar b).toNat = b.toNat := by
      unfold Libc.byteChar
      have hv : b.toNat.isValidChar := Or.inl (by have := b.toNat_lt; omega)
      simp [Char.ofNat, hv, Char.ofNatAux, Char.toNat]
    rw [this]; exact UInt8.ofNat_toNat
  have hm : List.map ((fun x => UInt8.ofNat x.toNat) ∘ Libc.byteChar) bs = bs := by
    conv => rhs; rw [← List.map_id bs]
    exact List.map_congr_left (fun b _ => hb b)
  simp [hm]
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main

/-- **`puts(p)`'s environment step under a zero environment**, given the string read under the
call's own activation. -/
theorem puts_env (m : Module) (e : EnvFrame) (dc : Decl) (p : PPtr) (bs : List UInt8) (o : Orc)
    (s : St)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .puts e dc : M (List Val)).run o s = .ret [] (.ok [.ptr p], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .puts e dc s.acts m = none)
    (hc : (Libc.cStr p : M (List UInt8)).run o
        (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) =
      .ret [] (.ok bs, s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)))
    (hos : s.os.started = false) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [Event.out 1 (bs ++ [10])]
        (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 1)))))), s') ∧ s'.mem = s.mem := by
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, puts_run {} e dc p bs o _ _ h0 hc hos,
    builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa, hpend]
  rfl
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
theorem run_getMem' (o : Orc) (σ : St) : (getMem : M Mem).run o σ = .ret [] (.ok σ.mem, σ) := rfl
/-- The library-call argument checks on a pointer with an address: the pointer, unchanged. -/
theorem checkArgs_ptr (p : PPtr) (a : BitVec 64) (o : Orc) (s : St) (hp : p.addr? s.mem = some a) :
    (checkArgs "library call argument" Libc.builtinChecks [] [Val.ptr p] :
      M (List Val)).run o s = .ret [] (.ok [.ptr p], s) := by
  have ha : paramAt [] 0 = {} := rfl
  simp [checkArgs, checkAttrs, List.zipIdx, ha, Libc.builtinChecks, ParamAttrs.unchecked,
    ValMd.applyPoison, Val.noFPClass, ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem', hp]
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
theorem puts_prelude (e : EnvFrame) (dc : Decl) (q : Ptr) (a : BitVec 64) (o : Orc) (s : St)
    (ha : e.attrs = {}) (hargs : e.args = [.ptr (.val q)]) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hK : s.acts.all (·.kindsFree) = true) (hp : (PPtr.val q).addr? s.mem = some a) :
    (Libc.prelude .puts e dc : M (List Val)).run o s = .ret [] (.ok [.ptr (.val q)], s) := by
  have hk := kindExcluded?_of_kindsFree hK Libc.Fn.puts.effects
  simp [Libc.prelude, ha, hargs, checkArgs_empty _ _ hpa, SemM.run_bind, checkArgs_ptr _ a o s hp]
  have h1 : Val.hasPoisonList [Val.ptr (PPtr.val q)] = false := rfl
  have h2 : ({} : MemEffects).coversWrites (Libc.Fn.puts.effectsOn [Val.ptr (PPtr.val q)]) = true := rfl
  have h3 : ({} : MemEffects).readNoneExcluded? (Libc.Fn.puts.effectsOn [Val.ptr (PPtr.val q)]) = none := rfl
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, and_self]
  rw [run_get_bind]
  simp [hk]
  rw [show ∀ {α β : Type} (f : α → β) (x : M α), f <$> x = x >>= fun a => pure (f a) from
    fun _ _ => rfl, SemM.run_bind, forIn_yield_run o s _ _ (fun y hy u => by
      obtain ⟨pa, i⟩ := y
      have : pa = {} := hpa _ (List.fst_mem_of_mem_zipIdx hy)
      subst this
      simp only [breaks_empty])]
  rfl
end Equiv.Whole.LibIOF4.L

namespace Equiv.Whole.LibIOF4.L
local instance : Who := Who.main
/-- **`puts(p)` under a zero environment**, given the string read under the call's activation: the
call writes the string's bytes and a newline and returns `1`. -/
theorem puts_call (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St) (bs : List UInt8)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : dc.attrs.meet site = {})
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a)
    (hc : (Libc.cStr (.val q) : M (List UInt8)).run o
        (s.setActs (({} : FnAttrs).envAct s.mem.blocks.size :: s.acts)) =
      .ret [] (.ok bs, s.setActs (({} : FnAttrs).envAct s.mem.blocks.size :: s.acts)))
    (hos : s.os.started = false) :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret [Event.out 1 (bs ++ [10])] (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 1)))), s') ∧
      s'.mem = s.mem := by
  let e : EnvFrame := { decl := d, args := [.ptr (.val q)], argTys := tys,
                        attrs := dc.attrs.meet site }
  have hea : e.attrs = {} := hat
  obtain ⟨s', hs⟩ := puts_env m e dc (.val q) bs o s h0 hd hb hrep rfl rfl
    (puts_prelude _ dc q a o s hea rfl hpa hK hp) (by rw [hea]) hpa
    (pending_none _ _ dc m _ hea hK ht) (by rw [hea]; exact hc) hos
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs.1, hs.2⟩
end Equiv.Whole.LibIOF4.L
