import Equiv.Whole.LibIOPutsPlainF4
import Equiv.Whole.LibOkExact

/-!
# `puts` and `putchar` at per-position environment answers

The F4 library-output lemmas (`LibIOF4`, `LibIOPlainF4`, `LibIOPutsPlainF4`) assume `LibOk`'s
pointwise environment conjunct `∀ n, o.env n = 0`. A `puts`/`putchar` call reads only two
environment answers: `Libc.outEnd?` at the call's environment counter `tick s .env`, and
`Libc.writeOrFail` at the next one. `LibOk'` (`Whole/LibOkExact.lean`, `LibChoiceOk`) constrains
exactly these two, and less than `= 0`: the first must not decode to `abort` or `spin`
(`Libc.outAct`), the second must be even. `OutOkAt a o s` is that condition at the state `s` the
call starts from.

Here the lemmas are copied with `OutOkAt` in place of `∀ n, o.env n = 0`; the originals stay.
The output event is the same. `putchar`'s result is the same (the byte). `puts`'s result is
`(j + 1) mod 2³¹` with `j` half the second answer (`Sem/Libc/Stdio.lean`), `1` at the zero answer:
`putsRet` (`putsRet_of_zero`). It is unused (D-0019, `GlueF4.LibStep`).

* `outEnd_run'`, `writeOrFail_run'`: the two reads.
* `L.putchar_run'`, `L.putchar_env_full'`, `L.putchar_call'`: `putchar`.
* `L.puts_run'`, `L.puts_env_full'`, `L.puts_call'`, `puts_agree'`: `puts`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.LibIOEnvAt

/-- **The environment answers of an output call starting at `s` let it write and return**
(`LibChoiceOk`'s `puts`/`putchar` arm, both reads taken): `outEnd?`'s answer at `tick s .env`
decodes (under the call's attributes `a`) to neither `abort` nor `spin`, and `writeOrFail`'s at
`tick s .env + 1` is even. -/
structure OutOkAt (a : FnAttrs) (o : Orc) (s : St) : Prop where
  noAbort : Libc.outAct a (o.env (HasTicks.tick s .env)) ≠ .abort
  noSpin : Libc.outAct a (o.env (HasTicks.tick s .env)) ≠ .spin
  even : o.env (HasTicks.tick s .env + 1) % 2 = 0

/-- `LibOk`'s environment conjunct gives `OutOkAt` everywhere. -/
theorem OutOkAt.of_zero {a : FnAttrs} {o : Orc} {s : St} (h0 : ∀ n, o.env n = 0) :
    OutOkAt a o s :=
  ⟨by rw [h0, outAct_zero]; decide, by rw [h0, outAct_zero]; decide, by rw [h0]⟩

/-- `OutOkAt` reads only the environment counter. -/
theorem OutOkAt.congr {a : FnAttrs} {o : Orc} {s s' : St}
    (ht : HasTicks.tick s' .env = HasTicks.tick s .env) (h : OutOkAt a o s) : OutOkAt a o s' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [ht]; exact h1, by rw [ht]; exact h2, by rw [ht]; exact h3⟩

/-- Replacing the activations keeps the counters. -/
theorem tick_setActs (s : St) (as : List Act) (k : ChoiceKind) :
    HasTicks.tick (s.setActs as) k = HasTicks.tick s k := rfl

/-- **`puts`'s result** when its `outEnd?` answer is at the counter `n`: `(j + 1) mod 2³¹`, `j`
half the `writeOrFail` answer at `n + 1` (`Libc.execStdio`'s `puts` arm). -/
def putsRet (o : Orc) (n : Nat) : Val :=
  .int 32 (.val (BitVec.ofNat 32 ((o.env (n + 1) / 2 + 1) % 2 ^ 31)))

/-- At the zero answer `puts` returns `1` (the value of the `LibOk` lemmas). -/
theorem putsRet_of_zero {o : Orc} (h0 : ∀ n, o.env n = 0) (n : Nat) :
    putsRet o n = .int 32 (.val (BitVec.ofNat 32 1)) := by
  simp [putsRet, h0]

section L
local instance : Who := Who.main
open Equiv.Whole.LibIOF4.L

/-- `LibIOF4.L.outEnd_run` at an answer that is neither `abort` nor `spin`. -/
theorem outEnd_run' (e : EnvFrame) (o : Orc) (s : St)
    (ha : Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .abort)
    (hs : Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .spin) :
    (Libc.outEnd? e : M (Option Libc.Res)).run o s = .ret [] (.ok none, HasTicks.bump s .env) := by
  unfold Libc.outEnd?
  rw [SemM.run_bind]
  show (FVM.T.ret [] (Except.ok (o.get .env (HasTicks.tick s .env)), HasTicks.bump s .env) >>= _) = _
  simp only [Orc.get_env, T.ret_bind, T.prepend_nil]
  generalize hx : Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) = x at ha hs
  cases x <;> first | exact absurd rfl ha | exact absurd rfl hs | rfl

/-- `LibIOF4.L.writeOrFail_run` at an even answer `k`: everything is written, `.ok (k / 2)`. -/
theorem writeOrFail_run' (out : Array Char) (o : Orc) (s : St)
    (he : o.env (HasTicks.tick s .env) % 2 = 0) (hos : s.os.started = false) :
    (Libc.writeOrFail out : M (Except Nat Nat)).run o s =
      .ret (if out.isEmpty then [] else [Event.out 1 (out.toList.map (·.toNat.toUInt8))])
        (.ok (.ok (o.env (HasTicks.tick s .env) / 2)), HasTicks.bump s .env) := by
  unfold Libc.writeOrFail
  rw [SemM.run_bind]
  show (FVM.T.ret [] (Except.ok (o.get .env (HasTicks.tick s .env)), HasTicks.bump s .env) >>= _) = _
  have hos' : (HasTicks.bump s .env).os.started = false := hos
  simp [he, Libc.write]
  split
  · rfl
  · rw [SemM.run_bind, outTarget_run 1 o _ hos']
    show (T.ret [] _ >>= _) = _
    simp [Libc.emitTo]
    rfl

/-- `LibIOF4.L.putchar_run` under `OutOkAt`: the same event and result. -/
theorem putchar_run' (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc) (s : St)
    (hk : OutOkAt e.attrs o s) (hos : s.os.started = false) :
    (Libc.execStdio cfg .putchar e dc [.int 32 (.val x)] : M Libc.Res).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))),
          HasTicks.bump (HasTicks.bump s .env) .env) := by
  have hw := writeOrFail_run' #[Char.ofNat (x.toNat % 256)] o (HasTicks.bump s .env)
    (by rw [HasTicks.tick_bump_self]; exact hk.even) hos
  simp only [Libc.execStdio, Libc.natArg, Val.asInt_int, SemM.run_bind, SemM.run_pure, T.ret_bind,
    T.prepend_nil, outEnd_run' e o s hk.noAbort hk.noSpin, hw]
  simp

/-- `LibIOF4.L.puts_run` under `OutOkAt` at the state after the string read: the same event,
the result `putsRet`. -/
theorem puts_run' (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (p : PPtr) (bs : List UInt8) (o : Orc)
    (s s1 : St) (hk : OutOkAt e.attrs o s1)
    (hc : (Libc.cStr p : M (List UInt8)).run o s = .ret [] (.ok bs, s1)) (hos : s1.os.started = false) :
    (Libc.execStdio cfg .puts e dc [.ptr p] : M Libc.Res).run o s =
      .ret [Event.out 1 (bs ++ [10])]
        (.ok (.ret (putsRet o (HasTicks.tick s1 .env))),
          HasTicks.bump (HasTicks.bump s1 .env) .env) := by
  have hw := writeOrFail_run' ((bs.map Libc.byteChar).toArray.push '\n') o (HasTicks.bump s1 .env)
    (by rw [HasTicks.tick_bump_self]; exact hk.even) hos
  simp only [Libc.execStdio, Libc.ptrVal, IR.liftExcept, SemM.run_bind, SemM.run_pure, T.ret_bind,
    T.prepend_nil, hc, outEnd_run' e o s1 hk.noAbort hk.noSpin, hw]
  have hb : ∀ b : UInt8, UInt8.ofNat (Libc.byteChar b).toNat = b := fun b => by
    have : (Libc.byteChar b).toNat = b.toNat := by
      unfold Libc.byteChar
      have hv : b.toNat.isValidChar := Or.inl (by have := b.toNat_lt; omega)
      simp [Char.ofNat, hv, Char.ofNatAux, Char.toNat]
    rw [this]; exact UInt8.ofNat_toNat
  have hm : List.map ((fun x => UInt8.ofNat x.toNat) ∘ Libc.byteChar) bs = bs := by
    conv => rhs; rw [← List.map_id bs]
    exact List.map_congr_left (fun b _ => hb b)
  simp [hm, putsRet]

end L

namespace L
local instance : Who := Who.main
open Equiv.Whole.LibIOF4.L Equiv.Whole.LibIOPlainF4

/-- `LibIOPlainF4.L.putchar_env_full` under `OutOkAt` at the step's state. -/
theorem putchar_env_full' (m : Module) (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc)
    (s : St)
    (hk : OutOkAt e.attrs o s) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .putchar e dc : M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .putchar e dc s.acts m = none) (hos : s.os.started = false) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))))), s') ∧
      s'.mem = s.mem ∧ s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧
      s'.accessFree = s.accessFree ∧ s'.addrs = s.addrs := by
  have hk' : OutOkAt e.attrs o (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) :=
    hk.congr (tick_setActs _ _ _)
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, putchar_run' _ _ _ _ _ _ hk' hos, builtinResult, hnr,
    exitParams_empty _ _ _ _ _ hpa, hpend]
  simp [HasTicks.bump]
  rfl

/-- **`putchar(x)` at per-position answers, plain attributes**: `LibIOPlainF4.L.putchar_call` with
`OutOkAt (dc.attrs.meet site) o s` for `∀ n, o.env n = 0`. -/
theorem putchar_call' (m : Module) (d : DeclId) (dc : Decl) (x : BitVec 32) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St)
    (hk : OutOkAt (dc.attrs.meet site) o s) (hd : m.decls[d]? = some dc)
    (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hos : s.os.started = false) :
    ∃ s', (Module.call {} m ⟨.decl d, [.int 32 (.val x)], tys, site⟩ : M Ret).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))), s') ∧
      s'.mem = s.mem ∧ s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧
      s'.accessFree = s.accessFree ∧ s'.addrs = s.addrs := by
  let e : EnvFrame :=
    { decl := d, args := [.int 32 (.val x)], argTys := tys, attrs := dc.attrs.meet site }
  obtain ⟨s', hs, hr⟩ := putchar_env_full' m e dc x o s hk hd hb hrep rfl rfl
    (putchar_prelude _ dc x o s hat rfl hpa hK) hat.noreturn hpa
    (pending_none .putchar _ dc m s.acts hat hK ht) hos
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs, hr⟩

/-- `LibIOPutsPlainF4.puts_env_full` under `OutOkAt` at the step's state: the result is
`putsRet o (tick s .env)`. -/
theorem puts_env_full' (m : Module) (e : EnvFrame) (dc : Decl) (p : PPtr) (bs : List UInt8)
    (o : Orc) (s : St)
    (hk : OutOkAt e.attrs o s) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .puts)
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
        (.ok (.inr (.inl (.ret (putsRet o (HasTicks.tick s .env))))), s') ∧
      s'.mem = s.mem ∧ s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧
      s'.accessFree = s.accessFree ∧ s'.addrs = s.addrs := by
  have hk' : OutOkAt e.attrs o (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) :=
    hk.congr (tick_setActs _ _ _)
  have hr := puts_run' {} e dc p bs o _ _ hk' hc hos
  rw [tick_setActs] at hr
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, hr, builtinResult, hnr,
    exitParams_empty _ _ _ _ _ hpa, hpend]
  simp [HasTicks.bump]
  rfl

/-- **`puts(q)` at per-position answers, plain attributes**: `LibIOPutsPlainF4.puts_call` with
`OutOkAt (dc.attrs.meet site) o s` for `∀ n, o.env n = 0`; the result is
`putsRet o (tick s .env)`. -/
theorem puts_call' (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St) (bs : List UInt8)
    (hk : OutOkAt (dc.attrs.meet site) o s) (hd : m.decls[d]? = some dc)
    (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a)
    (hr : s.mem.readCStr (.val q) none = .ok bs) (hpass : s.accessFree = true)
    (hos : s.os.started = false) :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret [Event.out 1 (bs ++ [10])] (.ok (.ret (putsRet o (HasTicks.tick s .env))), s') ∧
      s'.mem = s.mem ∧ s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧
      s'.accessFree = s.accessFree ∧ s'.addrs = s.addrs := by
  let e : EnvFrame := { decl := d, args := [.ptr (.val q)], argTys := tys,
                        attrs := dc.attrs.meet site }
  have hpass' : (LLVM2Lean.IR.Own.pushEnv e s).accessFree = true :=
    Equiv.Whole.LibIOF4.Puts.accessFree_pushEnv_mem hat.mem hpass
  obtain ⟨s', hs, hr'⟩ := puts_env_full' m e dc (.val q) bs o s hk hd hb hrep rfl rfl
    (LibIOPutsPlainF4.puts_prelude _ dc q a o s hat rfl hpa hK hp) hat.noreturn hpa
    (pending_none _ _ dc m _ hat hK ht) (Equiv.Whole.LibIOF4.Puts.run_cStr_free hr hpass') hos
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs, hr'⟩

end L

end Equiv.Whole.LibIOEnvAt

namespace Equiv.Whole.LibIOEnvAt
section
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Numeric Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.TopLevel

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Ops Equiv.Bridge Equiv.Sim.VInstr Equiv.Whole.LibIOF4.Puts Equiv.Whole.LibIOPlainF4
open LLVM2Lean.IR.Own
local instance : Who := Who.main
/-- **`puts` on both sides at per-position answers**: `LibIOPutsPlainF4.puts_agree` with
`OutOkAt (dc.attrs.meet site) o s` for `∀ n, o.env n = 0`; LLVM2Lean's result is
`putsRet o (tick s .env)`. -/
theorem puts_agree' {T O : Type} (r : Runner T O) (cc : cconv) (dt dt0 : dtyp)
    (K : dvalue ⊕ dvalue → CFGtop T) (μ : MemMap) (sv : FusedS) (sMem : Mem) (h : MemInv μ sv.1 sMem)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hacc : ∀ i ≤ xs.length,
      (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
      AccessOk sMem ((blockPtr b addr base).add i) 1 1 (μ.size aid) false ∧
      μ.pad b ((blockPtr b addr base).add i).off.toNat = false ∧
      (∀ p j as, Byte.frag p j as ∉ sMem.readBytes b ((blockPtr b addr base).add i).off.toNat 1) ∧
      sMem.loadU (.int 8) (.val ((blockPtr b addr base).add i)) 1 =
        .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8))))
    (m : Module) (d : DeclId) (dc : Decl) (a : BitVec 64) (tys : List Ty) (site : FnAttrs)
    (o : Orc) (s : St) (hsm : s.mem = sMem)
    (hk : OutOkAt (dc.attrs.meet site) o s) (hd : m.decls[d]? = some dc)
    (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val (blockPtr b addr base)).addr? s.mem = some a)
    (k : _) (hk' : s.mem.meta? b = some k) (hh : s.mem.hiddenAt b = false)
    (hck : s.mem.check (blockPtr b addr base) 1 1 .read = .ok k) (hkl : k.live ≠ .dead)
    (hsz : xs.length ≤ k.size) (hpass : s.accessFree = true)
    (hos : s.os.started = false) :
    let bsV := xs.map (fun x : BitVec 8 => Equiv.Bridge.Int.ofBV 8 x) ++ [Integers.repr 8 10]
    TauTo (r.run (ITree.bind (Vellvm.Semantics.Libraries.puts_denotation cc dt
        [(dt0, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]) K) sv)
      (r.run (ITree.bind (io_stdout bsV) (fun _ =>
        K (Sum.inr (DVALUE_Base (DVALUE_I 8 (Integers.zero 8)))))) sv) ∧
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val (blockPtr b addr base))], tys, site⟩ : M Ret).run o s =
      .ret [Event.out 1 (Equiv.V.bytes bsV)] (.ok (.ret (putsRet o (HasTicks.tick s .env))), s') ∧
      s'.mem = s.mem ∧ s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧
      s'.accessFree = s.accessFree ∧ s'.addrs = s.addrs := by
  intro bsV
  subst hsm
  refine ⟨?_, ?_⟩
  · have hz : bsV = xs.map (fun x : BitVec 8 => Equiv.Bridge.Int.ofBV 8 x) ++ [Integers.repr 8 10] := rfl
    rw [hz]
    exact puts_reach r cc dt dt0 addr (some [aid]) K sv _
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact ne_zero_eq x (hnz x hx))
      (loads_rel μ sv.1 s.mem h addr aid b base hι xs hacc)
  · rw [show Equiv.V.bytes bsV = cBytes xs ++ [10] from puts_bytes xs]
    have hr := readCStr_of_loads s.mem (blockPtr b addr base) xs hnz
      (fun i hi => (hacc i hi).2.2.2.2) k hk' hh hck hkl hsz
    exact L.puts_call' m d dc _ a tys site o s _ hk hd hb hrep hat hpa hK ht hp hr hpass hos
end
end Equiv.Whole.LibIOEnvAt
