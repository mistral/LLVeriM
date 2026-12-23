import Equiv.Whole.LibIOPuts
import Equiv.Whole.LibIOPlainF4

/-!
# `puts` under inert function attributes (F4)

`LibIOPuts.puts_agree` and `LibIOF4.L.puts_call` ask the call's attributes to be empty
(`dc.attrs.meet site = {}`), which an F4 declaration with inert attributes does not meet. As for
`putchar` (`LibIOPlainF4`), the step reads only the attributes `PlainAttrs` fixes. Here:
`puts_call` and `puts_agree` under `PlainAttrs (dc.attrs.meet site)`.
-/

namespace Equiv.Whole.LibIOPutsPlainF4

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Own Equiv.Whole.LibIOPlainF4

section L
local instance : Who := Who.main
open Equiv.Whole.LibIOF4.L

theorem puts_prelude (e : EnvFrame) (dc : Decl) (q : Ptr) (a : BitVec 64) (o : Orc) (s : St)
    (ha : PlainAttrs e.attrs) (hargs : e.args = [.ptr (.val q)]) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hK : s.acts.all (·.kindsFree) = true) (hp : (PPtr.val q).addr? s.mem = some a) :
    (Libc.prelude .puts e dc : M (List Val)).run o s = .ret [] (.ok [.ptr (.val q)], s) := by
  have hk := kindExcluded?_of_kindsFree hK Libc.Fn.puts.effects
  simp [Libc.prelude, ha.mem, ha.willreturn, ha.fpEnv, hargs, checkArgs_empty _ _ hpa, SemM.run_bind,
    checkArgs_ptr _ a o s hp]
  have h1 : Val.hasPoisonList [Val.ptr (PPtr.val q)] = false := rfl
  have h2 : ({} : MemEffects).coversWrites (Libc.Fn.puts.effectsOn [Val.ptr (PPtr.val q)]) = true := rfl
  have h3 : ({} : MemEffects).readNoneExcluded? (Libc.Fn.puts.effectsOn [Val.ptr (PPtr.val q)]) = none := rfl
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, and_self]
  rw [LibIOF4.L.run_get_bind]
  simp [hk]
  rw [show ∀ {α β : Type} (f : α → β) (x : M α), f <$> x = x >>= fun a => pure (f a) from
    fun _ _ => rfl, SemM.run_bind, forIn_yield_run o s _ _ (fun y hy u => by
      obtain ⟨pa, i⟩ := y
      have : pa = {} := hpa _ (List.fst_mem_of_mem_zipIdx hy)
      subst this
      simp only [breaks_empty])]
  rfl

/-- Plain attributes let the built-in's reads pass: its activation's rights are `readwrite`. -/
theorem envPasses_plain {a : FnAttrs} (h : PlainAttrs a) : envPasses a false = true := by
  simp [envPasses, Act.passes, Act.basedOn, FnAttrs.envAct, FnAttrs.act, Act.right, h.mem]
  rfl

/-- `LibIOF4.L.puts_env`, also keeping the activations, `atexit`, `accessFree` and the address
table. -/
theorem puts_env_full (m : Module) (e : EnvFrame) (dc : Decl) (p : PPtr) (bs : List UInt8) (o : Orc)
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
        (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 1)))))), s') ∧
      s'.mem = s.mem ∧ s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧
      s'.accessFree = s.accessFree ∧ s'.addrs = s.addrs := by
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, puts_run {} e dc p bs o _ _ h0 hc hos,
    builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa, hpend]
  simp [HasTicks.bump]
  rfl

/-- **`puts(q)` under a zero environment, plain attributes**, given the string read
(`readCStr`) and a read through `q` that passes the activations: `LibIOF4.L.puts_call` with
`PlainAttrs`. The call keeps the memory and the state's activations, `atexit` list, `accessFree`
flag and address table. -/
theorem puts_call (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St) (bs : List UInt8)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a)
    (hr : s.mem.readCStr (.val q) none = .ok bs) (hpass : s.accessFree = true)
    (hos : s.os.started = false) :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret [Event.out 1 (bs ++ [10])] (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 1)))), s') ∧
      s'.mem = s.mem ∧ s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧
      s'.accessFree = s.accessFree ∧ s'.addrs = s.addrs := by
  let e : EnvFrame := { decl := d, args := [.ptr (.val q)], argTys := tys,
                        attrs := dc.attrs.meet site }
  have hpass' : (pushEnv e s).accessFree = true :=
    Equiv.Whole.LibIOF4.Puts.accessFree_pushEnv_mem hat.mem hpass
  obtain ⟨s', hs, hr'⟩ := puts_env_full m e dc (.val q) bs o s h0 hd hb hrep rfl rfl
    (puts_prelude _ dc q a o s hat rfl hpa hK hp) hat.noreturn hpa
    (pending_none _ _ dc m _ hat hK ht) (Equiv.Whole.LibIOF4.Puts.run_cStr_free hr hpass') hos
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs, hr'⟩
end L

section
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Numeric Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.TopLevel

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Ops Equiv.Bridge Equiv.Sim.VInstr Equiv.Whole.LibIOF4.Puts
local instance : Who := Who.main
/-- **`puts` on both sides, plain attributes**: `LibIOPuts.puts_agree` with
`PlainAttrs (dc.attrs.meet site)` for `dc.attrs.meet site = {}`. -/
theorem puts_agree {T O : Type} (r : Runner T O) (cc : cconv) (dt dt0 : dtyp)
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
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val (blockPtr b addr base)).addr? s.mem = some a)
    (k : _) (hk : s.mem.meta? b = some k) (hh : s.mem.hiddenAt b = false)
    (hck : s.mem.check (blockPtr b addr base) 1 1 .read = .ok k) (hkl : k.live ≠ .dead)
    (hsz : xs.length ≤ k.size) (hpass : s.accessFree = true)
    (hos : s.os.started = false) :
    let bsV := xs.map (fun x : BitVec 8 => Equiv.Bridge.Int.ofBV 8 x) ++ [Integers.repr 8 10]
    TauTo (r.run (ITree.bind (Vellvm.Semantics.Libraries.puts_denotation cc dt
        [(dt0, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]) K) sv)
      (r.run (ITree.bind (io_stdout bsV) (fun _ =>
        K (Sum.inr (DVALUE_Base (DVALUE_I 8 (Integers.zero 8)))))) sv) ∧
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val (blockPtr b addr base))], tys, site⟩ : M Ret).run o s =
      .ret [Event.out 1 (Equiv.V.bytes bsV)] (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 1)))), s') ∧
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
      (fun i hi => (hacc i hi).2.2.2.2) k hk hh hck hkl hsz
    exact puts_call m d dc _ a tys site o s _ h0 hd hb hrep hat hpa hK ht hp hr hpass hos
end

end Equiv.Whole.LibIOPutsPlainF4
