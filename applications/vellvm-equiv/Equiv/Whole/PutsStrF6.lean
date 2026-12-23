import Equiv.Whole.PutsStrF4
import Equiv.Whole.PutsUbF4L
import Equiv.Sim.InstrF6Load
import Equiv.Sim.CallF5
import Equiv.Whole.GlueF6Step
import Equiv.Whole.RelF6AddrExcept
import Equiv.Whole.LogClosedAt
import Equiv.Whole.FnF4AggI64RunHypMem912
/-!
# `puts`' string at F6 (the helpers of `CallLibF6.callPuts6`)

F6 has no `NoFrag4`: a byte of `puts`' string may be a pointer fragment. These helpers follow three
readings:
1. A fragment of a pointer into an `unnamed_addr` block is refused by LLVM2Lean's `i8` load
   (`Fixed.loadRefusal`, *unsupported*) and printed by Vellvm: `F6.BadUnnamedPuts` at the `puts`
   position (`pg_uainit`, `pg_ua`, `pg_ua4`).
2. A fragment of a pointer whose block is dead (popped or freed) is in scope (`pg_dead`,
   `pg_freed2`): its address byte agrees through `PtrRel` and `AddrAgreeNoArgv` (a block keeps its
   `addr` after pop/free), not through `LiveAgree`.
3. A fragment next to a data byte is in scope (`pg_half`), so the walk is per byte.

Helpers (the named sub-goals of `callPuts6`):
* `puts_byte_case6` (one byte): `PutsStrF4.puts_byte_case` without its no-fragment premise. A
  fragment byte reads as its address byte on both sides, or LLVM2Lean refuses it and the byte is
  a fragment of a pointer into an `unnamed` block.
* `puts_string_cases6` (the scan): `PutsStrF4.puts_string_cases` over `puts_byte_case6`, with a
  fourth case, the `unnamed` fragment (`BadUnnamedPuts`'s data).
* `puts_global_arg6`: `WalkCallF5.puts_global_arg5` without `NoFrag4`.
* `puts_agree6`: `LibIOPutsPlainF4.puts_agree` from the loads themselves (no `MemInv`, no
  no-fragment conjunct).

The premises `callPuts6` takes for these (discharged by the F6 glue):
* `PutsGlue6` (no longer a premise): at a reached position, `MemF6` gives `NullBlk` and no mapped
  label block, which is `MemF6.glue` (`GlueInvF6`), so `putsGlue6` proves it.
  `GlueF6Step.UnnamedOk6` is `MidBlockF6`'s own conjunct.
* `PutsArgv6`: a byte of a global's block holds no pointer into `argv` (`ArgvSealedF6.ArgvSealed`'s
  second and third conjuncts, `argvSealed_reach6`).
* On the relocation route the
  exemption is split: `PutsExcept6 E₀` over the whole global, plus `PutsScanOk E₁`, the site form
  that only the pointer byte `puts`' scan reads (after a non-zero `i8` prefix) carries no id in
  `E₁`. `CallLibF6.callPuts6_scan` takes both; `callPuts6_rq` is its instance at `E₁ := False`
  (`putsScanOk_false`). `PutsScanOk` is what NoRelocObs' puts arm gives; the whole-global
  `PutsExcept6 (ArgvAid ∨ R)` does not follow from it.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.PutsStrF6

open Equiv.Whole.RelF6 (ArgvAid AddrAgreeNoArgv AddrAgreeExcept MemF6)

/-! ## The premises of `callPuts6` -/

/-- **No byte of a global's block holds a pointer into `argv`** (at the Vellvm state `st`): a byte
owned by an allocation `aid` that some global's value points to carries no `ArgvAid` id. From
`ArgvSealedF6.ArgvSealed`'s third conjunct (a global's value carries no `ArgvHolder` id) and second
(a byte outside the `ArgvHolder` blocks carries none), at every `Reach6` position. -/
def GlobBytesExcept6 (E : N → Prop) (st : FusedS) : Prop :=
  ∀ (a : Z) (mb : Vellvm.Semantics.MemoryBytes.memory_byte) (aid : N),
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack st.1)) a = some (mb, some aid) →
    (∃ (g : raw_id) (v : dvalue), Maps.lookup g (globals st) = some v ∧
      aid ∈ Equiv.Whole.RelF3.dvAids v) →
    ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ E k

/-- `GlobBytesExcept6` at the default exemption `ArgvAid` (no global's byte points into `argv`). -/
abbrev GlobBytesNoArgv6 (st : FusedS) : Prop := GlobBytesExcept6 ArgvAid st

/-- **`callPuts6`'s glue condition**: at a reached position, a memory related by `MemF6` has the
null block and no mapped label block. Proved by `putsGlue6` from `MemF6.glue` (`GlueInvF6`: `NullBlk`,
`NoLabelMapped`). `GlueF6Step.UnnamedOk6` comes from `MidBlockF6` itself. -/
def PutsGlue6 (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) : Prop :=
  ∀ (μ : Equiv.Bridge.MemMap) (x : Equiv.Whole.RunHypF3.VPos) (mem : LLVM2Lean.IR.Mem),
    Equiv.Whole.F6.Reach6 p F x → MemF6 μ x.st.1 mem →
    LLVM2Lean.IR.NullBlk mem ∧
    (∀ aid b base, μ.ι.blockOf aid = some (b, base) → mem.labelAt b = false)

/-- **`PutsGlue6` holds**: it is `MemF6.glue` (`GlueInvF6` =
`NullBlk ∧ NoLabelMapped`), so `callPuts6` no longer takes it as a premise. -/
theorem putsGlue6 (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) : PutsGlue6 p F :=
  fun _ _ _ _ hM => hM.glue

/-- **`callPuts6`'s `argv` premise**: `GlobBytesNoArgv6` at every reached position. Discharged by
`ArgvSealedF6.argvSealed_reach6`. -/
def PutsExcept6 (E : N → Prop) (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) : Prop :=
  ∀ x : Equiv.Whole.RunHypF3.VPos, Equiv.Whole.F6.Reach6 p F x → GlobBytesExcept6 E x.st

/-- `PutsExcept6` at the default exemption `ArgvAid` (`callPuts6`'s `hargv`). -/
abbrev PutsArgv6 (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) : Prop :=
  PutsExcept6 ArgvAid p F

/-- **Byte `k` of the string at `sp` names no allocation in `E`** if it is a pointer byte (Vellvm
side): `PutsScanOk`'s conclusion at one byte. -/
def PutsScanByte (E : N → Prop) (st : FusedS) (sp : ptr) (k : Nat) : Prop :=
  ∀ (pp : ptr) (idx : N) (aid' : Option N),
    read_byte_raw_mem (Equiv.Whole.F6.vmem st.1) (Z.ofInt (sp.1.toInt + k)) =
      some (BYTE_Pointer pp idx, aid') →
  ∀ a ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx), ¬ E a

/-- **`puts`' scan reads no pointer byte into `E`** (`callPuts6_scan`'s second exemption premise,
in the binder shape of `AASink.BadAddrObsPuts`): at a reached `puts` call whose string argument is
`sp`, the first pointer byte after a non-zero `i8` prefix (Vellvm's `strByteLoad`s at `sp + j`,
`j < k`) carries no allocation id in `E`. Only such a byte is read by `puts`, so this is the
per-position form NoRelocObs' puts arm gives (`AARelocSink.notReloc_putsByte_mbAids`); the
whole-global form `PutsExcept6` does not follow from it. The guard `LogClosedAt (lower p) x` (`hLC`)
sits after `Reach6`; the class site `callPuts6_scan`
supplies it from `Mid6` at the same `x`. The byte at `k` is asked only when Vellvm's `i8` load there
runs (`hk`, after the prefix), so the predicate constrains only a
byte `puts` actually reads, whose owner is the string's allocation. `callPuts6_scan` supplies `hk` at
`i < n` from the byte's `read_byte_raw_mem` (`puts_byte_case6`). Likewise the byte at `k` is asked
only when it has an owner (`hown`, after `hk`): Vellvm's
`access_allowed` lets an owner `none` through, and `MemRel` (`read_core`) excludes it at the site.
The callee is the global `@puts` itself (`hf0 : f = @puts`, after the `puts_denotation` lookup):
a call through another operand that `F` maps to `puts` is not
asked. `callPuts6_scan`'s head is a direct `@puts` call, so it supplies `hf0` by `rfl`. -/
def PutsScanOk (E : N → Prop) (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) : Prop :=
  ∀ x : Equiv.Whole.RunHypF3.VPos, Equiv.Whole.F6.Reach6 p F x →
    Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
  ∀ (iid : instr_id) (dt : dtyp) (f : exp dtyp) (t : dtyp) (e : exp dtyp)
    (pa : List param_attr) (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp))
    (md : List (metadata dtyp)) (cc : code dtyp),
    x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc →
  ∀ fv : dvalue, Equiv.Whole.RunHypF3.EvalTo F none f x.st fv →
    lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation →
    f = EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) →
  ∀ sp : ptr, Equiv.Whole.RunHypF3.EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp)) →
  ∀ k : Nat, (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat j)) x.st
        (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) →
  (∃ d, Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat k)) x.st d x.st) →
  (∀ mb aid', read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) =
      some (mb, aid') → aid'.isSome) →
  PutsScanByte E x.st sp k

/-- `PutsScanOk` at the empty exemption holds (the default instance of `callPuts6_scan`). -/
theorem putsScanOk_false (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) :
    PutsScanOk (fun _ => False) p F :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

open Equiv.Ops Equiv.Bridge LLVM2Lean.IR

/-! ## One byte -/

/-- **An `i8` load's refusal of one byte**: the byte is `unspec`, or a fragment that LLVM2Lean
resolves to poison (`Fixed.leafHidesAddr`'s `lost`). -/
theorem refusal_one (m : Mem) (lb : Byte)
    (h : Fixed.loadRefusal m.fixedOf (.int 8) [lb] ≠ none) :
    lb = .unspec ∨ ∃ q j as, lb = .frag q j as ∧ m.resolveByte lb = Byte.poison := by
  cases lb with
  | bits v pm => exact absurd (Fixed.loadRefusal_of_allBits (fun x hx => by
      simp at hx; exact ⟨v, pm, hx⟩)) h
  | unspec => exact .inl rfl
  | frag q j as =>
    refine .inr ⟨q, j, as, rfl, ?_⟩
    apply Classical.byContradiction
    intro hne
    apply h
    have hne' : (Fixed.resolveByte m.fixedOf (.frag q j as) == Byte.poison) = false := by
      simpa [Mem.resolveByte] using hne
    simp [Fixed.loadRefusal, Bytes.unspecHit, Bytes.leafUnspec, Fixed.loadHidesAddr,
      Fixed.leafHidesAddr, Ty.leaves, Byte.isUnspec, hne']

/-- A related LLVM2Lean fragment comes from a Vellvm pointer byte, in address space 0. -/
theorem byteRel_frag {ι : PtrMap} {vb : Vellvm.Semantics.MemoryBytes.memory_byte} {lb : Byte}
    (hbr : ByteRel ι vb lb) {q : Ptr} {j : Fin 8} {as : AddrSpace} (he : lb = .frag q j as) :
    ∃ p i, vb = .BYTE_Pointer p i ∧ PtrRel ι p (.val q) ∧ as = 0 := by
  cases hbr with
  | frag p q' i hi hp => cases he; exact ⟨p, i, rfl, hp, rfl⟩
  | int => cases he
  | noprov => cases he
  | mixed => cases he

/-- A related LLVM2Lean byte is never `unspec`. -/
theorem byteRel_ne_unspec {ι : PtrMap} {vb : Vellvm.Semantics.MemoryBytes.memory_byte} {lb : Byte}
    (hbr : ByteRel ι vb lb) : lb ≠ .unspec := by
  cases hbr <;> exact fun h => by cases h


/-- **One byte of `puts`' string, F6** (sub-goal `puts_byte_case6`; `PutsStrF4.puts_byte_case`
without the no-fragment premise). Under `MemRel`, `AddrAgreeNoArgv`, the null block, no mapped label
block, and no `argv` pointer in the byte (`hva`, Vellvm side), one of:
* (a) both sides load the same `i8` (a data byte, or a fragment of a pointer into a named block, live
  or dead: its address byte through `PtrRel` and `AddrAgreeNoArgv`);
* (b) Vellvm's `i8` load answers a value that is not an `i8` (poison), keeping the state;
* (c) LLVM2Lean's `i8` load is refused (`Fixed.loadRefusal`), and Vellvm's byte is a fragment of a
  pointer `pp` into an allocation `aidU` whose block LLVM2Lean marks `unnamed` (`resolveByte`'s
  poison cases: `as ≠ 0` and `inrange` are excluded by `ByteRel.frag`/`PtrRel`, label blocks by
  `hlab`, the null block by `hN`). -/
theorem puts_byte_case6 {E : N → Prop} (μ : MemMap) (s : VState) (m : Mem) (h : MemRel μ s m)
    (hA : AddrAgreeExcept E μ.ι m) (hN : NullBlk m)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → m.labelAt b = false)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hacc : AccessOk m (blockPtr b addr base) 1 1 (μ.size aid) false)
    (hnopad : μ.pad b (blockPtr b addr base).off.toNat = false)
    (hva : (∃ d, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = Ret (s, d)) →
      (∀ mb aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) addr =
        some (mb, aid') → aid'.isSome) →
      ∀ pp idx aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) addr =
      some (BYTE_Pointer pp idx, aid') → ∀ k ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx), ¬ E k)
    (k : BlockMeta) (hck : m.check (blockPtr b addr base) 1 1 .read = .ok k) :
    (∃ w : BitVec 8, m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok (.int 8 (.val w)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s =
        Ret (s, DVALUE_Base (DVALUE_I 8 (Int.ofBV 8 w)))) ∨
    (∃ d, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = Ret (s, d) ∧
      Equiv.Whole.GlueF4.isI8 d = false) ∨
    (Fixed.loadRefusal m.fixedOf (.int 8) (m.readBytes b (blockPtr b addr base).off.toNat 1) ≠ none ∧
      ∃ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) (aid' : Option N) (c : Z) (aidU : N)
        (bU : BlockId) (baseU : Z),
        read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) addr =
          some (BYTE_Pointer pp idx, aid') ∧
        Equiv.Whole.RunHypF3.ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aidU) ∧
        μ.ι.blockOf aidU = some (bU, baseU) ∧ m.unnamedAt bU = true) := by
  have h1 : (Ty.int 8).storeSize = 1 := rfl
  have hnopad1 : ∀ i < 1, μ.pad b ((blockPtr b addr base).off.toNat + i) = false :=
    fun i hi => by have : i = 0 := by omega
                   subst this; simpa using hnopad
  -- Vellvm's byte at `addr` and its relation to LLVM2Lean's byte.
  have hbo := bytesOf_of_check' hck hacc.notDead
  have hrb : m.readBytes b (blockPtr b addr base).off.toNat 1 =
      [m.byteAt b (blockPtr b addr base).off.toNat] := by
    simp [Mem.readBytes]
  have hZ : Z.ofInt (addr.toInt + ((0 : Nat) : Int)) = addr := by
    simp [Equiv.Bridge.Num.Z_ofInt_toInt]
  have hvb : ∃ vb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) addr =
      some (vb, some aid) ∧ ByteRel μ.ι vb (m.byteAt b (blockPtr b addr base).off.toNat) := by
    have hr := read_core μ s m h addr aid b base hι (by omega) hoff.2 1 1 (by omega) hacc hnopad1
    rw [hck] at hr
    revert hr
    generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat 1)) s = r
    intro hr
    cases hr with
    | val a _ hh =>
      obtain ⟨s', vbs⟩ := a
      obtain ⟨-, -, hlv, hll, hrel, hrd⟩ := hh
      have hl : (m.bytesOf k (blockPtr b addr base) 1).length = 1 := hll
      refine ⟨vbs[0]'(by omega), ?_, ?_⟩
      · have := hrd 0 (by omega); rw [hZ] at this; exact this
      · have := hrel 0 (by omega) (by omega)
        have e : (m.bytesOf k (blockPtr b addr base) 1)[0]'(by omega) =
            m.byteAt b (blockPtr b addr base).off.toNat := by
          simp only [hbo, hrb]; rfl
        rw [e] at this; exact this
  obtain ⟨vb, hrd, hbr⟩ := hvb
  -- the `i8` load at `addr` runs (`hva`'s first premise): the byte is owned by `aid`
  have hL : ∃ d, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = Ret (s, d) := by
    obtain ⟨d, hd⟩ := Equiv.Whole.FnF4AggI64RunHypMem912.load_i8_total vb
    exact ⟨d, Equiv.Whole.PutsF4Examples.load_i8_byte s addr aid vb d (by rw [hZ]; exact hrd) hd⟩
  -- the byte at `addr` has an owner (`hva`'s second premise; MemRel's `read_core`)
  have hO : ∀ mb aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) addr =
      some (mb, aid') → aid'.isSome := by
    intro mb aid' hr; rw [hrd] at hr; cases hr; rfl
  have hnull : ∀ k', m.meta? 0 = some k' → k'.addr = 0 := by
    obtain ⟨k0, hk0, ha0, -⟩ := hN
    intro k' hk'; rw [hk0] at hk'; cases hk'; exact ha0
  by_cases href : Fixed.loadRefusal m.fixedOf (.int 8)
      (m.readBytes b (blockPtr b addr base).off.toNat 1) = none
  · -- No refusal: `load_scalar_frag` on the allocations outside `argv`.
    classical
    let ι' : PtrMap := ⟨fun a => if E a then none else μ.ι.blockOf a⟩
    have hA' : AddrAgree ι' m := by
      intro a b' base' k' hb hk'
      simp only [ι'] at hb
      split at hb
      · cases hb
      · exact hA a b' base' k' (by assumption) hb hk'
    have hsub : ∀ i < (Ty.int 8).storeSize, ∀ q j as,
        m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag q j as →
        ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') →
          ι'.blockOf aid' = some (q.blk, base') := by
      intro i hi q j as he a' base' hb
      rw [h1] at hi
      have : i = 0 := by omega
      subst this
      obtain ⟨p, i, rfl, hp, -⟩ := byteRel_frag hbr (by simpa using he)
      have hna : ¬ E a' := by
        cases hp with
        | alloc a0 aid0 b0 base0 hb0 =>
          have e := h.inj.2 _ _ _ _ _ hb hb0
          subst e
          exact hva hL hO _ _ _ hrd a' (by simp [Equiv.Whole.GlueF4.mbAids, VPtr.aid?])
        | nullBlock a0 => exact absurd rfl (h.inj.1 _ _ _ hb)
        | nullBlockWild a0 => exact absurd rfl (h.inj.1 _ _ _ hb)
      simp [ι', hna, hb]
    have H := Equiv.Sim.InstrF6Load.load_scalar_frag μ s m h hA' hnull (.DTYPE_I 8) (.int 8)
      (TyRel.int 8) (Or.inl ⟨8, rfl, by decide⟩) rfl (storeSizeAgree_int 8) (by rw [h1]; decide)
      addr aid b base hι hoff 1 (by rw [h1]; exact hacc) (by rw [h1]; exact hnopad1) hsub
      (by rw [h1]; exact href)
    rw [memM_interp_eq_runMemE]
    have hok : ∃ v, m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok v := by
      rw [loadU_val _ _ _ _ rfl, h1, hck]
      simp only [Except.bind]
      rw [hbo, href]
      exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := hok
    rw [hv] at H
    revert H
    generalize runMemE (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = r
    intro H
    cases H with
    | val a _ hv' =>
      obtain ⟨σ, d⟩ := a
      obtain ⟨rfl, -, hvr⟩ := hv'
      cases hvr with
      | int _ x =>
        refine .inl ⟨Int.toBV 8 x, hv, ?_⟩
        rw [Int.ofBV_toBV]; rfl
      | poison _ t ht =>
        exact .inr (.inl ⟨_, rfl, rfl⟩)
  · -- Refused: the byte is a fragment LLVM2Lean resolves to poison, so its block is `unnamed`.
    refine .inr (.inr ⟨href, ?_⟩)
    rw [hrb] at href
    rcases refusal_one m _ href with he | ⟨q, j, as, he, hpo⟩
    · exact absurd he (byteRel_ne_unspec hbr)
    obtain ⟨p, i, rfl, hp, rfl⟩ := byteRel_frag hbr he
    rw [he, Mem.resolveByte_frag] at hpo
    have hof : ∀ a : BitVec 8, Byte.ofBits a ≠ Byte.poison := by
      intro a e; cases e
    cases hp with
    | alloc a0 aid0 b0 base0 hb0 =>
      obtain ⟨k0, hk0⟩ := h.mapped _ _ _ hb0
      have hl0 := hlab _ _ _ hb0
      refine ⟨_, i, some aid, a0, aid0, b0, base0, hrd, rfl, hb0, ?_⟩
      revert hpo
      simp only [hl0, Mem.addrOf, hk0, Ptr.inrFree]
      cases m.unnamedAt b0
      · simp; exact hof _
      · intro; rfl
    | nullBlock a0 =>
      exfalso
      obtain ⟨k0, hk0, -, hu, hl⟩ := hN
      revert hpo
      simp [Mem.unnamedAt, Mem.labelAt, Mem.addrOf, hk0, hu, hl, Ptr.inrFree]
      exact hof _
    | nullBlockWild a0 =>
      exfalso
      obtain ⟨k0, hk0, -, hu, hl⟩ := hN
      revert hpo
      simp [Mem.unnamedAt, Mem.labelAt, Mem.addrOf, hk0, hu, hl, Ptr.inrFree]
      exact hof _

/-! ## The string -/

/-- **The scan of `puts`' string, lazily** (`PutsStrF4.puts_scan` with each byte's case asked only
under a non-zero prefix): byte `i`'s case is needed only when bytes `0 … i-1` are non-zero `P` bytes,
which are the bytes `puts` reads before byte `i`. The conclusion is `puts_scan`'s. -/
theorem puts_scan_lazy (P : Nat → BitVec 8 → Prop) (Bad : Nat → Prop) :
    ∀ (N : Nat), (∀ i < N, (∀ j < i, ∃ y, y ≠ 0#8 ∧ P j y) → (∃ y, P i y) ∨ Bad i) →
    (∃ xs : List (BitVec 8), xs.length < N ∧ (∀ y ∈ xs, y ≠ 0#8) ∧
        ∀ i ≤ xs.length, P i ((xs ++ [0#8]).getD i 0#8)) ∨
      (∃ k < N, (∀ j < k, ∃ y, y ≠ 0#8 ∧ P j y) ∧ Bad k) ∨
      (∃ xs : List (BitVec 8), xs.length = N ∧ (∀ y ∈ xs, y ≠ 0#8) ∧
        ∀ i < N, P i (xs.getD i 0#8))
  | 0, _ => .inr (.inr ⟨[], rfl, by simp, by simp⟩)
  | N + 1, h => by
    rcases puts_scan_lazy P Bad N (fun i hi => h i (by omega)) with
      ⟨xs, hl, hnz, hP⟩ | ⟨k, hk, hj, hB⟩ | ⟨xs, hl, hnz, hP⟩
    · exact .inl ⟨xs, by omega, hnz, hP⟩
    · exact .inr (.inl ⟨k, by omega, hj, hB⟩)
    · have hpre : ∀ j < N, ∃ y, y ≠ 0#8 ∧ P j y := fun j hj => by
        refine ⟨xs.getD j 0#8, hnz _ ?_, hP j hj⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp
      rcases h N (by omega) hpre with ⟨y, hy⟩ | hB
      · by_cases hy0 : y = 0#8
        · subst hy0
          refine .inl ⟨xs, by omega, hnz, fun i hi => ?_⟩
          rcases Nat.lt_or_eq_of_le hi with hi | hi
          · have := hP i (by omega)
            rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
              ← List.getD_eq_getElem?_getD]
          · subst hi; rw [← hl] at hy
            simpa [List.getD_eq_getElem?_getD] using hy
        · refine .inr (.inr ⟨xs ++ [y], by simp [hl], ?_, fun i hi => ?_⟩)
          · intro z hz; rcases List.mem_append.1 hz with hz | hz
            · exact hnz z hz
            · simp at hz; subst hz; exact hy0
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hi
            · have := hP i hi
              rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
            · obtain rfl : i = xs.length := by omega
              rw [← hl] at hy
              simpa [List.getD_eq_getElem?_getD] using hy
      · exact .inr (.inl ⟨N, by omega, hpre, hB⟩)

/-- **`puts`' string, case by case, F6** (sub-goal `puts_string_cases6`; `PutsStrF4.puts_string_cases`
over `puts_byte_case6`). Given the facts of each of the `n` bytes from the argument to the end of its
object (offset in range, `AccessOk`, no padding, LLVM2Lean's read check) and, for `hva`, only lazily:
a pointer byte at offset `i` carries no id in `E` once the bytes before it read as non-zero `i8`s on
Vellvm's side (the bytes `puts` actually scans), one of:
* (i) the bytes up to a zero inside the object load as the same `i8`s on both sides: LLVM2Lean's
  `loadU` facts (`readCStr_of_loads`'s premise) and Vellvm's `Loads` (`puts_reach`'s premise);
* (ii) a byte before any zero is not an `i8` on Vellvm's side (`GlueF4.BadPutsByte`'s data);
* (iii) a byte before any zero is a fragment of a pointer into an `unnamed` block
  (`F6.BadUnnamedPuts`'s data, with `UnnamedAid` from `UnnamedOk6` at the caller), LLVM2Lean refusing
  its load;
* (iv) no byte of the object is zero, and every byte loads as the same `i8` on both sides
  (`RelF4.PutsStrNoZero`'s loads). -/
theorem puts_string_cases6 {E : N → Prop} (F : Equiv.Whole.RunHypF3.FTab) (μ : MemMap) (s : FusedS) (m : Mem)
    (h : MemRel μ s.1 m) (hA : AddrAgreeExcept E μ.ι m) (hN : NullBlk m)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → m.labelAt b = false)
    (addr : Z) (aid : N) (bk : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (bk, base))
    (kk : BlockMeta) (n : Nat)
    (hbyte : ∀ i < n,
      (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
      AccessOk m ((blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
      μ.pad bk ((blockPtr bk addr base).add i).off.toNat = false ∧
      m.check ((blockPtr bk addr base).add i) 1 1 .read = .ok kk)
    (hva : ∀ i < n, (∀ j < i, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
        Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
          s (DVALUE_Base (DVALUE_I 8 b)) s ∧
        Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) →
      (∃ d, Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat i))
        s d s) →
      (∀ mb aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack s.1))
        (Z.ofInt (addr.toInt + i)) = some (mb, aid') → aid'.isSome) →
      ∀ pp idx aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack s.1))
        (Z.ofInt (addr.toInt + i)) = some (BYTE_Pointer pp idx, aid') →
      ∀ k ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx), ¬ E k) :
    (∃ xs : List (BitVec 8), xs.length < n ∧ (∀ y ∈ xs, y ≠ 0#8) ∧
      Equiv.Whole.LibIOF4.Puts.Loads s.1 addr (some [aid]) 0
        (xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y) ++
          [Vellvm.Numeric.Integers.zero 8]) ∧
      ∀ i ≤ xs.length, m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 =
          .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8)))) ∨
    (∃ k < n, (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
        Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
          s (DVALUE_Base (DVALUE_I 8 b)) s ∧
        Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) ∧
      ∃ d, Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat k))
          s d s ∧ Equiv.Whole.GlueF4.isI8 d = false) ∨
    (∃ k < n, (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
        Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
          s (DVALUE_Base (DVALUE_I 8 b)) s ∧
        Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) ∧
      ∃ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) (aid' : Option N) (c : Z) (aidU : N)
        (bU : BlockId) (baseU : Z),
        read_byte_raw_mem (Memory_stack_memory (state_memory_stack s.1)) (Z.ofInt (addr.toInt + k)) =
          some (BYTE_Pointer pp idx, aid') ∧
        Equiv.Whole.RunHypF3.ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aidU) ∧
        μ.ι.blockOf aidU = some (bU, baseU) ∧ m.unnamedAt bU = true) ∨
    (∃ xs : List (BitVec 8), xs.length = n ∧ (∀ y ∈ xs, y ≠ 0#8) ∧
      Equiv.Whole.LibIOF4.Puts.Loads s.1 addr (some [aid]) 0
        (xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y)) ∧
      ∀ i < n, m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 =
        .ok (.int 8 (.val (xs.getD i 0#8)))) := by
  -- the Vellvm load of byte `i`
  let VL : Nat → dvalue → Prop := fun i d =>
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (vptr (Z.ofInt (addr.toInt + (i : Int)), some [aid])))) s.1 = Ret (s.1, d)
  let P : Nat → BitVec 8 → Prop := fun i y =>
    m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 = .ok (.int 8 (.val y)) ∧
      VL i (DVALUE_Base (DVALUE_I 8 (Int.ofBV 8 y)))
  let BadV : Nat → Prop := fun i => ∃ d, VL i d ∧ Equiv.Whole.GlueF4.isI8 d = false
  let BadU : Nat → Prop := fun i =>
      ∃ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) (aid' : Option N) (c : Z) (aidU : N)
        (bU : BlockId) (baseU : Z),
        read_byte_raw_mem (Memory_stack_memory (state_memory_stack s.1)) (Z.ofInt (addr.toInt + i)) =
          some (BYTE_Pointer pp idx, aid') ∧
        Equiv.Whole.RunHypF3.ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aidU) ∧
        μ.ι.blockOf aidU = some (bU, baseU) ∧ m.unnamedAt bU = true
  have hpre : ∀ k, (∀ j < k, ∃ y, y ≠ 0#8 ∧ P j y) → ∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
        s (DVALUE_Base (DVALUE_I 8 b)) s ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false := by
    intro k hj j hjk
    obtain ⟨y, hy0, -, hv⟩ := hj j hjk
    exact ⟨_, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F addr _ j s _ hv, Equiv.Whole.LibIOF4.Puts.ne_zero_eq y hy0⟩
  have hcase : ∀ i < n, (∀ j < i, ∃ y, y ≠ 0#8 ∧ P j y) → (∃ y, P i y) ∨ (BadV i ∨ BadU i) := by
    intro i hi hji
    obtain ⟨hoff, hacc, hpad, hck⟩ := hbyte i hi
    have hoff' : 0 ≤ (Z.ofInt (addr.toInt + i)).toInt - base.toInt ∧
        (Z.ofInt (addr.toInt + i)).toInt - base.toInt < 2 ^ 64 := by
      rw [Z.toInt_ofInt]; exact hoff
    rw [← Equiv.Whole.LibIOF4.Puts.blockPtr_add] at hacc hpad hck
    rcases puts_byte_case6 μ s.1 m h hA hN hlab _ aid bk base hι hoff' hacc hpad (fun ⟨d, hd⟩ hO => hva i hi (hpre i hji)
      ⟨d, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F addr _ i s d hd⟩ hO) kk hck with
      ⟨w, hl, hv⟩ | ⟨d, hv, hd⟩ | ⟨-, hu⟩
    · refine .inl ⟨w, ?_, hv⟩
      rw [← Equiv.Whole.LibIOF4.Puts.blockPtr_add]; exact hl
    · exact .inr (.inl ⟨d, hv, hd⟩)
    · exact .inr (.inr hu)
  have e0 : ∀ i : Nat, addr.toInt + ((0 : Z).toInt + (i : Int)) = addr.toInt + (i : Int) := by
    intro i; rw [show (0 : Z).toInt = 0 from rfl, Int.zero_add]
  rcases puts_scan_lazy P (fun i => BadV i ∨ BadU i) n hcase with ⟨xs, hl, hnz, hP⟩ |
      ⟨k, hk, hj, hB⟩ | ⟨xs, hl, hnz, hP⟩
  · refine .inl ⟨xs, hl, hnz, ?_, fun i hi => (hP i hi).1⟩
    refine Equiv.Whole.LibIOF4.Puts.loads_of s.1 addr _ _ 0 fun i hi => ?_
    simp only [List.length_append, List.length_map, List.length_singleton] at hi
    rw [e0]
    have := (hP i (by omega)).2
    have hz : Equiv.Bridge.Int.ofBV 8 (0#8 : BitVec 8) = Vellvm.Numeric.Integers.zero 8 := by
      have := Int.ofBV_toBV 8 (Vellvm.Numeric.Integers.zero 8)
      rw [Equiv.Bridge.Int.toBV_zero] at this
      exact this
    rcases Nat.lt_or_ge i xs.length with hlt | hge
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
        Option.getD_some] at this
      rw [List.getElem_append_left (by simpa using hlt), List.getElem_map]; exact this
    · have hi' : i = xs.length := by omega
      subst hi'
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at this
      simp only [List.getElem?_cons_zero, Option.getD_some, hz] at this
      rw [List.getElem_append_right (by simp)]
      simpa using this
  · rcases hB with ⟨d, hv, hd⟩ | hu
    · exact .inr (.inl ⟨k, hk, hpre k hj, d, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F addr _ k s d hv, hd⟩)
    · exact .inr (.inr (.inl ⟨k, hk, hpre k hj, hu⟩))
  · refine .inr (.inr (.inr ⟨xs, hl, hnz, ?_, fun i hi => (hP i hi).1⟩))
    refine Equiv.Whole.LibIOF4.Puts.loads_of s.1 addr _ _ 0 fun i hi => ?_
    simp only [List.length_map] at hi
    rw [e0]
    have := (hP i (by omega)).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [List.getElem_map]; exact this

/-! ## The argument -/

/-- **Each byte of a global's object is a covered `i8` read, F6** (`RelF4.global_str_facts` without
its no-fragment premise `hnf` and conclusion; the proof is `global_str_facts`' with those two parts
removed). A live, visible, unpadded global/const block of positive size `μ.size aid`, aligned, inside
the address space, read through its base pointer by an access-free state. -/
theorem global_str_facts6 {μ : MemMap} {s : St} {addr : Z} {aid : N} {bk : BlockId} {k : BlockMeta}
    (hb0 : bk ≠ 0) (hk : s.mem.meta? bk = some k) (hlive : k.live = .alive) (hhid : k.hidden = false)
    (hkind : k.kind = .global ∨ k.kind = .const) (hpad : ∀ o, μ.pad bk o = false)
    (hsz : k.size = μ.size aid) (hpos : 0 < k.size) (hal : 0 < k.align)
    (hfit : k.addr.toNat + k.size < 2 ^ 64) (hA : s.accessFree = true) :
    ∃ aa : BitVec 64, 0 < k.size ∧ addr.toInt - addr.toInt + k.size = (μ.size aid : Int) ∧
      (blockPtr bk addr addr).off.toNat + k.size = k.size ∧
      (∀ i < k.size,
        (0 ≤ addr.toInt + i - addr.toInt ∧ addr.toInt + i - addr.toInt < 2 ^ 64) ∧
        AccessOk s.mem ((blockPtr bk addr addr).add i) 1 1 (μ.size aid) false ∧
        μ.pad bk ((blockPtr bk addr addr).add i).off.toNat = false ∧
        s.mem.check ((blockPtr bk addr addr).add i) 1 1 .read = .ok k) ∧
      (PPtr.val (blockPtr bk addr addr)).addr? s.mem = some aa ∧
      s.mem.meta? bk = some k ∧ s.mem.hiddenAt bk = false ∧ k.live ≠ .dead ∧
      s.accessFree = true := by
  have hoff0 : (blockPtr bk addr addr).off.toNat = 0 := by
    have := Equiv.Whole.RelF4.blockPtr_self_add_off bk addr 0 (Nat.two_pow_pos 64)
    simpa only [Ptr.add_zero] using this
  have hld : k.live ≠ .dead := by rw [hlive]; decide
  refine ⟨k.addr + (blockPtr bk addr addr).off, hpos, by rw [← hsz]; omega, by omega,
    fun i hi => ?_, Mem.addrOf_eq hk, hk, by simp [Mem.hiddenAt, hk, hhid], hld,
    hA⟩
  have hi64 : i < 2 ^ 64 := by omega
  have ho := Equiv.Whole.RelF4.blockPtr_self_add_off bk addr i hi64
  have hkb : ∀ k', s.mem.meta? ((blockPtr bk addr addr).add i).blk = some k' → k' = k := by
    intro k' hk'
    simp only [Ptr.add_blk] at hk'
    rw [hk] at hk'; cases hk'; rfl
  have hacc : AccessOk s.mem ((blockPtr bk addr addr).add i) 1 1 (μ.size aid) false :=
    { notDead := fun k' hk' => (hkb k' hk') ▸ hld
      notHidden := fun k' hk' _ => (hkb k' hk') ▸ hhid
      aligned := fun k' hk' _ => (hkb k' hk') ▸ ⟨hal, Nat.mod_one _, Nat.mod_one _⟩
      writable := fun _ _ _ h => by cases h
      size := fun k' hk' _ => by rw [ho]; omega
      notFunc := fun k' hk' => by
        rw [hkb k' hk']; rcases hkind with h | h <;> rw [h] <;> decide }
  refine ⟨⟨by omega, by omega⟩, hacc, hpad _, ?_⟩
  rw [Mem.check_eq_ok_iff]
  refine ⟨hb0, hk, ?_, hhid, ?_, ?_, ⟨hal, .inl (Nat.mod_one _)⟩, .inl (Nat.mod_one _), ?_⟩
  · rw [hlive]; decide
  · intro h; cases h
  · rw [ho]; omega
  · intro _; exact Mem.reused_of_live_ne hld

/-- **`puts(@g)`'s argument, F6** (sub-goal `puts_global_arg6`; `WalkCallF5.puts_global_arg5`
without `NoFrag4` and without the no-fragment conjunct): the argument is the base pointer of `@g`'s
block, whose bytes are covered `i8` reads, and those bytes hold no `argv` pointer (`hNA`). The
global's positive size is `hsz` (`FactsF6.globals_storeSize_pos_F6` at F6). -/
theorem puts_global_arg6 {E : N → Prop} {q : Vellvm.Syntax.CFG.mcfg dtyp}
    {μ : MemMap} {genv : rmap dvalue} {s0 s : St} {st : FusedS} {l : Vellvm.Semantics.Handlers.local_env}
    {ρ : Env}
    (hsz : ∀ g ∈ q.m_globals,
      0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ).toNat)
    (hG : Equiv.Whole.GlueF4.GlobalsInv μ q genv s0)
    (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv s0.mem)
    (hFK : Equiv.Whole.GlueF3.FixedKept s0.mem s.mem)
    (hinv : Equiv.Ops.MemInv μ st.1 s.mem) (hBS : Equiv.Sim.BlockSane4.BlockSane4 μ s.mem)
    (hA : s.accessFree = true) (hgv : globals st = genv)
    (hNA : GlobBytesExcept6 E st)
    {g : raw_id} (hgn : g ∈ Equiv.Corr.globNamesD q) {dt : dtyp} {dv0 : dvalue} {w0 : Val}
    (hat : Equiv.Sim.OpdF5.atomVal5 l genv (some dt) (EXP_Ident (ID_Global g)) = some dv0)
    (hsrc : Equiv.Sim.CallF5.ArgSrc5 μ s.mem l ρ dt (EXP_Ident (ID_Global g)) dv0 w0) :
    ∃ (addr : Z) (aid : N) (bk : BlockId) (base : Z) (aa : BitVec 64) (kk : BlockMeta) (n : Nat),
        dv0 = DVALUE_Base (DVALUE_Pointer (addr, some [aid])) ∧
        w0 = .ptr (.val (blockPtr bk addr base)) ∧ μ.ι.blockOf aid = some (bk, base) ∧
        0 < n ∧ addr.toInt - base.toInt + n = (μ.size aid : Int) ∧
        (blockPtr bk addr base).off.toNat + n = kk.size ∧
        (∀ i < n,
          (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
          AccessOk s.mem ((blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
          μ.pad bk ((blockPtr bk addr base).add i).off.toNat = false ∧
          s.mem.check ((blockPtr bk addr base).add i) 1 1 .read = .ok kk) ∧
        (∀ i < n, ∀ mb aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack st.1))
          (Z.ofInt (addr.toInt + i)) = some (mb, aid') →
          ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ E k) ∧
        (PPtr.val (blockPtr bk addr base)).addr? s.mem = some aa ∧
        s.mem.meta? bk = some kk ∧ s.mem.hiddenAt bk = false ∧ kk.live ≠ .dead ∧
        s.accessFree = true := by
  simp only [Equiv.Corr.globNamesD, List.mem_map] at hgn
  obtain ⟨vg, hvg, rfl⟩ := hgn
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hvg
  obtain ⟨pv, pl, hpv, hpl, hr⟩ := hG i vg hi
  have hlk : Maps.lookup vg.g_ident genv = some dv0 := by
    simpa [Equiv.Sim.OpdF5.atomVal5] using hat
  have hdv : dv0 = DVALUE_Base (DVALUE_Pointer pv) := by
    rw [show Maps.lookup vg.g_ident genv = RM.find vg.g_ident genv from rfl, hpv] at hlk
    cases hlk; rfl
  subst hdv
  obtain ⟨aid, b, k, haid, hb, hk, hst, -, hks⟩ :=
    (Equiv.Whole.RelF4.globalsLogInv_of_fixedKept hFK hGLog).1 vg hvg pv hpv
  obtain ⟨addr, pr⟩ := pv
  have hpr : pr = some [aid] := by
    simp only [Equiv.Bridge.VPtr.aid?] at haid; split at haid <;> simp_all
  subst hpr
  simp only at hb
  rcases hsrc with ⟨_, he, -⟩ | ⟨q', rfl, hac, hgp⟩ | ⟨-, ht, -⟩
  · cases he
  rotate_left
  · simp [Equiv.Whole.RelF3.dvPtrs] at ht
  rcases hac with ⟨h, -⟩ | ⟨a', h, -⟩ | ⟨a', aid', b', base', h, hb', rfl, -⟩
  · cases h
  · cases h
  cases h
  rw [hb] at hb'; cases hb'
  obtain ⟨a2, aid2, b2, base2, k2, he2, hb2, hk2, hkind, hlive, hhid, hpad⟩ := hgp _ _ rfl
  cases he2
  rw [hb] at hb2; cases hb2
  rw [hk] at hk2; cases hk2
  have hpos : 0 < k.size := by
    have := hsz vg hvg
    omega
  obtain ⟨aa, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := global_str_facts6 (μ := μ) (s := s) (addr := addr)
    (hinv.rel.inj.1 _ _ _ hb) hk hlive hhid hkind hpad hks hpos (hBS.align_pos hb hk)
    (hinv.wf.fits hk) hA
  refine ⟨addr, aid, b, addr, aa, k, k.size, rfl, rfl, hb, h1, h2, h3, h4, ?_, h5, h6, h7, h8, h9⟩
  -- the bytes of `@g`'s object belong to `aid`, which `@g`'s value carries: no `argv` pointer
  intro j hj mb aid' hrd
  obtain ⟨mb', hrd'⟩ := hinv.rel.bytesL aid b addr k j hb hk hlive (by omega)
  rw [hrd'] at hrd
  cases hrd
  refine hNA _ mb aid hrd' ⟨vg.g_ident, DVALUE_Base (DVALUE_Pointer (addr, some [aid])), ?_, ?_⟩
  · rw [hgv]; exact hlk
  · simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]

/-! ## Both sides of `puts` -/

section
open Vellvm.Numeric Equiv.Whole.LibIOF4.Puts Equiv.Whole.LibIOPlainF4 Equiv.Whole.LibIOPutsPlainF4
open FVM
local instance : Who := Who.main

/-- **Both sides of `puts` on the string, F6** (`LibIOPutsPlainF4.puts_agree` from the loads
themselves: Vellvm's `Loads` and LLVM2Lean's `loadU` facts, as `puts_string_cases6`'s case (i) gives
them; no `MemInv`, no no-fragment conjunct). -/
theorem puts_agree6 {T O : Type} (r : Runner T O) (cc : cconv) (dt dt0 : dtyp)
    (K : dvalue ⊕ dvalue → CFGtop T) (sv : FusedS) (addr : Z) (aid : N) (b : BlockId) (base : Z)
    (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hLd : Loads sv.1 addr (some [aid]) 0
      (xs.map (fun x : BitVec 8 => Equiv.Bridge.Int.ofBV 8 x) ++ [Integers.zero 8]))
    (m : Module) (d : DeclId) (dc : Decl) (a : BitVec 64) (tys : List Ty) (site : FnAttrs)
    (o : Orc) (s : St)
    (hl : ∀ i ≤ xs.length, s.mem.loadU (.int 8) (.val ((blockPtr b addr base).add i)) 1 =
      .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8))))
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val (blockPtr b addr base)).addr? s.mem = some a)
    (k : _) (hk : s.mem.meta? b = some k) (hh : s.mem.hiddenAt b = false)
    (hck : s.mem.check (blockPtr b addr base) 1 1 .read = .ok k) (hkl : k.live ≠ .dead)
    (hsz : xs.length ≤ k.size) (hpass : s.accessFree = true) (hos : s.os.started = false) :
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
  refine ⟨?_, ?_⟩
  · exact puts_reach r cc dt dt0 addr (some [aid]) K sv _
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact ne_zero_eq x (hnz x hx))
      hLd
  · rw [show Equiv.V.bytes bsV = LLVM2Lean.IR.Own.cBytes xs ++ [10] from puts_bytes xs]
    have hr := readCStr_of_loads s.mem (blockPtr b addr base) xs hnz hl k hk hh hck hkl hsz
    exact puts_call m d dc _ a tys site o s _ h0 hd hb hrep hat hpa hK ht hp hr hpass hos
end

end Equiv.Whole.PutsStrF6
