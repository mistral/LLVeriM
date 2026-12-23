import Equiv.Whole.UBFreePrefixLockF4
import Equiv.Whole.UBFreeF4Converse
import Equiv.Whole.RelF4Lock
import Equiv.Whole.RelF4Walk
import Equiv.Sim.FreeErrSite
import Equiv.Sim.MemIntrSim4Dispatch

/-!
# The converse at a lock-related head (statement)

`UBFreePrefixLockF4.prefixLock_stmt` reaches the first `Bad4` position of Vellvm's run with the
lock's relation (`blk_walk4`'s hypotheses, `MidBlockF4 … (InvF4 …) (some x)`). There `Kept` rules
out the non-UB kinds, so the head is `BadUB4`. `converse4_stmt` turns that into LLVM2Lean's UB on
the rest of the segment.

## Two extra invariants

`MidBlockF4`/`InvF4` carry each block fact forward, from Vellvm's log to LLVM2Lean's block:
`RelF3.LogMatch` gives `le.size = μ.size aid` and `al ∣ le.align → al ∣ k.align`, and
`GlueF4.ConstGlobals` gives `.const → g_constant`. The converse needs the reverse of each:
* **`LogExact`**: LLVM2Lean's block has exactly Vellvm's logged size (`BadAllocEnd`; outside
  `AllocEndVec`'s `vecPad` allocas, alloc size is store size), and every small power of two that
  divides LLVM2Lean's block alignment divides Vellvm's logged one, unless the block's alignment is
  `AlignLCand`'s (`BadAlignL`, a kept residual). `malloc` logs 8 and gets 16 in LLVM2Lean; F4's
  access alignments are in `{1, 2, 4, 8}`, which all divide 8.
* **`ConstExact`**: a `constant` global's allocation is a `.const` block (`MemInvInitF4A.
  global_block`: `kind := if isConst then .const else .global`; `Corr.GlobalRel` ties `isConst`
  to `g_constant`; `FixedKept` keeps it).

* **`HeapAlivePos`**: an alive heap block has positive size (F4's `malloc` sizes are literals
  `> 0`, `libArgsOk`; the sites' `hD4`). `converse4_free` uses it to read an alive root block back
  as Vellvm's live heap start (`HeapRel.toV` needs `0 < k.size`), which `BadFree` excludes; so the
  block is `.freed` and `Mem.free` is UB (`Mem.lean:1666`).
* **`IntrUnbound`**: no intrinsic declaration is bound in `genv` (Vellvm's entry,
  `MainEntryF4Main` l.280; `genv` is fixed after it). `converse4_puts` needs it so that a callee
  evaluating to `puts`' function is the declared `@puts`, not an intrinsic head.

They are explicit hypotheses here. They come from a conjunct of the lock or an invariant carried
beside `Reach4` in `prefixLock_stmt`; proving them at entry and across steps uses the
aid-to-instruction trace for `AlignLCand`.

## Conclusion

No events: `cl.run` starts at the head instruction, a `load`/`store`/`free`/`llvm.mem*` emits
nothing before its check, and `puts` reads the whole string (`readCStr`, `Stdio.lean:32`) before
its output.
-/

namespace Equiv.Whole.UBFreeF4Converse4

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos SegAt ptrOf)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable logG withLogG)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 InvF4)
open Equiv.Whole.UBFreeF4 (AlignLCand BadAlignL BadIntrRange)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open LLVM2Lean.IR (Module Mem St)

set_option autoImplicit false

/-- **Vellvm's log entry is LLVM2Lean's block, exactly** (the reverse of `RelF3.LogMatch`, over
`logG`): same base (`blockOf`), the block's size is the logged size, and LLVM2Lean's block
alignment adds no small power of two to the logged one unless it is `AlignLCand`'s. -/
def LogExact (q : mcfg dtyp) (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  ∀ aid le, logG q x aid = some le →
    ∃ b k, μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      k.size = le.size.toNat ∧
      ((∀ al ∈ [1, 2, 4, 8], al ∣ k.align → al ∣ le.align.toNat) ∨ AlignLCand q x aid le k.align)

/-- **A `constant` global's block is read-only** (the reverse of `GlueF4.ConstGlobals`). -/
def ConstExact (q : mcfg dtyp) (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  ∀ (g : global dtyp) (gv : dvalue) (gaddr : Z) (aid : N),
    g ∈ q.m_globals → g.g_constant = true → Maps.lookup g.g_ident (globals x.st) = some gv →
    ptrOf gv = some (gaddr, aid) →
    ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ k.kind = .const

/-- **An alive heap block has positive size** (F4's `malloc` sizes are literals `> 0`,
`libArgsOk`): `HeapSim4`'s `hD4`, as an invariant of LLVM2Lean's memory. `converse4_free` needs it
to turn an alive root block into Vellvm's live heap start (`HeapRel.toV` needs `0 < k.size`). -/
def HeapAlivePos (mem : Mem) : Prop :=
  ∀ b k fam, mem.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size

/-- **No intrinsic declaration is bound in `genv`** (`converse4_puts`): Vellvm's
`build_global_environment` binds only the non-intrinsic
declarations (`declTab`), so an intrinsic's name (`malloc`, `free`, `llvm.mem*`) has no `genv`
entry and its call goes to the intrinsic handler, never to a function in `F`. None of
`converse4_stmt`'s other hypotheses says so (`FunTable`, `LibTable` and the globals' invariants are
positive lookups), so a `genv` binding `@malloc` to `puts`' address would make `BadPutsByte` hold at a
`malloc` head. It reads only `genv`, which no step changes (`FramesV`), so it holds along a run once
it holds at `@main`'s entry: `intrUnbound_main_entry`, from `MainEntryF4Main`'s conjunct (l.280). -/
def IntrUnbound (q : mcfg dtyp) (genv : rmap dvalue) : Prop :=
  ∀ d ∈ q.m_declarations, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true →
    Maps.lookup (dc_name d) genv = none

/-- **`IntrUnbound` at `@main`'s entry**: Vellvm's real entry (`interpreter_main_entry_F4_pre`,
the conjunct of `MainEntryF4Main` l.280) leaves no intrinsic declaration bound in the environment
`s0.2.2` that `FunTable`/`LibTable` read; since `genv` is fixed along the run (`FramesV`) and the
conjunct reads nothing else, it is the `IntrUnbound` conjunct of every later block's invariant. -/
theorem intrUnbound_main_entry (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
    (hq : Vellvm.Syntax.TypToDtyp.convert_types
      (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
    (hba : Vellvm.Syntax.CFG.mcfg_block_addresses q = [])
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (ini : global dtyp → dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hgi : ∀ g ∈ q.m_globals, Equiv.Ops.MainEntryF4.GInit g (ini g).1 (ini g).2)
    (hmain : df ∈ q.m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (s0 : FusedS),
      TauTo (interpreter [string.ofString "todo"] prog)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
          (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0)
          Equiv.Sim.VInstr.mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧ IntrUnbound q s0.2.2 := by
  obtain ⟨F, fv, s0, hT, hfv, -, -, -, -, -, -, -, hIU, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre prog q df hq hba hnd hni hal hv ini hgi hmain hn
  exact ⟨F, fv, s0, hT, hfv, hIU⟩

/-- **`IntrUnbound` at `@main`'s entry, for any `main` arguments**: the
same projection from `interpreter_main_entry_F4_runs`, whose argument list `a` is any `mainArgs p`
(so it covers the argc entry as well as the main0 one). -/
theorem intrUnbound_main_entry_args (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
    (hq : Vellvm.Syntax.TypToDtyp.convert_types
      (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
    (hba : Vellvm.Syntax.CFG.mcfg_block_addresses q = [])
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (ini : global dtyp → dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hgi : ∀ g ∈ q.m_globals, Equiv.Ops.MainEntryF4.GInit g (ini g).1 (ini g).2)
    (hmain : df ∈ q.m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (a : List (dtyp × dvalue))
      (s0 : FusedS),
      TauTo (interpreter [string.ofString "todo"] prog)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0)
          Equiv.Sim.VInstr.mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      (∃ p, a = Equiv.Sim.VInstr.mainArgs p) ∧ IntrUnbound q s0.2.2 := by
  obtain ⟨F, fv, a, s0, hT, hfv, -, -, -, ⟨p, hp, -⟩, -, -, -, hIU, -⟩ :=
    Equiv.Ops.MainEntryF4.interpreter_main_entry_F4_runs prog q df hq hba hnd hni hal hv ini hgi hmain hn
  exact ⟨F, fv, a, s0, hT, hfv, ⟨p, hp⟩, hIU⟩

/-! ## The access core: from Vellvm's bad head to `check`'s UB guards -/

open Equiv.Whole.RunHypF3 (inAlloc headAccess EvalTo)
open Equiv.Whole.UBFreeF4Converse (CheckUB checkUB_of_allocEnd checkUB_of_misaligned
  misaligned_of_badAlign_not_L)
open LLVM2Lean.IR (BlockMeta)

theorem toNat_ofInt_neg {off : Int} (h1 : -(2 ^ 64) ≤ off) (h2 : off < 0) :
    (BitVec.ofInt 64 off).toNat = (off + 2 ^ 64).toNat := by
  rw [BitVec.toNat_ofInt]
  have : off % ((2 ^ 64 : Nat) : Int) = off + 2 ^ 64 := by
    show off % 18446744073709551616 = off + 18446744073709551616
    omega
  rw [this]

/-- An address below the block's base wraps to an offset past the block (`Mem.lean:975`). -/
theorem checkUB_of_below {k : BlockMeta} {addr base : Int} {n a : Nat} {acc : Mem.Access}
    (ha : 0 ≤ addr) (hb : addr < base) (hfit : base + k.size ≤ 2 ^ 64) (hn : 0 < n) :
    CheckUB k (BitVec.ofInt 64 (addr - base)) n a acc := by
  refine Or.inr (Or.inr (Or.inl ?_))
  rw [toNat_ofInt_neg (by omega) (by omega)]
  omega

/-- **The access-level core**: an in-range access (`¬ BadRange`) at an LLVM2Lean block of the
logged size, past the logged allocation, or misaligned for LLVM2Lean, or a write to a read-only
block, hits `check`'s UB guards. -/
theorem checkUB_access {k : BlockMeta} {addr base : Int} {n kk : Nat} {acc : Mem.Access}
    {lsize : Nat}
    (hr : 0 ≤ addr ∧ addr + n ≤ 2 ^ 64) (hbase : 0 < base ∧ base + k.size < 2 ^ 63)
    (hn : 0 < n) (hsz : k.size = lsize)
    (h : inAlloc (addr - base) n lsize = false ∨
      (¬ (kk : Int) ∣ addr - base ∨ ¬ kk ∣ k.align) ∨
      (acc = .write ∧ k.readOnly = true)) :
    CheckUB k (BitVec.ofInt 64 (addr - base)) n kk acc := by
  rcases h with h | h | ⟨hw, hro⟩
  · by_cases hlo : addr < base
    · exact checkUB_of_below hr.1 hlo (by omega) hn
    exact checkUB_of_allocEnd (by omega) hsz h
  · by_cases hlo : addr < base
    · exact checkUB_of_below hr.1 hlo (by omega) hn
    exact checkUB_of_misaligned (by omega) h
  · exact Or.inr (Or.inl ⟨hw, Or.inr (Or.inr hro)⟩)

theorem headStore_access {x : VPos} {t t' du du' : dtyp} {kk : N} {e e' : exp dtyp}
    (h1 : Equiv.Whole.GlueF4.headStore x = some (t', du', e'))
    (h2 : headAccess x = some (t, kk, du, e)) : du' = du ∧ e' = e := by
  unfold Equiv.Whole.GlueF4.headStore at h1
  unfold headAccess at h2
  split at h1
  · rename_i heq; rw [heq] at h2; simp at h1 h2; exact ⟨h1.2.1.symm.trans h2.2.2.1, h1.2.2.symm.trans h2.2.2.2⟩
  · cases h1

/-- **The accessed `V`-side fact** at the head of `x`, for the log entry `le` of `aid`: every
head `load`/`store` and every accessed operand of a head memory intrinsic through a pointer to `aid`
stays inside Vellvm's logged allocation. `LogExactAcc` asks it only where LLVM2Lean's block size
is not exactly the logged one (the ghost set of `allocendvec-refine`). -/
def InAllocAt (q : mcfg dtyp) (F : FTab) (x : VPos) (aid : N) (le : Equiv.Whole.RunHypF3.LogE) :
    Prop :=
  (∀ (t : dtyp) (kk : N) (du : dtyp) (e : exp dtyp) (v : dvalue) (addr : Z),
    headAccess x = some (t, kk, du, e) → EvalTo F (some du) e x.st v → ptrOf v = some (addr, aid) →
    inAlloc (addr.toInt - le.base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat le.size.toNat = true) ∧
  (∀ (i : LLVM2Lean.IR.Intrinsic) (args : List (dtyp × exp dtyp)) (a : dtyp × exp dtyp) (w : Bool)
      (tl : dtyp) (el : exp dtyp) (lv : dvalue) (lb : dvalue_base) (v : dvalue) (addr : Z),
    Equiv.Whole.GlueF4.headMemIntr x = some (i, args) →
    (a, w) ∈ Equiv.Whole.GlueF4.intrAccesses i args → args[2]? = some (tl, el) →
    EvalTo F (some tl) el x.st lv →
    dvalue_to_dvalue_base lv = Vellvm.Semantics.EOU.raise_ret lb →
    0 < (dvalue_base_int_unsigned lb).toInt →
    EvalTo F (some a.1) a.2 x.st v → ptrOf v = some (addr, aid) →
    inAlloc (addr.toInt - le.base.toInt) (dvalue_base_int_unsigned lb).toInt.toNat
      le.size.toNat = true)

/-- **What the access cores read from `LogExact`** (the invariant-generic form of the converse):
`LogExact` with the size clause `=` relaxed to `= ∨ InAllocAt`. `LogExact` gives it
(`logExactAcc_of_logExact`); `UBFreeF4Converse4E` derives it from `LogExactE`. -/
def LogExactAcc (q : mcfg dtyp) (F : FTab) (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  ∀ aid le, logG q x aid = some le →
    ∃ b k, μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      (k.size = le.size.toNat ∨ InAllocAt q F x aid le) ∧
      ((∀ al ∈ [1, 2, 4, 8], al ∣ k.align → al ∣ le.align.toNat) ∨ AlignLCand q x aid le k.align)

theorem logExactAcc_of_logExact {q : mcfg dtyp} {F : FTab} {μ : MemMap} {x : VPos} {mem : Mem}
    (h : LogExact q μ x mem) : LogExactAcc q F μ x mem := by
  intro aid le hl
  obtain ⟨b, k, h1, h2, h3, h4⟩ := h aid le hl
  exact ⟨b, k, h1, h2, .inl h3, h4⟩

/-- **The head-level core** (load/store kinds of `BadUB4`): at a head access through Vellvm's
pointer `(addr, [aid])`, mapped to LLVM2Lean's block `b` (`blockOf`), the three load/store kinds of
`BadUB4` hit `check`'s UB guards at the related offset, given `LogExact`/`ConstExact` and the
range (`¬ BadRange`, D-0045). -/
theorem checkUB_headG {q : mcfg dtyp} {F : FTab} {x : VPos} {μ : MemMap} {mem : Mem}
    {t du : dtyp} {kk : N} {e : exp dtyp} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId}
    {base : Z} {k : BlockMeta} {acc : Mem.Access}
    (hh : headAccess x = some (t, kk, du, e))
    (hv : EvalTo F (some du) e x.st (Equiv.Ops.vptr (addr, some [aid])))
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hLE : LogExactAcc q F μ x mem) (hCE : ConstExact q μ x mem)
    (hkk : kk.toNat ∈ [1, 2, 4, 8])
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    (hw : ∀ t' du' e', Equiv.Whole.GlueF4.headStore x = some (t', du', e') → acc = .write)
    (hnR : ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q x))
    (hbad : Equiv.Whole.RunHypF3.BadAllocEnd F (withLogG q x) ∨
      (Equiv.Whole.RunHypF3.BadAlign F (withLogG q x) ∧ ¬ BadAlignL q F x) ∨
      Equiv.Whole.GlueF4.BadConstWrite q F x) :
    CheckUB k (BitVec.ofInt 64 (addr.toInt - base.toInt))
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat kk.toNat acc := by
  have hp : ptrOf (Equiv.Ops.vptr (addr, some [aid])) = some (addr, aid) := by
    simp [ptrOf, Equiv.Bridge.VPtr.aid?]
  have hr : 0 ≤ addr.toInt ∧
      addr.toInt + ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat : Int) ≤ 2 ^ 64 := by
    exact Classical.byContradiction fun hc => hnR ⟨t, kk, du, e, _, addr, aid, hh, hv, hp, hc⟩
  -- a log entry of `aid` is LLVM2Lean's block `b` at `base`
  have hlogk : ∀ le, logG q x aid = some le → base = le.base ∧
      (k.size = le.size.toNat ∨ InAllocAt q F x aid le) ∧
      ((∀ al ∈ [1, 2, 4, 8], al ∣ k.align → al ∣ le.align.toNat) ∨
        AlignLCand q x aid le k.align) := by
    intro le hl
    obtain ⟨b', k', hι', hk', hsz, hal⟩ := hLE aid le hl
    rw [hι] at hι'; cases hι'
    rw [hk] at hk'; cases hk'
    exact ⟨rfl, hsz, hal⟩
  rcases hbad with ⟨t', kk', du', e', v', addr', aid', le, hh', hv', hp', hl, hin⟩ |
    ⟨⟨t', kk', du', e', v', addr', aid', le, hh', hv', hp', hl, hal⟩, hnL⟩ |
    ⟨t', du', e', v', gv, addr', gaddr, aid', g, hs, hv', hp', hgm, hg, hgl, hgp⟩
  · change headAccess x = _ at hh'
    rw [hh] at hh'; simp only [Option.some.injEq, Prod.mk.injEq] at hh'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hh'
    obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hv hv'
    rw [hp] at hp'; simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    obtain ⟨rfl, hsz, -⟩ := hlogk le hl
    rcases hsz with hsz | hA
    · exact checkUB_access hr hbase hn hsz (.inl hin)
    · rw [hA.1 t kk du e _ addr hh hv hp] at hin; cases hin
  · change headAccess x = _ at hh'
    rw [hh] at hh'; simp only [Option.some.injEq, Prod.mk.injEq] at hh'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hh'
    obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hv hv'
    rw [hp] at hp'; simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    obtain ⟨rfl, -, hla⟩ := hlogk le hl
    refine checkUB_access (lsize := k.size) hr hbase hn rfl (.inr (.inl ?_))
    rcases hla with hla | hla
    · by_cases ho : (kk.toNat : Int) ∣ addr.toInt - le.base.toInt
      · exact .inr fun hk => hal ⟨hla _ hkk hk, ho⟩
      · exact .inl ho
    · exact misaligned_of_badAlign_not_L hh hv hp hl hal hnL (.inr hla)
  · obtain ⟨rfl, rfl⟩ := headStore_access hs hh
    obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hv hv'
    rw [hp] at hp'; simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    obtain ⟨b', r, k', hι', hk', hkind⟩ := hCE g gv gaddr aid hgm hg hgl hgp
    rw [hι] at hι'; cases hι'
    rw [hk] at hk'; cases hk'
    refine checkUB_access hr hbase hn rfl (.inr (.inr ⟨hw _ _ _ hs, ?_⟩))
    simp [BlockMeta.readOnly, hkind]

theorem checkUB_head {q : mcfg dtyp} {F : FTab} {x : VPos} {μ : MemMap} {mem : Mem}
    {t du : dtyp} {kk : N} {e : exp dtyp} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId}
    {base : Z} {k : BlockMeta} {acc : Mem.Access}
    (hh : headAccess x = some (t, kk, du, e))
    (hv : EvalTo F (some du) e x.st (Equiv.Ops.vptr (addr, some [aid])))
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hLE : LogExact q μ x mem) (hCE : ConstExact q μ x mem)
    (hkk : kk.toNat ∈ [1, 2, 4, 8])
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    (hw : ∀ t' du' e', Equiv.Whole.GlueF4.headStore x = some (t', du', e') → acc = .write)
    (hnR : ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q x))
    (hbad : Equiv.Whole.RunHypF3.BadAllocEnd F (withLogG q x) ∨
      (Equiv.Whole.RunHypF3.BadAlign F (withLogG q x) ∧ ¬ BadAlignL q F x) ∨
      Equiv.Whole.GlueF4.BadConstWrite q F x) :
    CheckUB k (BitVec.ofInt 64 (addr.toInt - base.toInt))
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat kk.toNat acc :=
  checkUB_headG hh hv hι hk hbase (logExactAcc_of_logExact hLE) hCE hkk hn hw hnR hbad

theorem headAccess_of_headStore {x : VPos} {t du : dtyp} {e : exp dtyp}
    (h : Equiv.Whole.GlueF4.headStore x = some (t, du, e)) :
    ∃ kk, headAccess x = some (t, kk, du, e) := by
  unfold Equiv.Whole.GlueF4.headStore at h
  unfold headAccess
  split at h
  · rename_i heq; simp only [heq, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨_, rfl, rfl, rfl, rfl⟩
  · cases h

/-- The pointer of a load/store kind of `BadUB4` at the head. -/
theorem bad_ptr {q : mcfg dtyp} {F : FTab} {x : VPos} {t du : dtyp} {kk : N} {e : exp dtyp}
    (hh : headAccess x = some (t, kk, du, e))
    (hbad : Equiv.Whole.RunHypF3.BadAllocEnd F (withLogG q x) ∨
      (Equiv.Whole.RunHypF3.BadAlign F (withLogG q x) ∧ ¬ BadAlignL q F x) ∨
      Equiv.Whole.GlueF4.BadConstWrite q F x) :
    ∃ v addr aid, EvalTo F (some du) e x.st v ∧ ptrOf v = some (addr, aid) := by
  rcases hbad with ⟨t', kk', du', e', v, addr, aid, -, hh', hv, hp, -⟩ |
    ⟨⟨t', kk', du', e', v, addr, aid, -, hh', hv, hp, -⟩, -⟩ |
    ⟨t', du', e', v, -, addr, -, aid, -, hs, hv, hp, -⟩
  · change headAccess x = _ at hh'
    rw [hh] at hh'; simp only [Option.some.injEq, Prod.mk.injEq] at hh'
    obtain ⟨-, -, rfl, rfl⟩ := hh'
    exact ⟨v, addr, aid, hv, hp⟩
  · change headAccess x = _ at hh'
    rw [hh] at hh'; simp only [Option.some.injEq, Prod.mk.injEq] at hh'
    obtain ⟨-, -, rfl, rfl⟩ := hh'
    exact ⟨v, addr, aid, hv, hp⟩
  · obtain ⟨rfl, rfl⟩ := headStore_access hs hh
    exact ⟨v, addr, aid, hv, hp⟩

/-- `MidBlockF4` is monotone in its invariant (the invariant is one conjunct, read at the block's
`ρ` and memory). -/
theorem _root_.Equiv.Whole.RelF4.MidBlockF4.mono_inv {q : mcfg dtyp} {μ : MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : FVM.Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {I J : LLVM2Lean.IR.Env → Mem → Prop} {x? : Option VPos}
    (h : MidBlockF4 q μ F m o genv w d dead cv cl I x?) (hIJ : ∀ ρ mem, I ρ mem → J ρ mem) :
    MidBlockF4 q μ F m o genv w d dead cv cl J x? := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, hinv, h16, h17, h18, h19, h20, h21, h22⟩ := h
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, hIJ _ _ hinv, h16, h17, h18, h19, h20, h21, h22⟩

section Access
open Equiv.Sim.MemIntrSiteNull (PtrL)
open Equiv.Whole.RelF4 (instRel_mask filterMap_mask_sublist evalTo_atom4 atomD4_of_opdRel_ptr
  atomD3_of_atomD4_memTy globalOpd_walk4 atomVal4_of_not_global)
open LLVM2Lean.IR (Who Inst)

/-- **The converse for `load`/`store`** (layer 2, the first three kinds of `BadUB4`): under
`blk_walk4`'s hypotheses, a head access past Vellvm's allocation (`BadAllocEnd`), misaligned
outside `BadAlignL`, or a store to a `constant` global, in range (`¬ BadRange`, D-0045), makes
LLVM2Lean's rest of the segment end in UB with no events. -/
theorem converse4_accessG (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (_hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (_hS : SegAt F cv x)
    (_hG : GlobalsInv μ q genv cl.s0) (_hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (_hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExactAcc q F μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x))
    (hbad : Equiv.Whole.RunHypF3.BadAllocEnd F (withLogG q x) ∨
      (Equiv.Whole.RunHypF3.BadAlign F (withLogG q x) ∧ ¬ BadAlignL q F x) ∨
      Equiv.Whole.GlueF4.BadConstWrite q F x)
    (hnR : ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q x)) :
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s') := by
  letI : Who := Who.main
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  obtain ⟨t, kk, du, e, hh⟩ : ∃ t kk du e, headAccess x = some (t, kk, du, e) := by
    rcases hbad with ⟨t, kk, du, e, -, -, -, -, hh, -⟩ | ⟨⟨t, kk, du, e, -, -, -, -, hh, -⟩, -⟩ |
      ⟨t, du, e, -, -, -, -, -, -, hs, -⟩
    · exact ⟨t, kk, du, e, hh⟩
    · exact ⟨t, kk, du, e, hh⟩
    · obtain ⟨kk, hh⟩ := headAccess_of_headStore hs; exact ⟨t, kk, du, e, hh⟩
  obtain ⟨v, addr, aid, hv, hp⟩ := bad_ptr hh hbad
  rcases rest with _ | ⟨⟨⟨id, ins⟩, md⟩, c⟩
  · simp [headAccess, hcx] at hh
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1.1; rwa [hst] at this
  have hF := WalkSideF4.instrOk_walk4 hD hH hvb hcodeV
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hxa := WalkSideF4.argvFree_walk4 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hgo := globalOpd_walk4 hC hD hH hvb hcodeV
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro dt anns h; subst h
    cases id with
    | IId _ =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      exact Equiv.Corr.count_none_of_allocaAnnD hF.2
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
  have hIm := instRel_mask hnm hcnt hI
  have hbase_of : ∀ {addr0 : Z} {aid0 : N} {b0 : LLVM2Lean.IR.BlockId} {base : Z},
      μ.ι.blockOf aid0 = some (b0, base) →
      Equiv.Sim.InstrF4Mem.LivePtrB μ s.mem (addr0, some [aid0]) →
      ∃ k, s.mem.meta? b0 = some k ∧ b0 ≠ 0 ∧ 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63 := by
    intro addr0 aid0 b0 base hι hlive
    obtain ⟨k, hk, -⟩ := hlive.meta hι
    exact ⟨k, hk, hMF.inv.rel.inj.1 _ _ _ hι, hMF.vab.base _ _ _ _ hι hk⟩
  cases hIm with
  | op _ => simp [headAccess, hcx] at hh
  | call _ => simp [headAccess, hcx] at hh
  | alloca _ _ _ _ => simp [headAccess, hcx] at hh
  | @load x' dt e' anns md' tL pL aL ht hann hO hal hmd =>
    have hh0 := hh
    simp only [headAccess, hcx, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hh
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    obtain ⟨⟨⟨hd, -⟩, hat⟩, hacc⟩ := hF'
    obtain ⟨hwo, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
    have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
        (isp.map Inst.resultTy).toArray) pL (.ptr 0) = .ok () :=
      hwo _ (by simp [LLVM2Lean.IR.Inst.opdTys]; rfl)
    have hsz : tL.sized = true := by
      simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
      exact hsh.1.1
    obtain ⟨hlay, hstor⟩ := Equiv.Sim.InstrF3.layEq_of ht hd hsz
    obtain ⟨hacc', ha0⟩ := Equiv.Sim.InstrF3.accAlign_eqS (dt := dt) hacc hal
    have hao : LLVM2Lean.IR.alignOr tL aL = aL := by simp [LLVM2Lean.IR.alignOr, ha0]
    obtain ⟨a, wp, hav, hpe, hcase, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
      (atomD4_of_opdRel_ptr hO hat) hL4
      (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
        simpa [Equiv.Corr.instrMentionsD] using hxa y hy))
      hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
    have hva : EvalTo F (some (.DTYPE_Base .DTYPE_Pointer)) e' x.st a :=
      evalTo_atom4 (by rw [hst, hFV.2.1]; exact hav)
    obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hv hva
    rcases hcase with ⟨rfl, rfl⟩ | ⟨addr0, rfl, rfl⟩ | ⟨addr0, aid0, b0, base, rfl, hι, rfl, hlive⟩
    · simp [ptrOf] at hp
    · simp [ptrOf, Equiv.Bridge.VPtr.aid?] at hp
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨k, hk, hb0, hbase⟩ := hbase_of hι hlive
    have hCU := checkUB_headG (acc := .read) hh0 hv hι hk hbase hinv.2.1 hinv.2.2.1
      (Equiv.Whole.RelF3Excused.accAlign_mem hacc)
      (Equiv.Whole.RelF3Excused.memTyD_storeSize_pos hd)
      (fun _ _ _ hs => by simp [Equiv.Whole.GlueF4.headStore, hcx] at hs) hnR hbad
    have hCU' : CheckUB k (Equiv.Ops.blockPtr b0 addr0 base).off tL.storeSize
        (LLVM2Lean.IR.alignOr tL aL) .read := by
      rw [hao, ← hacc', ← hlay.1]; exact hCU
    have hnS : tL.storeSize ≠ 0 := by
      rw [← hlay.1]; exact Nat.pos_iff_ne_zero.1 (Equiv.Whole.RelF3Excused.memTyD_storeSize_pos hd)
    obtain ⟨why, hu⟩ := Equiv.Whole.UBFreeF4Converse.loadU_ub hstor hb0 hk hnS
      (Equiv.Whole.UBFreeF4Converse.hm_of_nil _ _ _) hCU'
    refine ⟨why, s, fun X => ?_⟩
    rw [hrunL X]
    exact Equiv.Sim.InstrF4Mem.blockStep_load4_err {} m _ cl.f cl.fn lb b.term ρ isr' tL pL aL _ o s
      hA hpe _ hu
  | @store n dt v' e' anns md' tL vo pL aL ht hann hvo hO hal =>
    have hh0 := hh
    simp only [headAccess, hcx, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hh
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    obtain ⟨⟨⟨⟨hd, hav4⟩, -⟩, hat⟩, hacc⟩ := hF'
    have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
    have hsh := hwf.2
    simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    have hcv : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
        (isp.map Inst.resultTy).toArray) vo tL = .ok () :=
      hwf.1 (vo, tL) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
        (isp.map Inst.resultTy).toArray) pL (.ptr 0) = .ok () :=
      hwf.1 (pL, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hav3 := atomD3_of_atomD4_memTy hvo hd hav4
    have hav2 := Equiv.Sim.InstrF3.atomD2_of_opdRel3 hvo hd hav3
    obtain ⟨dv, wL, -, hwv, hvr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE hvo hav2
      (Equiv.Sim.InstrF3.memTyD_tyD2 _ hd) ht hcv
    have hsz : tL.sized = true := hsh.1
    obtain ⟨hlay, hstor⟩ := Equiv.Sim.InstrF3.layEq_of ht hd hsz
    obtain ⟨hacc', ha0⟩ := Equiv.Sim.InstrF3.accAlign_eqS (dt := dt) hacc hal
    have hao : LLVM2Lean.IR.alignOr tL aL = aL := by simp [LLVM2Lean.IR.alignOr, ha0]
    have hadm : tL.admits wL = true := by
      obtain ⟨t', ht', hw'⟩ := hvr.hasTy
      obtain rfl := ht.unique ht'
      exact LLVM2Lean.IR.Sound.admits_of_hasTy tL wL hw'
    obtain ⟨a, wp, hav, hpe, hcase, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
      (atomD4_of_opdRel_ptr hO hat) hL4
      (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
        have := hxa y hy
        simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
        exact this.2))
      hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
    have hva : EvalTo F (some (.DTYPE_Base .DTYPE_Pointer)) e' x.st a :=
      evalTo_atom4 (by rw [hst, hFV.2.1]; exact hav)
    obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hv hva
    rcases hcase with ⟨rfl, rfl⟩ | ⟨addr0, rfl, rfl⟩ | ⟨addr0, aid0, b0, base, rfl, hι, rfl, hlive⟩
    · simp [ptrOf] at hp
    · simp [ptrOf, Equiv.Bridge.VPtr.aid?] at hp
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨k, hk, hb0, hbase⟩ := hbase_of hι hlive
    have hCU := checkUB_headG (acc := .write) hh0 hv hι hk hbase hinv.2.1 hinv.2.2.1
      (Equiv.Whole.RelF3Excused.accAlign_mem hacc)
      (Equiv.Whole.RelF3Excused.memTyD_storeSize_pos hd)
      (fun _ _ _ _ => rfl) hnR hbad
    have hCU' : CheckUB k (Equiv.Ops.blockPtr b0 addr0 base).off tL.storeSize
        (LLVM2Lean.IR.alignOr tL aL) .write := by
      rw [hao, ← hacc', ← hlay.1]; exact hCU
    have hnS : tL.storeSize ≠ 0 := by
      rw [← hlay.1]; exact Nat.pos_iff_ne_zero.1 (Equiv.Whole.RelF3Excused.memTyD_storeSize_pos hd)
    obtain ⟨why, hu⟩ := Equiv.Whole.UBFreeF4Converse.store_ub hstor hadm hb0 hk hnS
      (Equiv.Whole.UBFreeF4Converse.hm_of_nil _ _ _) hCU'
    refine ⟨why, s, fun X => ?_⟩
    rw [hrunL X]
    exact Equiv.Sim.InstrF4Mem.blockStep_store4_err {} m _ cl.f cl.fn lb b.term ρ isr' tL vo pL aL _ wL
      o s hA hwv hpe (Or.inr (Or.inl ⟨_, rfl⟩)) _ hu

/-- **The converse for `load`/`store`** (layer 2, the first three kinds of `BadUB4`): under
`blk_walk4`'s hypotheses, a head access past Vellvm's allocation (`BadAllocEnd`), misaligned
outside `BadAlignL`, or a store to a `constant` global, in range (`¬ BadRange`, D-0045), makes
LLVM2Lean's rest of the segment end in UB with no events. -/
theorem converse4_access (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (_hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (_hS : SegAt F cv x)
    (_hG : GlobalsInv μ q genv cl.s0) (_hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (_hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExact q μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x))
    (hbad : Equiv.Whole.RunHypF3.BadAllocEnd F (withLogG q x) ∨
      (Equiv.Whole.RunHypF3.BadAlign F (withLogG q x) ∧ ¬ BadAlignL q F x) ∨
      Equiv.Whole.GlueF4.BadConstWrite q F x)
    (hnR : ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q x)) :
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s') :=
  converse4_accessG q ws m F genv o hC hD _hL hH _hS _hG _hGLog _hLib
    (hM.mono_inv fun _ _ h => ⟨h.1, logExactAcc_of_logExact h.2.1, h.2.2⟩) hbad hnR

/-- **The converse for `free`** (layer 2, `BadFree`): under `blk_walk4`'s hypotheses, a head
`free(%y)` of a non-null pointer that is not a live heap start of its own allocation makes
LLVM2Lean's rest of the segment end in UB with no events. The argument is a `malloc` root
(`FreeRootF4.freeArg_root_of_inF4D`), so the roots invariant makes it the start of a `malloc` block
`b` (`HeapRoots.RootVal`). `b` is not `.dead` (`HeapNotDead`); if it were `.alive`, `HeapRel.toV`
(with `HeapAlivePos` and `SizeBound`) would make `addr` Vellvm's live heap start of `aid`, which
`BadFree` rules out. So `b` is `.freed`, and `Mem.free` gives "double free" (`Mem.lean:1666`). -/
theorem converse4_freeG (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (_hS : SegAt F cv x)
    (_hG : GlobalsInv μ q genv cl.s0) (_hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (_hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExactAcc q F μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x))
    (hbad : Equiv.Whole.GlueF4.BadFree F x) :
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s') := by
  letI : Who := Who.main
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  obtain ⟨t, e, v, addr, hh, hv, ⟨a, rfl, rfl⟩, hnz, hnl⟩ := hbad
  rw [hst] at hv hnl
  rcases rest with _ | ⟨⟨⟨id, ins⟩, md⟩, c⟩
  · simp [Equiv.Whole.GlueF4.headFree, hcx] at hh
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  -- the head is a `free` call
  have hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free") := by
    unfold Equiv.Whole.GlueF4.headFree at hh
    rw [hcx] at hh
    split at hh
    · rename_i heq
      simp only [List.cons.injEq, Prod.mk.injEq] at heq
      obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := heq
      split at hh
      · rename_i hf
        simp only [Equiv.Whole.GlueF4.isFreeExp] at hf
        simp only [Equiv.Whole.GlueF4.libIntr?]
        revert hf
        cases Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp _ with
        | none => simp
        | some n => intro hf; simp only at hf; rw [Equiv.Whole.RelF4.string_eqb_true' hf]
      · cases hh
    · cases hh
  have hokF := (Equiv.Whole.RelF4.heapCallOk_walk4 q d hD hdm hbm him).2 hli
  obtain ⟨y0, hy0, hroot⟩ := Equiv.Sim.FreeRootF4.freeArg_root_of_inF4D hD hdm hbm him hli
  obtain ⟨n0, fname, y, anns, pa, rfl, rfl, -⟩ := Equiv.Sim.FreeSim4.freeCallOk_parts hokF
  simp only [Equiv.Sim.FreeSim4.freeArg?, Option.some.injEq] at hy0
  subst hy0
  have hte : t = DTYPE_Base DTYPE_Pointer ∧ e = EXP_Ident (ID_Local y) := by
    simp only [Equiv.Whole.GlueF4.headFree, hcx] at hh
    split at hh
    · simp only [Option.some.injEq, Prod.mk.injEq] at hh; exact ⟨hh.1.symm, hh.2.symm⟩
    · cases hh
  obtain ⟨rfl, rfl⟩ := hte
  -- the call site's side facts
  have hN0 := WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hNsc : ((sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id).Nodup :=
    hN0.sublist (by rw [List.filterMap_append (l := sc0 ++ _)]; exact List.sublist_append_left _ _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hL4 : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1.1; rwa [hst] at this
  have hnm : ∀ z ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD z
      (INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name fname)))
        [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local y)), pa)] anns []) = false := by
    intro z hz
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hz hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hcnt : ∀ dt anns', INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name fname)))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local y)), pa)] anns [] = INSTR_Alloca dt anns' →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns' = none := by
    intro dt anns' h; cases h
  have hIm := instRel_mask hnm hcnt hI
  obtain ⟨cc, rfl⟩ : ∃ cc, iL = .call cc := by
    cases hI with
    | call => exact ⟨_, rfl⟩
  obtain ⟨hdc, -, hdeclF⟩ := Equiv.Whole.RelF4.heapDecl_walk4 q ws m hC hD hL
  obtain ⟨-, hrepF, -⟩ := Equiv.Sim.HeapEnvF4.heapEnv_of_corr hC hD
  -- the argument's slot and value
  have hIm' := hIm
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, ccc⟩ := cc
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  cases hIm' with
  | call hCc =>
  obtain ⟨fs, hfe0, -, -, -, hA, -⟩ := hCc
  cases hfe0
  simp only at hA
  cases hA with
  | @cons _ _ _ _ a0 _ as _ _ hta hO _ =>
  generalize hav : a0.val = av at hO
  cases hO with
  | const hc => cases hc
  | loc hsc' =>
  rename_i lvl
  obtain ⟨dv, wv, tt, hl, hρ, hΓ, dt, ht, hvr⟩ := hE.2.2 lvl y hsc'
  have hat : a0.ty = .ptr 0 := by generalize a0.ty = u at hta; cases hta; rfl
  have hck := hops (a0.val, a0.ty) (by
    simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys])
  rw [hav, hat] at hck
  simp only [LLVM2Lean.IR.Opd.check, hΓ, FVM.FrontendKit.req] at hck
  have ht0 : tt = .ptr 0 := by
    cases hq : (tt == LLVM2Lean.IR.Ty.ptr 0)
    · simp [hq] at hck
    · exact beq_iff_eq.1 hq
  have hdt := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht ht0
  have hnn : Equiv.Whole.RelF3.valNoprov wv = false :=
    hL4.2 wv (Array.mem_toList_iff.2 (Array.mem_of_getElem? hρ))
  have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local y)) st dv :=
    Equiv.Whole.RelF4.evalTo_atom2
      (by simpa [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] using hl)
  obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hv hev
  obtain ⟨p, q0, hpe, rfl⟩ := Equiv.Whole.RelF4.freeArgPtr_walk4 hvr hdt hnn (by simp)
  cases hpe
  have hidx : (sc0 ++ Equiv.Corr.codeSlots pre).idxOf? (some y) = some lvl :=
    Equiv.Whole.RelF4.idxOf?_of_getElem? hNsc (Equiv.Whole.RelF4.maskSc_getElem? hsc').1
  have hll : Equiv.Whole.RelF4.llF4 (sc0 ++ Equiv.Corr.codeSlots pre) ρ y = some q0 := by
    simp [Equiv.Whole.RelF4.llF4, hidx, hρ]
  have hlv : Equiv.Whole.RelF4.lvF4 (locals st) y = some a := by
    simp [Equiv.Whole.RelF4.lvF4, hl]
  obtain ⟨aid, hpv, hι, hq0, hapos, hHB⟩ := hRt y hroot a q0 hlv hll
  obtain ⟨addr0, pr⟩ := a
  simp only [Prod.mk.injEq, true_and] at hpv
  subst hpv
  have hb0 : q0.blk ≠ 0 := hMF.inv.rel.inj.1 _ _ _ hι
  obtain ⟨⟨k, hk, hkind⟩, hyoung⟩ := hHB
  -- the block is `.freed`
  have hfreed : k.live = .freed := by
    cases hlive : k.live with
    | freed => rfl
    | dead => exact absurd hlive (hMF.inv.heapNotDead _ k .malloc hk hkind)
    | alive =>
      exfalso
      have hkpos : 0 < k.size := hinv.2.2.2.1 _ k .malloc hk hkind hlive
      obtain ⟨aid', r, ps, hι', hlk, pp, hpm, hpa⟩ := hMF.inv.rel.heap.toV _ k .malloc hk hkind hlive hkpos
      obtain rfl := hMF.inv.rel.inj.2 _ _ _ _ _ hι hι'
      rw [hι] at hι'; cases hι'
      have hsz : 0 < μ.size aid := by
        have := hMF.sb aid _ _ k hι hk hlive; omega
      obtain ⟨mb1, hb1⟩ := hMF.inv.rel.bytesL aid _ _ k 0 hι hk hlive hsz
      rw [show ((addr0.toInt + ((0 : Nat) : Int)) : Int) = addr0.toInt by simp,
        Equiv.Bridge.Num.Z_ofInt_toInt] at hb1
      refine hnl ⟨aid, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], ?_, mb1, hb1⟩
      simp [hlk]
  have hnnP : Equiv.Ops.blockPtr q0.blk addr0 addr0 ≠ LLVM2Lean.IR.Ptr.null := by
    intro h'; exact hb0 (congrArg LLVM2Lean.IR.Ptr.blk h')
  obtain ⟨why, hr⟩ := Equiv.Whole.UBFreeF4Converse.free_ub (fam := .malloc) hnnP hk (.inr (.inl hfreed))
  obtain ⟨s', hs'⟩ := Equiv.Sim.FreeErr.freeCall_err4 {} cl.f cl.fn lb o hE hIm hli hw hdc hrepF hokF
    hdeclF hAc.1 rfl hl hι hb0 hyoung ⟨k, hk⟩
    (Equiv.Ops.HeapSite.HeapRootBlk.fam ⟨⟨k, hk, hkind⟩, hyoung⟩)
    -- `blockPtr q0.blk addr0 addr0` starts its block: its offset `addr0 - addr0` is 0.
    (Equiv.Ops.addrOf_blockStart_ne_zero hMF.inv.wf hb0 (by simp)) hr
  refine ⟨why, s', fun X => ?_⟩
  rw [hrunL X]
  exact hs' _ (Equiv.Sim.CodeSim4.declCallOk_declFix m o X) b.term isr'

/-- **The converse for `free`** (layer 2, `BadFree`): under `blk_walk4`'s hypotheses, a head
`free(%y)` of a non-null pointer that is not a live heap start of its own allocation makes
LLVM2Lean's rest of the segment end in UB with no events. The argument is a `malloc` root
(`FreeRootF4.freeArg_root_of_inF4D`), so the roots invariant makes it the start of a `malloc` block
`b` (`HeapRoots.RootVal`). `b` is not `.dead` (`HeapNotDead`); if it were `.alive`, `HeapRel.toV`
(with `HeapAlivePos` and `SizeBound`) would make `addr` Vellvm's live heap start of `aid`, which
`BadFree` rules out. So `b` is `.freed`, and `Mem.free` gives "double free" (`Mem.lean:1666`). -/
theorem converse4_free (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (_hS : SegAt F cv x)
    (_hG : GlobalsInv μ q genv cl.s0) (_hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (_hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExact q μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x))
    (hbad : Equiv.Whole.GlueF4.BadFree F x) :
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s') :=
  converse4_freeG q ws m F genv o hC hD hL hH _hS _hG _hGLog _hLib
    (hM.mono_inv fun _ _ h => ⟨h.1, logExactAcc_of_logExact h.2.1, h.2.2⟩) hbad

/-- **`memcpy`/`memmove` are UB where the destination's write `check` is**, whatever the source
operand (`poison` is UB at `deref`, `Mem.lean:631`, from `memcpy` `:1781` and `memmove` `:1797`). -/
theorem copy_ub_dst (i : LLVM2Lean.IR.Intrinsic) {m : Mem} {d : LLVM2Lean.IR.Ptr}
    {sp : LLVM2Lean.IR.PPtr} {len : Nat} {k : BlockMeta}
    (hsp : PtrL sp) (hlen : len ≠ 0) (hb : d.blk ≠ 0) (hk : m.meta? d.blk = some k)
    (h : CheckUB k d.off len 1 .write) :
    ∃ why, (if i = .memmove then m.memmove (.val d) sp len else m.memcpy (.val d) sp len) =
      .error (.ub why) := by
  rcases hsp with rfl | ⟨s, rfl⟩
  · split
    · exact ⟨"memory access through a poison pointer", by simp [Mem.memmove, hlen, Mem.deref, Mem.bulkRefusal]⟩
    · exact ⟨"memory access through a poison pointer", by simp [Mem.memcpy, hlen, Mem.deref, Mem.bulkRefusal]⟩
  · split
    · exact Equiv.Whole.UBFreeF4Converse.memmove_ub_dst hlen hb hk h
    · exact Equiv.Whole.UBFreeF4Converse.memcpy_ub_dst hlen hb hk h

theorem copy_ub_src (i : LLVM2Lean.IR.Intrinsic) {m : Mem} {dp : LLVM2Lean.IR.PPtr}
    {s : LLVM2Lean.IR.Ptr} {len : Nat} {k : BlockMeta}
    (hdp : PtrL dp) (hlen : len ≠ 0) (hb : s.blk ≠ 0) (hk : m.meta? s.blk = some k)
    (h : CheckUB k s.off len 1 .read) :
    ∃ why, (if i = .memmove then m.memmove dp (.val s) len else m.memcpy dp (.val s) len) =
      .error (.ub why) := by
  obtain ⟨why, hc⟩ := Equiv.Whole.UBFreeF4Converse.check_ub hb hk hlen (.inl rfl) h
  rcases hdp with rfl | ⟨d, rfl⟩
  · split
    · exact ⟨"memory access through a poison pointer", by simp [Mem.memmove, hlen, Mem.deref, Mem.bulkRefusal]⟩
    · exact ⟨"memory access through a poison pointer", by simp [Mem.memcpy, hlen, Mem.deref, Mem.bulkRefusal]⟩
  cases hd : m.check d len 1 .write with
  | error e =>
    obtain ⟨w, rfl⟩ := LLVM2Lean.IR.Mem.check_error_ub hd (.inl rfl) hlen
    split
    · exact ⟨w, by simp [Mem.memmove, hlen, Mem.deref, hd, Bind.bind, Except.bind]⟩
    · exact ⟨w, by simp [Mem.memcpy, hlen, Mem.deref, hd, Bind.bind, Except.bind]⟩
  | ok kd =>
    split
    · exact Equiv.Whole.UBFreeF4Converse.memmove_ub_src hlen hd hb hk h
    · obtain ⟨w, hw⟩ := LLVM2Lean.IR.Mem.copySrc_of_error_ub (kd := kd) (d := d) hc
      exact ⟨w, by simp [Mem.memcpy, hlen, Mem.deref, hd, hw, Bind.bind, Except.bind]⟩

/-- `CheckUB` for a bad memory-intrinsic access (`BadIntrAccess`' last two disjuncts, read with
`LogExact`/`ConstExact`), at alignment `1`. -/
theorem checkUB_intrG {q : mcfg dtyp} {F : FTab} {x : VPos} {μ : MemMap} {mem : Mem} {addr : Z} {aid : N}
    {b : LLVM2Lean.IR.BlockId} {base : Z} {k : BlockMeta} {acc : Mem.Access} {n : Int} {wr : Bool}
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hLE : LogExactAcc q F μ x mem) (hCE : ConstExact q μ x mem)
    (hr : 0 ≤ addr.toInt ∧ addr.toInt + n ≤ 2 ^ 64) (hn : 0 < n)
    (hw : wr = true → acc = .write)
    (hinA : ∀ le, logG q x aid = some le → InAllocAt q F x aid le →
      Equiv.Whole.RunHypF3.inAlloc (addr.toInt - le.base.toInt) n.toNat le.size.toNat = true)
    (h : (∃ le, logG q x aid = some le ∧
       Equiv.Whole.RunHypF3.inAlloc (addr.toInt - le.base.toInt) n.toNat le.size.toNat = false) ∨
     (wr = true ∧ ∃ (g : global dtyp) (gv : dvalue) (gaddr : Z),
       g ∈ q.m_globals ∧ g.g_constant = true ∧ Maps.lookup g.g_ident (globals x.st) = some gv ∧
       ptrOf gv = some (gaddr, aid))) :
    CheckUB k (BitVec.ofInt 64 (addr.toInt - base.toInt)) n.toNat 1 acc := by
  have hr' : 0 ≤ addr.toInt ∧ addr.toInt + (n.toNat : Int) ≤ 2 ^ 64 := by
    rw [Int.toNat_of_nonneg (by omega)]; exact hr
  rcases h with ⟨le, hl, hin⟩ | ⟨hwr, g, gv, gaddr, hgm, hg, hgl, hgp⟩
  · obtain ⟨b', k', hι', hk', hsz, -⟩ := hLE aid le hl
    rw [hι] at hι'; cases hι'
    rw [hk] at hk'; cases hk'
    rcases hsz with hsz | hA
    · exact checkUB_access hr' hbase (by omega) hsz (.inl hin)
    · rw [hinA le hl hA] at hin; cases hin
  · obtain ⟨b', r, k', hι', hk', hkind⟩ := hCE g gv gaddr aid hgm hg hgl hgp
    rw [hι] at hι'; cases hι'
    rw [hk] at hk'; cases hk'
    refine checkUB_access hr' hbase (by omega) rfl (.inr (.inr ⟨hw hwr, ?_⟩))
    simp [BlockMeta.readOnly, hkind]

/-- `CheckUB` for a bad memory-intrinsic access (`BadIntrAccess`' last two disjuncts, read with
`LogExact`/`ConstExact`), at alignment `1`. -/
theorem checkUB_intr {q : mcfg dtyp} {x : VPos} {μ : MemMap} {mem : Mem} {addr : Z} {aid : N}
    {b : LLVM2Lean.IR.BlockId} {base : Z} {k : BlockMeta} {acc : Mem.Access} {n : Int} {wr : Bool}
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k)
    (hbase : 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63)
    (hLE : LogExact q μ x mem) (hCE : ConstExact q μ x mem)
    (hr : 0 ≤ addr.toInt ∧ addr.toInt + n ≤ 2 ^ 64) (hn : 0 < n)
    (hw : wr = true → acc = .write)
    (h : (∃ le, logG q x aid = some le ∧
       Equiv.Whole.RunHypF3.inAlloc (addr.toInt - le.base.toInt) n.toNat le.size.toNat = false) ∨
     (wr = true ∧ ∃ (g : global dtyp) (gv : dvalue) (gaddr : Z),
       g ∈ q.m_globals ∧ g.g_constant = true ∧ Maps.lookup g.g_ident (globals x.st) = some gv ∧
       ptrOf gv = some (gaddr, aid))) :
    CheckUB k (BitVec.ofInt 64 (addr.toInt - base.toInt)) n.toNat 1 acc := by
  have hr' : 0 ≤ addr.toInt ∧ addr.toInt + (n.toNat : Int) ≤ 2 ^ 64 := by
    rw [Int.toNat_of_nonneg (by omega)]; exact hr
  rcases h with ⟨le, hl, hin⟩ | ⟨hwr, g, gv, gaddr, hgm, hg, hgl, hgp⟩
  · obtain ⟨b', k', hι', hk', hsz, -⟩ := hLE aid le hl
    rw [hι] at hι'; cases hι'
    rw [hk] at hk'; cases hk'
    exact checkUB_access hr' hbase (by omega) hsz (.inl hin)
  · obtain ⟨b', r, k', hι', hk', hkind⟩ := hCE g gv gaddr aid hgm hg hgl hgp
    rw [hι] at hι'; cases hι'
    rw [hk] at hk'; cases hk'
    refine checkUB_access hr' hbase (by omega) rfl (.inr (.inr ⟨hw hwr, ?_⟩))
    simp [BlockMeta.readOnly, hkind]

/-- **The converse for memory intrinsics** (layer 2, `BadIntrAccess` outside `BadIntrRange`): under
`blk_walk4`'s hypotheses, a head `memset`/`memcpy`/`memmove` of `n > 0` bytes through an accessed
operand that leaves Vellvm's logged allocation, or writes a `constant` global, makes LLVM2Lean's rest
of the segment end in UB with no events. The call is `memIntrCallOk` (`memIntrCallOk_walk4`), so its
operands are `memIntrCall_parts`'; the accessed operand is an allocation's pointer (`ptrOf`), so
`addr_opd4`'s third case; `LogExact`/`ConstExact` give `CheckUB` at alignment 1, and
`memset_ub`/`copy_ub_dst`/`copy_ub_src` the UB of `Mem.memset`/`memcpy`/`memmove`. -/
theorem converse4_intrG (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (_hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (_hS : SegAt F cv x)
    (_hG : GlobalsInv μ q genv cl.s0) (_hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (_hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExactAcc q F μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x))
    (hbad : Equiv.Whole.GlueF4.BadIntrAccess q F x ∧ ¬ BadIntrRange F x) :
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s') := by
  letI : Who := Who.main
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  obtain ⟨⟨i, args, a, wr, tl, el, lv, lbv, v, addr, aid, hh, hacc, h2, hlv, hlb, hpos', hv, hp,
    hcase⟩, hnR⟩ := hbad
  have hinA : ∀ le, logG q x aid = some le → InAllocAt q F x aid le →
      Equiv.Whole.RunHypF3.inAlloc (addr.toInt - le.base.toInt)
        (dvalue_base_int_unsigned lbv).toInt.toNat le.size.toNat = true :=
    fun _ _ hA => hA.2 i args a wr tl el lv lbv v addr hh hacc h2 hlv hlb hpos' hv hp
  have hr : 0 ≤ addr.toInt ∧ addr.toInt + (dvalue_base_int_unsigned lbv).toInt ≤ 2 ^ 64 :=
    Classical.byContradiction fun hc =>
      hnR ⟨i, args, a, wr, tl, el, lv, lbv, v, addr, aid, hh, hacc, h2, hlv, hlb, hpos', hv, hp, hc⟩
  rcases rest with _ | ⟨⟨⟨id, ins⟩, md⟩, c⟩
  · simp [Equiv.Whole.GlueF4.headMemIntr, hcx] at hh
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  -- the head is a call of a memory intrinsic `sn`
  obtain ⟨sn, hli, hmi⟩ : ∃ sn, Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some sn ∧
      Equiv.Corr.memIntr? sn = some i := by
    unfold Equiv.Whole.GlueF4.headMemIntr at hh
    rw [hcx] at hh
    split at hh
    · rename_i sn args0 anns0 obs0 md0 tl0 heq
      simp only [List.cons.injEq, Prod.mk.injEq] at heq
      obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := heq
      cases hm : Equiv.Corr.memIntr? sn with
      | none => rw [hm] at hh; cases hh
      | some i' =>
        rw [hm] at hh
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
        obtain ⟨rfl, -⟩ := hh
        refine ⟨sn, ?_, hm⟩
        have hl : ∃ f, Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic sn = some f := by
          unfold Equiv.Corr.memIntr? at hm
          split at hm <;> first | (cases hm; done) | exact ⟨_, by assumption⟩
        obtain ⟨f, hf⟩ := hl
        simp [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hf]
    · cases hh
  have hnm0 : sn ≠ string.ofString "malloc" ∧ sn ≠ string.ofString "free" := by
    have hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic sn = some .Intr_memcpy ∨
        Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic sn = some .Intr_memmove ∨
        Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic sn = some .Intr_memset := by
      unfold Equiv.Corr.memIntr? at hmi
      split at hmi <;> first | (cases hmi; done) | simp_all
    have hm : (string% "malloc") = string.ofString "malloc" := by decide +kernel
    have hf : (string% "free") = string.ofString "free" := by decide +kernel
    constructor <;> rintro rfl
    · rw [← hm, Equiv.Ops.heap_names_intrinsic.1] at hn; rcases hn with h | h | h <;> cases h
    · rw [← hf, Equiv.Ops.heap_names_intrinsic.2.1] at hn; rcases hn with h | h | h <;> cases h
  have hok := Equiv.Whole.RelF4.memIntrCallOk_walk4 q d hD hdm hbm him sn hli hnm0
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := WalkSideF3.wf_walk3 hC hH.1 hb hins
  obtain ⟨cc, rfl⟩ : ∃ cc, iL = .call cc := by
    cases hI with
    | call _ => exact ⟨_, rfl⟩
    | _ => simp [Equiv.Corr.memIntrCallOk] at hok
  have hL4 : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1.1; rwa [hst] at this
  have hF := WalkSideF4.instrOk_walk4 hD hH hvb hcodeV
  have hxa := WalkSideF4.argvFree_walk4 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hgo := globalOpd_walk4 hC hD hH hvb hcodeV
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro dt anns h; subst h
    simp [Equiv.Corr.memIntrCallOk] at hok
  have hIm := instRel_mask hnm hcnt hI
  obtain ⟨n0, s0, i', a0, a1, a2, e3, at3, anns, fty, largs, tk, rfl, rfl, hi, he, hcc, hpa, hfa, hra,
    hmd0, hat, htk, hlen, hpar, hret, hsg, hA'⟩ := Equiv.Corr.memIntrCall_parts hIm hok hw
  subst hcc
  -- the head's `(i, args)` are the call's
  have hh' := hh
  simp only [Equiv.Whole.GlueF4.headMemIntr, hcx, hi, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, List.map_cons, List.map_nil] at hh'
  obtain ⟨rfl, rfl⟩ := hh'
  have hck := (Equiv.Sim.Instr.Inst.wf_ok hw).1
  obtain ⟨⟨dt0, e0⟩, pas0⟩ := a0
  obtain ⟨⟨dt1, e1⟩, pas1⟩ := a1
  obtain ⟨⟨dt2, e2⟩, pas2⟩ := a2
  rcases hA' with _ | ⟨-, -, ht0, hO0, hA'⟩
  rename_i la0 largs
  rcases hA' with _ | ⟨-, -, ht1, hO1, hA'⟩
  rename_i la1 largs
  rcases hA' with _ | ⟨-, -, ht2, hO2, hA'⟩
  rename_i la2 largs
  rcases hA' with _ | ⟨-, -, ht3, hO3, hA'⟩
  rename_i la3 largs
  rcases hA' with _ | _
  have hc : ∀ a ∈ [la0, la1, la2, la3], LLVM2Lean.IR.Opd.check m
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) a.val a.ty = .ok () := by
    intro a ha; exact hck (a.val, a.ty) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; simp only [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; rcases ha with rfl | rfl | rfl | rfl <;> simp)
  have hx : Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) e0 ∧
      Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) e1 := by
    have h4 : ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.mentionsD y e0 = false ∧
        Equiv.Corr.mentionsD y e1 = false := by
      intro y hy; have := hxa y hy
      simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_cons, List.any_nil,
        Bool.or_false] at this
      exact ⟨this.2.1, this.2.2.1⟩
    exact ⟨Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => (h4 y hy).1),
      Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => (h4 y hy).2)⟩
  have hg0 : Equiv.Sim.InstrF4Mem.GlobalOpd m e0 := hgo (dt0, e0) (by simp [Equiv.Corr.instrOpdsD])
  have hg1 : Equiv.Sim.InstrF4Mem.GlobalOpd m e1 := hgo (dt1, e1) (by simp [Equiv.Corr.instrOpdsD])
  obtain ⟨wd, hw0, hsg⟩ := hsg
  simp only [List.map_cons, List.map_nil] at hpar
  obtain ⟨vsz, vol, hav3, hev3, hpv3⟩ := Equiv.Sim.MemIntrSim4.volArg hO3 he (locals st) genv ρ o s μ.ι
  have hbase_of : ∀ {addr0 : Z} {aid0 : N} {b0 : LLVM2Lean.IR.BlockId} {base : Z},
      μ.ι.blockOf aid0 = some (b0, base) →
      Equiv.Sim.InstrF4Mem.LivePtrB μ s.mem (addr0, some [aid0]) →
      ∃ k, s.mem.meta? b0 = some k ∧ b0 ≠ 0 ∧ 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63 := by
    intro addr0 aid0 b0 base hι hlive
    obtain ⟨k, hk, -⟩ := hlive.meta hι
    exact ⟨k, hk, hMF.inv.rel.inj.1 _ _ _ hι, hMF.vab.base _ _ _ _ hι hk⟩
  -- the bad operand is an allocation's pointer
  have halloc : ∀ {dd : dvalue_base} {qq : LLVM2Lean.IR.PPtr},
      Equiv.Sim.InstrF4Mem.AddrCase4 μ s.mem (.DVALUE_Base dd) qq → v = .DVALUE_Base dd →
      ∃ b0 base k, μ.ι.blockOf aid = some (b0, base) ∧ qq = .val (Equiv.Ops.blockPtr b0 addr base) ∧
        s.mem.meta? b0 = some k ∧ b0 ≠ 0 ∧ 0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63 := by
    intro dd qq hac hvd
    subst hvd
    rcases hac with ⟨h, -⟩ | ⟨addr0, h, -⟩ | ⟨addr0, aid0, b0, base, h, hι, hq, hlive⟩
    · rw [h] at hp; simp [ptrOf] at hp
    · rw [h] at hp; simp [ptrOf, Equiv.Bridge.VPtr.aid?] at hp
    rw [h] at hp
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨k, hk, hb0, hbase⟩ := hbase_of hι hlive
    exact ⟨b0, base, k, hι, hq, hk, hb0, hbase⟩
  have hcase' := hcase.resolve_left (fun h => h hr)
  have hevA : ∀ {t : dtyp} {e : exp dtyp} {u u' : dvalue},
      Equiv.Sim.LocalsLive4.atomVal4 (locals st) genv (some t) e = some u →
      EvalTo F (some t) e x.st u' → u' = u := by
    intro t e u u' hu hu'
    exact Equiv.Whole.RunHypF3Reach.EvalTo.det hu' (evalTo_atom4 (by rw [hst, hFV.2.1]; exact hu))
  rcases hsg with ⟨rfl, hpp⟩ | ⟨hi', hpp⟩
  · -- memset
    rw [hpp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, hq2, -⟩ := hpar
    obtain rfl := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht0 hq0.symm
    obtain ⟨sz1, rfl, hsz1⟩ := Equiv.Sim.MemIntrSim4.tyRel_int_inv ht1 hq1.symm
    obtain ⟨sz2, rfl, rfl⟩ := Equiv.Sim.MemIntrSim4.tyRel_int_inv ht2 hq2.symm
    obtain rfl : sz1 = 8 := Pos.toNat_inj (hsz1.trans rfl)
    have hc0 := hc la0 (by simp); rw [← hq0] at hc0
    have hc1 := hc la1 (by simp); rw [← hq1] at hc1
    have hc2 := hc la2 (by simp); rw [← hq2] at hc2
    obtain ⟨dd, qq, hav0, hac0, hev0, hpv0⟩ := Equiv.Sim.MemIntrSim4.ptr_arg4 o hE hMF hL4 hGL hO0
      hx.1 hg0 hc0
    obtain ⟨x1, w1, hav1, hev1, hpv1, hx1⟩ := Equiv.Sim.MemIntrSim4.int_arg4 (s := s) o genv hE hO1 hc1
    obtain ⟨x2, w2, hav2, hev2, hpv2, hx2⟩ := Equiv.Sim.MemIntrSim4.int_arg4 (s := s) o genv hE hO2 hc2
    obtain ⟨vv, rfl⟩ : ∃ vv : LLVM2Lean.IR.PVal 8, w1 = .int 8 vv := by
      rcases hx1 with ⟨y, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    -- the accessed operand is the destination, written
    simp only [Equiv.Whole.GlueF4.intrAccesses, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain rfl := hevA hav2 hlv
    obtain rfl := hevA hav0 hv
    cases hlb
    rcases hx2 with ⟨len, rfl, rfl⟩ | ⟨rfl, -⟩
    rotate_left
    · simp [dvalue_base_int_unsigned] at hpos'
    have hnb : (Equiv.Bridge.Int.toBV sz2 len).toNat =
        (dvalue_base_int_unsigned (DVALUE_I sz2 len)).toInt.toNat := by
      change _ = (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat
      rw [Equiv.Bridge.Int.unsigned_toInt]; simp
    obtain ⟨b0, base, k, hι, rfl, hk, hb0, hbase⟩ := halloc hac0 rfl
    have hCU := checkUB_intrG (acc := .write) hι hk hbase hinv.2.1 hinv.2.2.1 hr hpos'
      (fun _ => rfl) hinA hcase'
    rw [← hnb] at hCU
    obtain ⟨why, hu⟩ := Equiv.Whole.UBFreeF4Converse.memset_ub (v := vv) (d := Equiv.Ops.blockPtr b0 addr base)
      (len := (Equiv.Bridge.Int.toBV sz2 len).toNat) (by rw [hnb]; omega) hb0 hk hCU
    have hevs : ∀ p ∈ [la0, la1, la2, la3].zip [LLVM2Lean.IR.Val.ptr (.val (Equiv.Ops.blockPtr b0 addr base)),
        .int 8 vv, .int sz2.toNat (.val (Equiv.Bridge.Int.toBV sz2 len)), .int 1 (.val 0)],
        (p.1.val.eval ρ : LLVM2Lean.IR.M LLVM2Lean.IR.Val).run o s = .ret [] (.ok p.2, s) ∧
          Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
      intro p hp'
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact ⟨hev0, hpv0⟩
      · exact ⟨hev1, hpv1⟩
      · exact ⟨hev2, hpv2⟩
      · exact ⟨hev3, hpv3⟩
    have hx := Equiv.Sim.MemIntrSiteNull.memsetExec_run_ptrL fty sz2.toNat _ _ _ hpp (.val (Equiv.Ops.blockPtr b0 addr base)) (.inr ⟨_, rfl⟩)
      vv (Equiv.Bridge.Int.toBV sz2 len) ({} : LLVM2Lean.IR.SemCfg).fp o s hA
    rw [hu] at hx
    refine ⟨why, s, fun X => ?_⟩
    rw [hrunL X]
    simp only [LLVM2Lean.IR.instsB]
    exact Equiv.Sim.MemIntrSim4.blockStep_intrAt (cfg := {}) hat htk rfl hevs (.error (.ub why)) hx
  · -- memcpy / memmove
    rw [hpp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, hq2, -⟩ := hpar
    obtain rfl := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht0 hq0.symm
    obtain rfl := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht1 hq1.symm
    obtain ⟨sz2, rfl, rfl⟩ := Equiv.Sim.MemIntrSim4.tyRel_int_inv ht2 hq2.symm
    have hc0 := hc la0 (by simp); rw [← hq0] at hc0
    have hc1 := hc la1 (by simp); rw [← hq1] at hc1
    have hc2 := hc la2 (by simp); rw [← hq2] at hc2
    have hacs : Equiv.Whole.GlueF4.intrAccesses i' [(.DTYPE_Base .DTYPE_Pointer, e0),
        (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2), (.DTYPE_Base (.DTYPE_I .xH), e3)] =
        [((.DTYPE_Base .DTYPE_Pointer, e0), true), ((.DTYPE_Base .DTYPE_Pointer, e1), false)] := by
      rcases hi' with rfl | rfl <;> rfl
    obtain ⟨da, qq, hav0, hac0, hev0, hpv0⟩ := Equiv.Sim.MemIntrSim4.ptr_arg4 o hE hMF hL4 hGL hO0
      hx.1 hg0 hc0
    obtain ⟨sa, rr, hav1, hac1, hev1, hpv1⟩ := Equiv.Sim.MemIntrSim4.ptr_arg4 o hE hMF hL4 hGL hO1
      hx.2 hg1 hc1
    obtain ⟨x2, w2, hav2, hev2, hpv2, hx2⟩ := Equiv.Sim.MemIntrSim4.int_arg4 (s := s) o genv hE hO2 hc2
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain rfl := hevA hav2 hlv
    cases hlb
    rcases hx2 with ⟨len, rfl, rfl⟩ | ⟨rfl, -⟩
    rotate_left
    · simp [dvalue_base_int_unsigned] at hpos'
    have hnb : (Equiv.Bridge.Int.toBV sz2 len).toNat =
        (dvalue_base_int_unsigned (DVALUE_I sz2 len)).toInt.toNat := by
      change _ = (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat
      rw [Equiv.Bridge.Int.unsigned_toInt]; simp
    have hn0 : (Equiv.Bridge.Int.toBV sz2 len).toNat ≠ 0 := by rw [hnb]; omega
    have hevs : ∀ p ∈ [la0, la1, la2, la3].zip [LLVM2Lean.IR.Val.ptr qq, .ptr rr,
        .int sz2.toNat (.val (Equiv.Bridge.Int.toBV sz2 len)), .int 1 (.val 0)],
        (p.1.val.eval ρ : LLVM2Lean.IR.M LLVM2Lean.IR.Val).run o s = .ret [] (.ok p.2, s) ∧
          Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
      intro p hp'
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact ⟨hev0, hpv0⟩
      · exact ⟨hev1, hpv1⟩
      · exact ⟨hev2, hpv2⟩
      · exact ⟨hev3, hpv3⟩
    have hx := Equiv.Ops.copyExec_run_pp i' hi' fty sz2.toNat _ _ _ hpp qq rr
      (Equiv.Sim.MemIntrSiteNull.addrCase4_ptrL hac0) (Equiv.Sim.MemIntrSiteNull.addrCase4_ptrL hac1)
      (Equiv.Bridge.Int.toBV sz2 len) ({} : LLVM2Lean.IR.SemCfg).fp o s hA
    have hmem : ∃ why, (if i' = .memmove then s.mem.memmove qq rr (Equiv.Bridge.Int.toBV sz2 len).toNat
        else s.mem.memcpy qq rr (Equiv.Bridge.Int.toBV sz2 len).toNat) = .error (.ub why) := by
      rw [hacs] at hacc
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hacc
      rcases hacc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl := hevA hav0 hv
        obtain ⟨b0, base, k, hι, rfl, hk, hb0, hbase⟩ := halloc hac0 rfl
        have hCU := checkUB_intrG (acc := .write) hι hk hbase hinv.2.1 hinv.2.2.1 hr hpos'
          (fun _ => rfl) hinA hcase'
        rw [← hnb] at hCU
        exact copy_ub_dst i' (d := Equiv.Ops.blockPtr b0 addr base)
          (Equiv.Sim.MemIntrSiteNull.addrCase4_ptrL hac1) hn0 hb0 hk hCU
      · obtain rfl := hevA hav1 hv
        obtain ⟨b0, base, k, hι, rfl, hk, hb0, hbase⟩ := halloc hac1 rfl
        have hCU := checkUB_intrG (acc := .read) hι hk hbase hinv.2.1 hinv.2.2.1 hr hpos'
          (fun h => by cases h) hinA hcase'
        rw [← hnb] at hCU
        exact copy_ub_src i' (s := Equiv.Ops.blockPtr b0 addr base)
          (Equiv.Sim.MemIntrSiteNull.addrCase4_ptrL hac0) hn0 hb0 hk hCU
    obtain ⟨why, hu⟩ := hmem
    rw [hu] at hx
    refine ⟨why, s, fun X => ?_⟩
    rw [hrunL X]
    simp only [LLVM2Lean.IR.instsB]
    exact Equiv.Sim.MemIntrSim4.blockStep_intrAt (cfg := {}) hat htk rfl hevs (.error (.ub why)) hx

/-- **The converse for memory intrinsics** (layer 2, `BadIntrAccess` outside `BadIntrRange`): under
`blk_walk4`'s hypotheses, a head `memset`/`memcpy`/`memmove` of `n > 0` bytes through an accessed
operand that leaves Vellvm's logged allocation, or writes a `constant` global, makes LLVM2Lean's rest
of the segment end in UB with no events. The call is `memIntrCallOk` (`memIntrCallOk_walk4`), so its
operands are `memIntrCall_parts`'; the accessed operand is an allocation's pointer (`ptrOf`), so
`addr_opd4`'s third case; `LogExact`/`ConstExact` give `CheckUB` at alignment 1, and
`memset_ub`/`copy_ub_dst`/`copy_ub_src` the UB of `Mem.memset`/`memcpy`/`memmove`. -/
theorem converse4_intr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (_hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (_hS : SegAt F cv x)
    (_hG : GlobalsInv μ q genv cl.s0) (_hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (_hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExact q μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x))
    (hbad : Equiv.Whole.GlueF4.BadIntrAccess q F x ∧ ¬ BadIntrRange F x) :
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s') :=
  converse4_intrG q ws m F genv o hC hD _hL hH _hS _hG _hGLog _hLib
    (hM.mono_inv fun _ _ h => ⟨h.1, logExactAcc_of_logExact h.2.1, h.2.2⟩) hbad

end Access

/-- **Assembly, all `BadUB4` kinds but `BadPutsByte`.** Dispatches to `converse4_access`,
`converse4_free` and `converse4_intr`. The puts kind is `converse4_puts`, with the `IntrUnbound`
premise; `converse4_stmt` follows. -/
theorem converse4_nonPutsG (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExactAcc q F μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x))
    (hbad : BadUB4 q F x) (hnP : ¬ Equiv.Whole.GlueF4.BadPutsByte F x)
    (hnR : ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q x)) :
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s') := by
  rcases hbad with h | h | h | h | h | h
  · exact converse4_accessG q ws m F genv o hC hD hL hH hS hG hGLog hLib hM (.inl h) hnR
  · exact converse4_accessG q ws m F genv o hC hD hL hH hS hG hGLog hLib hM (.inr (.inl h)) hnR
  · exact converse4_accessG q ws m F genv o hC hD hL hH hS hG hGLog hLib hM (.inr (.inr h)) hnR
  · exact converse4_intrG q ws m F genv o hC hD hL hH hS hG hGLog hLib hM h
  · exact converse4_freeG q ws m F genv o hC hD hL hH hS hG hGLog hLib hM h
  · exact absurd h hnP

/-- **Assembly, all `BadUB4` kinds but `BadPutsByte`.** Dispatches to `converse4_access`,
`converse4_free` and `converse4_intr`. The puts kind is `converse4_puts`, with the `IntrUnbound`
premise; `converse4_stmt` follows. -/
theorem converse4_nonPuts (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExact q μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x))
    (hbad : BadUB4 q F x) (hnP : ¬ Equiv.Whole.GlueF4.BadPutsByte F x)
    (hnR : ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q x)) :
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s') :=
  converse4_nonPutsG q ws m F genv o hC hD hL hH hS hG hGLog hLib
    (hM.mono_inv fun _ _ h => ⟨h.1, logExactAcc_of_logExact h.2.1, h.2.2⟩) hbad hnP hnR

/-- **The converse at a lock-related head** (statement).
Under `blk_walk4`'s hypotheses at `x`, with the two extra invariants at the block's memory,
a `BadUB4` head outside the kept residuals `BadRange` (D-0045, `load`/`store`) and `BadIntrRange`
(D-0045, intrinsics) makes LLVM2Lean's rest of the segment end in UB with no events. `BadAlignL`
is already excluded inside `BadUB4`'s alignment disjunct; `AllocEndVec` is used where `LogExact`
is proved, not here. -/
def converse4_stmt : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc),
    CorrWith ws q m → InF4D q → InF4L m →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem →
    LibTable q F genv →
    MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExact q μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x) →
    BadUB4 q F x → ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q x) → ¬ BadIntrRange F x →
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')

end Equiv.Whole.UBFreeF4Converse4
