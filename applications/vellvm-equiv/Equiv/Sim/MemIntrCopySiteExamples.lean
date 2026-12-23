import Equiv.Sim.MemIntrSite
import Equiv.Ops.MemIntrCopyExamples

/-!
# The memcpy call site on `memcpy.ll`'s own pair, and `hsrc` (rule 6)

For `MemIntrSite.memcpySite_sim3`'s premise
`hsrc`: if the destination block is a stack block, no copied source byte is a pointer fragment.

* `memcpySite_memcpy`: `memcpySite_sim3` applied to `memcpy.ll`'s call as both sides have it
  (Vellvm's lowered `call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 false)` and
  LLVM2Lean's `.call`). Every syntactic premise is discharged on the files. `hsrc` is discharged
  through `hsrc_of_noFrag` from the fragment invariant and the source operand, as the dispatch does.
* `hsrc_memcpy`: on `memcpy.ll`'s memory at the call, replayed through `Mem.alloca`/`store` (two `alloca [4 x i8]` in one frame,
  `store i8 5` at `%s + 2`), the destination `%d` is a stack block and `hsrc` holds, by
  `decide +kernel`. So the premise is satisfiable with a stack destination.
* Mutation `not_hsrc_ptrSrc`: the source holds a stored pointer (`store ptr %d, ptr %s`),
  so `hsrc` fails: the premise is not vacuous. The earlier invariant never reaches this state (no
  `ptr` in memory), so no case is lost.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Ops.MemIntrCopyExamples Equiv.Ops.HeapNotDeadF4Examples
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes

namespace Equiv.Sim.MemIntrCopySiteExamples

/-! ## `hsrc` on memory states -/

/-- `hsrc` for a memory `mem`: if `db` is a stack block, bytes `off .. off + n` of `sb` are not
pointer fragments (the shape of `memcpySite_sim3`'s premise, at `s.mem := mem`). -/
def HSrc (mem : Mem) (db sb : BlockId) (off n : Nat) : Prop :=
  ∀ k, mem.meta? db = some k → k.kind = .stack → ∀ i < n, ∀ q j as,
    mem.byteAt sb (off + i) ≠ .frag q j as

/-- No pointer fragment in bytes `off .. off + n` of `sb`. -/
def noFragB (mem : Mem) (sb : BlockId) (off n : Nat) : Bool :=
  (List.range n).all fun i => match mem.byteAt sb (off + i) with | .frag .. => false | _ => true

theorem hSrc_of_noFragB {mem : Mem} {db sb : BlockId} {off n : Nat}
    (h : noFragB mem sb off n = true) : HSrc mem db sb off n := by
  intro _ _ _ i hi q j as hb
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp [hb] at this

/-- `memcpy.ll` up to its call: `%s`, `%d` (`alloca [4 x i8]`) and `store i8 5` at `%s + 2`. -/
def pre : Except Outcome (Ptr × Ptr × Mem) := do
  let (s, m) ← (Mem.empty.pushFrame).alloca 4 1 false 4096
  let (d, m) ← m.alloca 4 1 false 4096
  let m ← m.store (.int 8) (.val (offs s 2)) (.int 8 (.val 5)) 1
  return (s, d, m)

def memPre : Mem := match pre with | .ok (_, _, m) => m | .error _ => Mem.empty

/-- The run reaches the call with `%s` in block 1 and `%d` in block 2, both at offset 0. -/
def prePtrs : Nat × Nat × Nat × Nat :=
  match pre with | .ok (s, d, _) => (s.blk, s.off.toNat, d.blk, d.off.toNat) | .error _ => (0, 0, 0, 0)

theorem pre_ptrs : prePtrs = (1, 0, 2, 0) := by decide +kernel

/-- The destination `%d` is a stack block. -/
theorem memPre_dst_stack : (memPre.meta? 2).map (·.kind) = some .stack := by decide +kernel

/-- **`hsrc` holds on `memcpy.ll`'s replayed memory at the call** (no frags there, so `hnf` holds
vacuously too), with a stack destination. -/
theorem hsrc_memcpy : HSrc memPre 2 1 0 4 := hSrc_of_noFragB (by decide +kernel)

/-- Mutation: the source holds a pointer (`%s`, `%d` as `alloca ptr`, `store ptr %d, ptr %s`). -/
def prePtr : Except Outcome (Ptr × Ptr × Mem) := do
  let (s, m) ← (Mem.empty.pushFrame).alloca 8 8 false 4096
  let (d, m) ← m.alloca 8 8 false 4096
  let m ← m.store (.ptr 0) (.val s) (.ptr (.val d)) 8
  return (s, d, m)

def memPtr : Mem := match prePtr with | .ok (_, _, m) => m | .error _ => Mem.empty

theorem memPtr_dst_stack : (memPtr.meta? 2).map (·.kind) = some .stack := by decide +kernel

/-- **Mutation: `hsrc` fails** when the source holds a stored pointer and the destination is a stack
block: byte 0 of `%s` is the first fragment of `%d`. -/
theorem not_hsrc_ptrSrc : ¬ HSrc memPtr 2 1 0 8 := by
  intro h
  obtain ⟨k, hk⟩ : ∃ k, memPtr.meta? 2 = some k := by
    cases h' : memPtr.meta? 2 with
    | none => have := memPtr_dst_stack; rw [h'] at this; cases this
    | some k => exact ⟨k, rfl⟩
  have hkind : k.kind = .stack := by
    have := memPtr_dst_stack; rw [hk] at this; simpa using this
  exact h k hk hkind 0 (by decide) ⟨2, 0, []⟩ 0 0 (by decide +kernel)

/-! ## The site on `memcpy.ll`'s pair -/

/-- LLVM2Lean's call instruction in `memcpy.ll` (`main`, block 0, after two allocas, a gep and the
store). -/
def instL : Inst := memcpyM.funcs[0]!.blocks[0]!.insts[4]!
def callL : Call := match instL with | .call c => c | _ => default
/-- Vellvm's lowered call instruction in `memcpy.ll`. -/
def instV := (memcpyV.m_definitions[0]!).df_instrs.blks[0]!.blk_code[4]!
def argsV : List ((dtyp × exp dtyp) × List param_attr) :=
  match instV.1.2 with | INSTR_Call _ a _ _ => a | _ => []

theorem instL_eq :
    instL = .call ⟨.intrinsic .memcpy, callL.fty, callL.args, {}, {}, .none, {}, none⟩ := by rfl
theorem instV_eq : instV = ((.IVoid 1, INSTR_Call (DTYPE_Base .DTYPE_Void,
    .EXP_Ident (.ID_Global (.Name (string% "llvm.memcpy.p0.p0.i64")))) argsV [] []), instV.2) := by
  rfl
theorem memIntrCallOk_instV : Equiv.Corr.memIntrCallOk instV.1 = true := by decide +kernel
theorem hat : callL.args.all (fun a => a.attrs == {}) = true := by decide +kernel
theorem hmd : metadata_range instV.2 = none := by decide +kernel
theorem hpa : argsV.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true := by
  have h := memIntrCallOk_instV
  rw [instV_eq] at h
  exact (Equiv.Corr.memIntrCallOk_parts h).1
theorem hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic
    (string% "llvm.memcpy.p0.p0.i64") = some .Intr_memcpy := by rfl
theorem hfty : callL.fty.params = [.ptr 0, .ptr 0, .int 64, .int 1] ∧ callL.fty.ret = .void := by
  decide +kernel
theorem hlenL : callL.args.length = 4 := by decide +kernel
theorem hlenV : argsV.length = 4 := by decide +kernel

open ITree
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr Equiv.Sim.Call Equiv.Sim.VIntr Equiv.Sim.InstrF3 Equiv.Sim.Instr
open Equiv.Bridge (VState MemMap PtrMap)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`memcpySite_sim3` on `memcpy.ll`'s call**, with `hsrc` discharged by `hsrc_of_noFrag` from
F4's fragment invariant (`hnf`, the body of `InstrF4Mem.NoFrag4`) and the source operand `%s` being
a pointer leaf of a local other than `ex` (`hopd`), as the F4 dispatch supplies them. -/
theorem memcpySite_memcpy [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {o : Orc} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs) (hpad : μ.PadOf gs)
    (da : Z) (daid : N) (db : BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hdvs : argsV.mapM (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (hbulk : cfg.bulkLimit = none) (nb : BitVec 64)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat →
      Equiv.Ops.AccessOk s.mem (Equiv.Ops.blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat →
      Equiv.Ops.AccessOk s.mem (Equiv.Ops.blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((Equiv.Ops.blockPtr sb sa sbase).off.toNat + i) = false)
    (hnf : ∀ b o q j as, s.mem.byteAt b o = .frag q j as →
      (∀ (g : Nat) (pl : Ptr), s.addrs.globals[g]? = some pl → pl.blk ≠ b) ∧
      ∀ x v, Maps.lookup x l = some v → ex ≠ some x → ∀ p, PtrIn p v →
        ∀ addr aid base, p = (addr, some [aid]) → μ.ι.blockOf aid ≠ some (b, base))
    (x : local_id) (v : dvalue) (hx : Maps.lookup x l = some v)
    (hxe : ex ≠ some x) (hxp : PtrIn (sa, some [said]) v)
    (hev : ∀ p ∈ callL.args.zip [.ptr (.val (Equiv.Ops.blockPtr db da dbase)),
        .ptr (.val (Equiv.Ops.blockPtr sb sa sbase)), .int 64 (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.InstrF2.PlainV p.2)
    (hfree : s.accessFree = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [instV] [instL] := by
  rw [instV_eq, instL_eq]
  exact Equiv.Sim.MemIntrSite.memcpySite_sim3 hE hM hL0 hfr gs hpad 1 _ _ argsV [] instV.2 hint hpa
    rfl rfl hmd da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff lsz len vsz vol hlenV
    hdvs callL.fty 64 _ _ _ hfty.1 hfty.2 hbulk callL.args none nb hn hdacc hsacc hnopad
    (Equiv.Sim.MemIntrSite.hsrc_of_noFrag hnf hsι (.inr ⟨x, v, hx, hxe, hxp⟩) db _ _)
    hat (Or.inl rfl) hlenL hev hfree

end Equiv.Sim.MemIntrCopySiteExamples
