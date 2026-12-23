import Equiv.Whole.LibIOPuts
import Equiv.Whole.CallGlue
/-!
# `puts` past its string's object: UB on Vellvm's side

`LibIOPuts.puts_reach` covers a NUL-terminated string. Here the bytes `str` (none zero) are
followed by an `i8` load that is UB (an address outside the object: `Read_byte`/`access_allowed`).
Then Vellvm's `puts_denotation` raises that UB, for any runner with the memory-UB law
(`puts_ub_reach`), so in particular `VRun` does (`CallUbSpec`, `puts_callUbSpec`).
-/
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Numeric Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Interfaces.Pointer
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
namespace Equiv.Whole.LibIOF4.Puts
section
open Equiv.Sim.VInstr

/-- One byte load of `i8_str_index` that is UB: the continuation is never reached. -/
theorem idx_ub {T O : Type} (r : Runner T O) (hU : MemUbLaw r) (a : Z) (pr : Option (List N)) (idx : Z)
    (K : Integers.bit_int 8 → CFGtop T) (s : FusedS) (msg : string)
    (hL : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (Equiv.Ops.vptr (Z.ofInt (a.toInt + idx.toInt), pr)))) s.1 = raiseUB msg) :
    TauTo (r.run (ITree.bind (Vellvm.Semantics.Libraries.i8_str_index (a, pr) idx) K) s) (raiseUB msg) := by
  have hp : ptr_byte_offset (a, pr) idx = Vellvm.Semantics.EOU.raise_ret (Z.ofInt (a.toInt + idx.toInt), pr) := by
    simp only [ptr_byte_offset, Equiv.Bridge.byte_alloc_size]
    show Vellvm.Semantics.EOU.raise_ret _ = _
    congr 2
    apply Z.toInt_inj
    simp [Z.toInt_ofInt, Z.toInt_of_N, Vellvm.Semantics.Interfaces.IPtr.to_Z]
    rfl
  unfold Vellvm.Semantics.Libraries.i8_str_index
  have hz : (Vellvm.Semantics.Interfaces.IPtr.from_Z idx : Vellvm.Semantics.EOU.EOU Z) = Vellvm.Semantics.EOU.raise_ret idx := rfl
  rw [hz]
  simp only [EOU_to_itree, pure_bind]
  rw [hp]
  simp only [pure_bind]
  show TauTo (r.run (ITree.bind (ITree.bind (Vis (memE (Load (DTYPE_Base (DTYPE_I 8))
    (Equiv.Ops.vptr (Z.ofInt (a.toInt + idx.toInt), pr)))) Ret) _) K) s) _
  rw [bind_bind, bind_vis]
  exact hU _ _ s msg hL

/-- The loop past a nonzero prefix `str` whose next load is UB. -/
theorem loop_ub {T O : Type} (r : Runner T O) (hU : MemUbLaw r) (a : Z) (pr : Option (List N))
    (K : List (Integers.bit_int 8) → CFGtop T) (s : FusedS) (msg : string) :
    ∀ (str : List (Integers.bit_int 8)) (c : Integers.bit_int 8) (bytes : List (Integers.bit_int 8)) (off : Z),
      (∀ x ∈ str, Integers.eq 8 x (Integers.zero 8) = false) →
      Integers.eq 8 c (Integers.zero 8) = false →
      Loads s.1 a pr off str →
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
          (Equiv.Ops.vptr (Z.ofInt (a.toInt + (off.toInt + (str.length : Int))), pr)))) s.1 = raiseUB msg →
      TauTo (r.run (ITree.bind (ITree.iter (putsBody (a, pr)) ((c, bytes), off)) K) s) (raiseUB msg)
  | [], c, bytes, off, _, hc, _, hub => by
    rw [iter_step]
    simp only [putsBody, hc]
    show TauTo (r.run (ITree.bind (ITree.bind (ITree.bind (Vellvm.Semantics.Libraries.i8_str_index (a, pr) off)
      (fun nc => Ret (Sum.inl ((nc, c :: bytes), off + 1)))) _) K) s) _
    rw [bind_bind, bind_bind]
    exact idx_ub r hU a pr off _ s msg (by simpa using hub)
  | x :: str, c, bytes, off, hnz, hc, hl, hub => by
    refine (loop_step r a pr c x bytes off K s hc hl.1).trans ?_
    refine loop_ub r hU a pr K s msg str x (c :: bytes) (off + 1)
      (fun y hy => hnz y (List.mem_cons_of_mem _ hy)) (hnz x (List.mem_cons_self ..)) hl.2 ?_
    have e : (off + 1).toInt + (str.length : Int) = off.toInt + ((x :: str).length : Int) := by
      simp [Z.toInt_add']; omega
    rw [e]; exact hub

/-- **Vellvm's `puts` past its string's object.** If the `i8` loads at `a, a+1, …` answer `str`
(no zero byte), keeping the state, and the load at `a + str.length` is UB, `puts` raises it. -/
theorem puts_ub_reach {T O : Type} (r : Runner T O) (hU : MemUbLaw r) (cc : cconv) (dt dt0 : dtyp)
    (a : Z) (pr : Option (List N)) (K : dvalue ⊕ dvalue → CFGtop T) (s : FusedS) (msg : string)
    (str : List (Integers.bit_int 8))
    (hnz : ∀ x ∈ str, Integers.eq 8 x (Integers.zero 8) = false)
    (hl : Loads s.1 a pr 0 str)
    (hub : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (Equiv.Ops.vptr (Z.ofInt (a.toInt + (str.length : Int)), pr)))) s.1 = raiseUB msg) :
    TauTo (r.run (ITree.bind (Vellvm.Semantics.Libraries.puts_denotation cc dt
        [(dt0, DVALUE_Base (DVALUE_Pointer (a, pr)))]) K) s) (raiseUB msg) := by
  rw [puts_tree]
  show TauTo (r.run (ITree.bind (ITree.bind _ (fun x => Ret (Sum.inr x))) K) s) _
  simp only [bind_bind, bind_ret_l]
  cases str with
  | nil => exact idx_ub r hU a pr 0 _ s msg (by simpa using hub)
  | cons x str =>
    refine (idx_run r a pr 0 _ s s.1 x (by simpa using hl.1)).trans ?_
    refine loop_ub r hU a pr _ s msg str x [] 1 (fun y hy => hnz y (List.mem_cons_of_mem _ hy))
      (hnz x (List.mem_cons_self ..)) hl.2 ?_
    have e : (1 : Z).toInt + (str.length : Int) = ((x :: str).length : Int) := by
      simp; omega
    rw [e]; exact hub

/-- **`puts` past its string's object is a call-UB** (`CallUbSpec`, the antecedent of
`CallUbLaw`): the call of `puts` (resolved by `mcfg_ctx F` to `puts_denotation`) on `(a, pr)`
raises the UB of the first load past the nonzero bytes `str`. -/
theorem puts_callUbSpec (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue)
    (hlk : lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none)
    (dt dt0 : dtyp) (cc : cconv) (a : Z) (pr : Option (List N)) (st : FusedS) (msg : string)
    (str : List (Integers.bit_int 8))
    (hnz : ∀ x ∈ str, Integers.eq 8 x (Integers.zero 8) = false)
    (hl : Loads st.1 a pr 0 str)
    (hub : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (Equiv.Ops.vptr (Z.ofInt (a.toInt + (str.length : Int)), pr)))) st.1 = raiseUB msg) :
    CallUbSpec (mcfg_ctx F) (Call dt cc fv [(dt0, DVALUE_Base (DVALUE_Pointer (a, pr)))]) st msg := by
  intro T k
  show TauTo (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F
    (Call dt cc fv [(dt0, DVALUE_Base (DVALUE_Pointer (a, pr)))])) k) st) _
  rw [mcfg_ctx_internal _ _ _ _ _ _ hlk, Equiv.Whole.CallGlue.check_callee_of_lookup hlk hnull, bind_bind]
  refine (TauTo.of_eq (Equiv.Sim.VInstr.VRun_EOU_ret (VRunner (mcfg_ctx F) _) () (fun _ => ITree.bind
    (Vellvm.Semantics.Libraries.puts_denotation cc dt
      [(dt0, DVALUE_Base (DVALUE_Pointer (a, pr)))]) k) st)).trans ?_
  exact puts_ub_reach (VRunner (mcfg_ctx F) _) (memUbLaw_VRunner _ _) cc dt dt0 a pr k st msg str hnz hl hub
end
end Equiv.Whole.LibIOF4.Puts

namespace Equiv.Whole.LibIOF4.Puts
open Equiv.Bridge Equiv.Ops Equiv.Sim.VInstr
/-- **An `i8` load at a byte that is not `aid`'s is UB** (`read_bytes`' first byte,
`runMemE_read_bytes_ub`), through `memM_interp`. -/
theorem load_i8_notOwned_ub (s : VState) (x : Z) (aid : N) (h : NotOwned (memV s) aid x) :
    ∃ msg, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (Equiv.Ops.vptr (x, some [aid])))) s = raiseUB msg := by
  have h1 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 8))).toNat = 1 := by
    decide +kernel
  obtain ⟨e, he⟩ := runMemE_read_bytes_ub s x aid _
    (fun i hi => .inr (by
      have : i = 0 := by rw [h1] at hi; omega
      subst this; simpa [Equiv.Bridge.Num.Z_ofInt_toInt] using h))
    ⟨0, by rw [h1]; omega, by simpa [Equiv.Bridge.Num.Z_ofInt_toInt] using h⟩
  refine ⟨e, Equiv.Sim.InstrF3.memM_interp_ub_of _ _ _ ?_⟩
  rw [load_run, he]; rfl
end Equiv.Whole.LibIOF4.Puts

namespace Equiv.Whole.LibIOF4.Puts
open Equiv.Bridge Equiv.Ops Equiv.Sim.VInstr
/-- **The byte just past `aid`'s object is not `aid`'s** (`MemRel.owned_offset`: an owned byte sits
below `μ.size aid` from the base). -/
theorem notOwned_past (μ : MemMap) (s : VState) (m : LLVM2Lean.IR.Mem) (hmem : MemRel μ s m)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} (hι : μ.ι.blockOf aid = some (b, base))
    (x : Z) (hx : x.toInt - base.toInt = (μ.size aid : Int)) :
    NotOwned (memV s) aid x := by
  obtain ⟨k, hk⟩ := hmem.mapped _ _ _ hι
  rcases hmem.owned_or_not aid x with ho | hno
  · obtain ⟨-, h2, -⟩ := hmem.owned_offset hι hk ho
    omega
  · exact hno

/-- **`puts` reading to the end of its object without a zero is UB on Vellvm's side**: from the
argument `(addr, some [aid])` at offset `addr - base ≥ 0`, the `i8` loads answer the non-zero bytes
`str` up to the object's end (`addr - base + |str| = μ.size aid`), so the next load is UB
(`notOwned_past`, `load_i8_notOwned_ub`) and `puts_callUbSpec` applies. -/
theorem puts_callUbSpec_past (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue)
    (hlk : lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none)
    (dt dt0 : dtyp) (cc : cconv) (μ : MemMap) (m : LLVM2Lean.IR.Mem) (st : FusedS)
    (hmem : MemRel μ st.1 m) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (str : List (Integers.bit_int 8))
    (hnz : ∀ x ∈ str, Integers.eq 8 x (Integers.zero 8) = false)
    (hl : Loads st.1 addr (some [aid]) 0 str)
    (hend : addr.toInt - base.toInt + str.length = (μ.size aid : Int)) :
    ∃ msg, CallUbSpec (mcfg_ctx F) (Call dt cc fv [(dt0, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]) st msg := by
  obtain ⟨msg, hub⟩ := load_i8_notOwned_ub st.1 (Z.ofInt (addr.toInt + (str.length : Int))) aid
    (notOwned_past μ st.1 m hmem hι _ (by rw [Z.toInt_ofInt]; omega))
  exact ⟨msg, puts_callUbSpec F fv hlk hnull dt dt0 cc addr (some [aid]) st msg str hnz hl hub⟩
end Equiv.Whole.LibIOF4.Puts
