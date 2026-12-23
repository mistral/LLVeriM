import Equiv.Whole.LibIOF4
import Equiv.Ops.MemLoadSub
import Equiv.Ops.MemInv
/-!
# `puts` on both sides: the string loop

`LibIOF4` relates `putchar` and gives LLVM2Lean's `puts` from a string read (`L.puts_call`). This
file adds the string loop: Vellvm's `puts_denotation` reads the string byte by byte
(`i8_str_index`, `loop`), and LLVM2Lean's `readCStr` reads it through `loadU (.int 8)`.

`puts_agree` is the combined lemma. Under `MemInv μ`, where LLVM2Lean's `i8` loads from the
string's block pointer answer the bytes `xs` (none zero) and then `0`, at accesses `MemInv` relates:
- Vellvm's `puts` reaches, keeping its state, one `IO_stdout` event of `xs` and a newline, and
  continues with `0`;
- LLVM2Lean's call under a zero environment (`LibOk`) writes the same bytes and returns `1`,
  keeping the memory.
The results differ and are unused (D-0019, `GlueF4.LibStep`).

Each byte is one `load_agree_scalar` (`load_byte`), with the access facts of `MemInv` per byte;
the loop is an induction on the remaining bytes (`loop`).

**Strings this lemma does not cover, and why that is not a mismatch:**
- *No terminator within the object* (a read past the block): LLVM2Lean's `readCStr` is UB (the
  access check fails, or "no NUL terminator"), and Vellvm's byte `Load` is UB as well (out of
  bounds of its allocation). Both sides are UB, so `Agree` holds by UB, with no claim here.
- *A poison or undef byte*: LLVM2Lean's `readCStr` is UB ("C string: a byte is
  poison", CStr.lean:48-51); Vellvm's `i8_str_index` (Libraries.lean:83-89) gets a non-`DVALUE_I 8`
  load result and calls `raise`, a `FailureE`, which `ObsV` reads as `noClaim .vFailure`
  (Obs.lean:331). `Agree` relates no `noClaim`, so this is **not** UB on both sides: it is a
  scope case (Vellvm makes no claim), as for `undef/io/puts_test1.ll`. F4's deciders do not
  exclude it: `puts`' argument is a global (`libArgsOk`), but a global's initialiser may contain
  `poison`/`undef` atoms (`atomX`) and a store may write `poison` into it. So `equiv_F4` excludes
  it from Vellvm's run, not this lemma's premises: the step alternative `GlueF4.PutsPoisonV` (a
  disjunct of `ExcusedV4`, from `GlueF4.BadPutsByte`; `badPutsByte_raise` proves Vellvm's `raise`)
  and the `RunHypF4` clause `GlueF4.PutsDefined`, which refutes it along the run (instance
  putsglobal.ll, mutation putspoison.ll, `Whole/PutsF4Examples.lean`). This lemma covers the
  defined-bytes case only.
-/
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Numeric Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.TopLevel
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
namespace Equiv.Whole.LibIOF4.Puts
section
open Equiv.Sim.VInstr in
theorem idx_run {T O : Type} (r : Runner T O) (a : Z) (pr : Option (List N)) (idx : Z)
    (K : Integers.bit_int 8 → CFGtop T) (s : FusedS) (σ' : _) (b : Integers.bit_int 8)
    (hL : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (Equiv.Ops.vptr (Z.ofInt (a.toInt + idx.toInt), pr)))) s.1 = Ret (σ', DVALUE_Base (DVALUE_I 8 b))) :
    TauTo (r.run (ITree.bind (Vellvm.Semantics.Libraries.i8_str_index (a, pr) idx) K) s)
      (r.run (K b) (σ', s.2)) := by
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
  rw [bind_bind]
  refine (Run_vis_mem r _ _ s σ' _ hL).trans (.of_eq ?_)
  show r.run (ITree.bind (Ret b) K) _ = _
  rw [bind_ret_l]
end

section
open Equiv.Sim.VInstr

/-- The iteration body of Vellvm's `puts_denotation` (Libraries.lean), verbatim. -/
def putsBody (strptr : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    (Integers.bit_int 8 × List (Integers.bit_int 8)) × Z →
      CFGtop (((Integers.bit_int 8 × List (Integers.bit_int 8)) × Z) ⊕ List (Integers.bit_int 8)) :=
  fun (((c, bytes), offset) : (Integers.bit_int 8 × List (Integers.bit_int 8)) × Z) =>
    if Integers.eq 8 c (Integers.zero 8) then
      pure (.inr ((Integers.repr 8 10) :: bytes))
    else do
      let next_char ← Vellvm.Semantics.Libraries.i8_str_index strptr offset
      pure (.inl ((next_char, c :: bytes), offset + 1))

/-- `Loads σ a pr off l`: from offset `off`, Vellvm's memory `σ` answers the i8 loads at
`a + off`, `a + off + 1`, ... with the bytes `l`, and keeps the state. -/
def Loads (σ : state) (a : Z) (pr : Option (List N)) : Z → List (Integers.bit_int 8) → Prop
  | _, [] => True
  | off, x :: l =>
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (Equiv.Ops.vptr (Z.ofInt (a.toInt + off.toInt), pr)))) σ = Ret (σ, DVALUE_Base (DVALUE_I 8 x)) ∧
    Loads σ a pr (off + 1) l

theorem loop_zero {T O : Type} (r : Runner T O) (p : Vellvm.Semantics.Interfaces.Pointer.ptr) (bytes : List (Integers.bit_int 8)) (off : Z)
    (K : List (Integers.bit_int 8) → CFGtop T) (s : FusedS) :
    TauTo (r.run (ITree.bind (ITree.iter (putsBody p) ((Integers.zero 8, bytes), off)) K) s)
      (r.run (K (Integers.repr 8 10 :: bytes)) s) := by
  refine .of_eq ?_
  rw [iter_step]
  have : Integers.eq 8 (Integers.zero 8) (Integers.zero 8) = true := by
    rw [Equiv.Bridge.Int.eq_bits]; simp
  simp only [putsBody, this, ite_true]
  show r.run (ITree.bind (ITree.bind (Ret _) _) K) s = _
  rw [bind_ret_l, iter_k_inr, bind_ret_l]

theorem loop_step {T O : Type} (r : Runner T O) (a : Z) (pr : Option (List N))
    (c x : Integers.bit_int 8) (bytes : List (Integers.bit_int 8)) (off : Z)
    (K : List (Integers.bit_int 8) → CFGtop T) (s : FusedS)
    (hc : Integers.eq 8 c (Integers.zero 8) = false)
    (hL : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (Equiv.Ops.vptr (Z.ofInt (a.toInt + off.toInt), pr)))) s.1 = Ret (s.1, DVALUE_Base (DVALUE_I 8 x))) :
    TauTo (r.run (ITree.bind (ITree.iter (putsBody (a, pr)) ((c, bytes), off)) K) s)
      (r.run (ITree.bind (ITree.iter (putsBody (a, pr)) ((x, c :: bytes), off + 1)) K) s) := by
  rw [iter_step]
  simp only [putsBody, hc]
  show TauTo (r.run (ITree.bind (ITree.bind (ITree.bind (Vellvm.Semantics.Libraries.i8_str_index (a, pr) off)
    (fun nc => Ret (Sum.inl ((nc, c :: bytes), off + 1)))) _) K) s) _
  rw [bind_bind, bind_bind]
  refine (idx_run r a pr off _ s s.1 x hL).trans ?_
  rw [bind_ret_l, iter_k_inl, bind_tau, r.tau]
  exact .tau (.refl _)

theorem loop {T O : Type} (r : Runner T O) (a : Z) (pr : Option (List N))
    (K : List (Integers.bit_int 8) → CFGtop T) (s : FusedS) (str : List (Integers.bit_int 8))
    (hnz : ∀ x ∈ str, Integers.eq 8 x (Integers.zero 8) = false) :
    ∀ (c : Integers.bit_int 8) (bytes : List (Integers.bit_int 8)) (off : Z),
      Integers.eq 8 c (Integers.zero 8) = false →
      Loads s.1 a pr off (str ++ [Integers.zero 8]) →
      TauTo (r.run (ITree.bind (ITree.iter (putsBody (a, pr)) ((c, bytes), off)) K) s)
        (r.run (K (Integers.repr 8 10 :: (str.reverse ++ c :: bytes))) s) := by
  induction str with
  | nil =>
    intro c bytes off hc hl
    refine (loop_step r a pr c _ bytes off K s hc hl.1).trans ?_
    exact loop_zero r _ _ _ K s
  | cons x str ih =>
    intro c bytes off hc hl
    refine (loop_step r a pr c x bytes off K s hc hl.1).trans ?_
    have := ih (fun y hy => hnz y (List.mem_cons_of_mem _ hy)) x (c :: bytes) (off + 1)
      (hnz x (List.mem_cons_self ..)) hl.2
    simpa using this
end

section
open Equiv.Sim.VInstr

theorem rev_tail_rec_eq {X : Type} (l : List X) : Vellvm.Utils.DList.rev_tail_rec l = l.reverse := by
  unfold Vellvm.Utils.DList.rev_tail_rec
  suffices ∀ acc, List.foldl (fun acc x => x :: acc) acc l = l.reverse ++ acc by simp
  induction l with
  | nil => intro; rfl
  | cons y l ih => intro acc; simp [List.foldl, ih]

theorem puts_tree (cc : cconv) (dt dt0 : dtyp) (p : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    Vellvm.Semantics.Libraries.puts_denotation cc dt [(dt0, DVALUE_Base (DVALUE_Pointer p))] =
      Sum.inr <$> (ITree.bind (Vellvm.Semantics.Libraries.i8_str_index p 0) (fun c =>
        ITree.bind (ITree.iter (putsBody p) ((c, []), (1 : Z))) (fun bytes =>
          ITree.bind (io_stdout (Vellvm.Utils.DList.rev_tail_rec bytes)) (fun _ =>
            Ret (DVALUE_Base (DVALUE_I 8 (Integers.zero 8))))))) := by
  rfl

/-- **Vellvm's `puts` on a NUL-terminated string.** If the i8 loads at `a, a+1, …` answer `str`
(no zero byte) and then `0`, keeping the state, `puts` reaches the single `IO_stdout` event of
`str` and a newline (10), and then returns `0`. -/
theorem puts_reach {T O : Type} (r : Runner T O) (cc : cconv) (dt dt0 : dtyp) (a : Z) (pr : Option (List N))
    (K : dvalue ⊕ dvalue → CFGtop T) (s : FusedS) (str : List (Integers.bit_int 8))
    (hnz : ∀ x ∈ str, Integers.eq 8 x (Integers.zero 8) = false)
    (hl : Loads s.1 a pr 0 (str ++ [Integers.zero 8])) :
    TauTo (r.run (ITree.bind (Vellvm.Semantics.Libraries.puts_denotation cc dt
        [(dt0, DVALUE_Base (DVALUE_Pointer (a, pr)))]) K) s)
      (r.run (ITree.bind (io_stdout (str ++ [Integers.repr 8 10])) (fun _ =>
        K (Sum.inr (DVALUE_Base (DVALUE_I 8 (Integers.zero 8)))))) s) := by
  rw [puts_tree]
  show TauTo (r.run (ITree.bind (ITree.bind _ (fun x => Ret (Sum.inr x))) K) s) _
  simp only [bind_bind, bind_ret_l]
  cases str with
  | nil =>
    refine (idx_run r a pr 0 _ s s.1 _ (by simpa using hl.1)).trans ?_
    refine (loop_zero r _ _ _ _ s).trans (.of_eq ?_)
    rw [rev_tail_rec_eq]; rfl
  | cons x str =>
    refine (idx_run r a pr 0 _ s s.1 x (by simpa using hl.1)).trans ?_
    refine (loop r a pr _ s str (fun y hy => hnz y (List.mem_cons_of_mem _ hy)) x [] 1
      (hnz x (List.mem_cons_self ..)) hl.2).trans (.of_eq ?_)
    rw [rev_tail_rec_eq]; simp
end

section
open Equiv.Ops Equiv.Bridge LLVM2Lean.IR in
/-- **One byte of the string, both sides**: where LLVM2Lean's `i8` load at the block pointer
answers a byte `w`, Vellvm's `i8` load of the related pointer answers the same byte and keeps its
state (`load_agree_scalar`). -/
theorem load_byte (μ : MemMap) (s : VState) (m : Mem) (h : MemInv μ s m)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) 1 al (μ.size aid) false)
    (hnopad : μ.pad b (blockPtr b addr base).off.toNat = false)
    (hnf : ∀ p i as, Byte.frag p i as ∉ m.readBytes b (blockPtr b addr base).off.toNat 1)
    (w : BitVec 8) (hL : m.loadU (.int 8) (.val (blockPtr b addr base)) al = .ok (.int 8 (.val w))) :
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s =
      Ret (s, DVALUE_Base (DVALUE_I 8 (Int.ofBV 8 w))) := by
  have h1 : (Ty.int 8).storeSize = 1 := rfl
  have H := load_agree_scalar μ s m h.rel (.DTYPE_I 8) (.int 8) (TyRel.int 8)
    (Or.inl ⟨8, rfl, by decide⟩) rfl (storeSizeAgree_int 8) (by rw [h1]; decide) addr aid b base hι hoff al
    (by rw [h1]; exact hacc)
    (fun i hi => by rw [h1] at hi; have : i = 0 := by omega
                    subst this; simpa using hnopad) (by rw [h1]; exact hnf)
  rw [hL] at H
  rw [memM_interp_eq_runMemE]
  revert H
  generalize runMemE (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = r
  intro H
  cases H with
  | val a _ hv =>
    obtain ⟨σ, v⟩ := a
    obtain ⟨rfl, -, hv⟩ := hv
    generalize hW : (Val.int 8 (.val w) : Val) = W at hv
    cases hv with
    | int _ x =>
      have : w = Int.toBV 8 x := by injection hW with _ h; injection h
      subst this
      rw [Int.ofBV_toBV]; rfl
    | poison _ t ht =>
      simp only [toTy?, Option.some.injEq] at ht
      subst ht
      simp [Val.poisonOf, Val.fill] at hW
      cases eq_of_heq hW

end

section
theorem loads_of (σ : state) (a : Z) (pr : Option (List N)) :
    ∀ (l : List (Integers.bit_int 8)) (off : Z),
      (∀ i (h : i < l.length), Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
          (Equiv.Ops.vptr (Z.ofInt (a.toInt + (off.toInt + i)), pr)))) σ =
            Ret (σ, DVALUE_Base (DVALUE_I 8 l[i]))) →
      Loads σ a pr off l
  | [], _, _ => trivial
  | x :: l, off, h => by
    refine ⟨by have := h 0 (by simp); simpa using this, loads_of σ a pr l (off + 1) fun i hi => ?_⟩
    have := h (i + 1) (by simp; omega)
    have e : (off + 1).toInt = off.toInt + 1 := by simp [Z.toInt_add']
    rw [e]; simpa [Int.add_assoc, Int.add_comm 1] using this
end

section
open Equiv.Ops Equiv.Bridge LLVM2Lean.IR in
theorem blockPtr_add (b : BlockId) (addr base : Z) (i : Nat) :
    blockPtr b (Z.ofInt (addr.toInt + (i : Int))) base = (blockPtr b addr base).add i := by
  simp only [blockPtr, Ptr.add, Z.toInt_ofInt]
  congr 1
  rw [show addr.toInt + (i : Int) - base.toInt = (addr.toInt - base.toInt) + (i : Int) by omega,
    BitVec.ofInt_add]
  congr 1

open Equiv.Ops Equiv.Bridge LLVM2Lean.IR in
/-- **The string, both sides**: where LLVM2Lean's `i8` loads from the block pointer answer the bytes
`xs` (no zero) and then `0`, at accesses `MemInv` covers, Vellvm's loads from the related pointer
answer the same bytes (`Loads`), keeping the state. -/
theorem loads_rel (μ : MemMap) (s : VState) (m : Mem) (h : MemInv μ s m)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (xs : List (BitVec 8))
    (hacc : ∀ i ≤ xs.length,
      (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
      AccessOk m ((blockPtr b addr base).add i) 1 1 (μ.size aid) false ∧
      μ.pad b ((blockPtr b addr base).add i).off.toNat = false ∧
      (∀ p j as, Byte.frag p j as ∉ m.readBytes b ((blockPtr b addr base).add i).off.toNat 1) ∧
      m.loadU (.int 8) (.val ((blockPtr b addr base).add i)) 1 =
        .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8)))) :
    Loads s addr (some [aid]) 0 (xs.map (fun x : BitVec 8 => Int.ofBV 8 x) ++ [Integers.zero 8]) := by
  have hz : (xs.map (fun x : BitVec 8 => Int.ofBV 8 x) ++ [Integers.zero 8]) = (xs ++ [0#8]).map (fun x : BitVec 8 => Int.ofBV 8 x) := by
    simp only [List.map_append, List.map_cons, List.map_nil]
    congr 2
  rw [hz]
  refine loads_of s addr _ _ 0 fun i hi => ?_
  simp only [List.length_map, List.length_append, List.length_singleton] at hi
  obtain ⟨hoff, ha, hp, hf, hl⟩ := hacc i (by omega)
  have e : addr.toInt + ((0 : Z).toInt + (i : Int)) = addr.toInt + (i : Int) := by
    rw [show (0 : Z).toInt = 0 from rfl, Int.zero_add]
  rw [e]
  have hoff' : 0 ≤ (Z.ofInt (addr.toInt + i)).toInt - base.toInt ∧
      (Z.ofInt (addr.toInt + i)).toInt - base.toInt < 2 ^ 64 := by
    rw [Z.toInt_ofInt]; exact hoff
  rw [← blockPtr_add] at ha hp hf hl
  rw [load_byte μ s m h _ aid b base hι hoff' 1 ha hp hf _ hl]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi), Option.getD_some,
    List.getElem_map]
end

section
open LLVM2Lean.IR LLVM2Lean.IR.Own in
/-- **LLVM2Lean's string read from its loads**: where the block of `q` is live, not hidden, and
checked for a one-byte read, is at least `|xs|` bytes long, and the `i8` loads from `q` answer
`xs` (no zero byte) and then `0`, `readCStr` answers `xs` (`readCStr_go_of_loads`). -/
theorem readCStr_of_loads (m : Mem) (q : Ptr) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hl : ∀ i ≤ xs.length,
      m.loadU (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8))))
    (k : _) (hk : m.meta? q.blk = some k) (hh : m.hiddenAt q.blk = false)
    (hck : m.check q 1 1 .read = .ok k) (hkl : k.live ≠ .dead) (hsz : xs.length ≤ k.size) :
    m.readCStr (.val q) none = .ok (cBytes xs) := by
  unfold Mem.readCStr
  simp only [Mem.deref, Bind.bind, Except.bind, hck, hh, hk, Option.map_some, Option.getD_some,
    Option.getD_none, Bool.false_eq_true, ↓reduceIte]
  simp only [show (k.live = .dead) = False from propext ⟨hkl, False.elim⟩, ↓reduceIte]
  rw [readCStr_go_of_loads m q xs hnz (fun i hi => Mem.load_of_loadU (hl i hi)) _ 0 #[] _
    (by omega) (by omega) (by omega)]
  simp
end

section
open LLVM2Lean.IR LLVM2Lean.IR.Own
/-- **The string read past its loads' prefix**: where the `i8` loads from `q` at bytes `i < n`
answer nonzero bytes and the load at byte `n` fails with `e`, the read from byte `i ≤ n` fails with
`e` (`Mem.readCStr.go`, with fuel for `n + 1` loads). -/
theorem readCStr_go_err (m : Mem) (q : Ptr) (n : Nat) (e : Outcome)
    (hl : ∀ i < n, ∃ x : BitVec 8, x ≠ 0#8 ∧
      m.loadU (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val x)))
    (hn : m.loadU (.int 8) (.val (q.add n)) 1 = .error e) :
    ∀ (fuel i : Nat) (acc : Array UInt8) (left : Nat), i ≤ n → n < left → n + 1 ≤ i + fuel →
      Mem.readCStr.go m q left fuel i acc = .error e
  | 0, i, _, _, hi, _, hf => absurd hf (by omega)
  | fuel + 1, i, acc, left, hi, hleft, hf => by
    unfold Mem.readCStr.go
    simp only [show ¬(left ≤ i) from by omega, ↓reduceIte,
      show ({ q with off := q.off + BitVec.ofNat 64 i } : Ptr) = q.add i from rfl]
    rcases Nat.lt_or_ge i n with hlt | hge
    · obtain ⟨x, hx, hlx⟩ := hl i hlt
      have hx' : ¬ (x = 0) := hx
      simp only [hlx, Bind.bind, Except.bind, hx', ↓reduceIte]
      exact readCStr_go_err m q n e hl hn fuel (i + 1) _ left (by omega) hleft (by omega)
    · have he : i = n := by omega
      subst he
      simp only [hn, Bind.bind, Except.bind]

/-- **The string read runs out of its object** (case (iii)): where
the block of `q` is checked for a one-byte read (`hck`, so not null, not freed, not hidden), is not
dead, and every `i8` load from `q` up to the block's end answers a nonzero byte, `readCStr` is UB:
its load at the block's end (offset `k.size`) is out of bounds. `k.size < 2 ^ 64` keeps that offset
from wrapping. -/
theorem readCStr_ub_of_loads (m : Mem) (q : Ptr) (k : BlockMeta)
    (hk : m.meta? q.blk = some k) (hck : m.check q 1 1 .read = .ok k) (hkl : k.live ≠ .dead)
    (hsz : k.size < 2 ^ 64)
    (hl : ∀ i, q.off.toNat + i < k.size → ∃ x : BitVec 8, x ≠ 0#8 ∧
      m.loadU (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val x))) :
    m.readCStr (.val q) none = .error (.ub "out-of-bounds access") := by
  have hh := Mem.hiddenAt_of_check_ok hck
  have hck' := hck
  unfold Mem.check at hck'
  have hb0 : q.blk ≠ 0 := by intro h; simp [h, Mem.ub] at hck'
  simp only [hb0, ↓reduceIte, hk] at hck'
  have hfr : k.live ≠ .freed := by intro h; simp [h, Mem.ub] at hck'
  have hin : q.off.toNat + 1 ≤ k.size := by
    rcases Nat.lt_or_ge k.size (q.off.toNat + 1) with h | h
    · simp [hfr, h, Mem.ub] at hck'
    · exact h
  let n := k.size - q.off.toNat
  have hoff : (q.add n).off.toNat = k.size := by
    simp only [Ptr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hn : m.loadU (.int 8) (.val (q.add n)) 1 = .error (.ub "out-of-bounds access") := by
    unfold Mem.loadU
    simp only [Mem.deref, Bind.bind, Except.bind, show (Ty.int 8).storeSize = 1 from rfl]
    have hst : (Ty.int 8).storable = true := by decide
    simp only [hst]
    unfold Mem.check
    simp only [show (q.add n).blk = q.blk from rfl, hb0, ↓reduceIte, hk, hfr, hoff]
    simp [Mem.ub]
  unfold Mem.readCStr
  simp only [Mem.deref, Bind.bind, Except.bind, hck, hh, hk, Option.map_some, Option.getD_some,
    Option.getD_none, Bool.false_eq_true, ↓reduceIte]
  simp only [show (k.live = .dead) = False from propext ⟨hkl, False.elim⟩, ↓reduceIte]
  exact readCStr_go_err m q n _ (fun i hi => hl i (by omega)) hn _ 0 #[] _ (by omega) (by omega)
    (by omega)
end

section
open LLVM2Lean.IR LLVM2Lean.IR.Own FVM FVM.SemM
variable {w : Who}

/-- **`Libc.cStr` on a string the memory holds, on the access-free fast path**: the string's bytes,
the state unchanged, no event. Upstream `Own.run_cStr_own` (Own/BuiltinStr.lean:151) asks
`StG.passesPtr q false`, whose first conjunct is `!s.errnoAt q.blk` (Spec/Mem.lean:1373); on
`St.accessFree` the effect check does nothing (`checkEffect_run_free`, Spec/MemIntrinsic.lean:32),
so no `errnoAt` fact is needed: `accessFree`'s errno conjunct (Sem/State.lean:1314-1316) already
makes `errnoView` a no-op. The proof is `run_cStr_own`'s with that lemma. -/
theorem run_cStr_free {q : Ptr} {o : Orc} {s : St} {bs : List UInt8}
    (hr : s.mem.readCStr (.val q) none = .ok bs) (hA : s.accessFree = true) :
    (Libc.cStr (.val q) none : M (List UInt8)).run o s = .ret [] (.ok bs, s) := by
  unfold Libc.cStr
  have h1 : (LHeap.access w (.readCStr (.val q) none []) : M (List UInt8)).run o s =
      .ret [] (.ok bs, s) := by
    rw [access_mem, memAccess_readCStr, run_memRead, Mem.maskUnread_nil, hr]
  rw [run_bind_ok h1, T.prepend_nil]
  simp only [Libc.cStrBytes, Option.any_none, Bool.false_eq_true, ↓reduceIte]
  simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, ↓reduceIte]
  rw [run_bind_ok (checkEffect_run_free _ _ false o s hA), T.prepend_nil,
    access_mem, memAccess_readCStr, run_memRead, Mem.maskUnread_nil, hr]
end

section
open LLVM2Lean.IR LLVM2Lean.IR.Own FVM
/-- Pushing a built-in's activation with default memory rights keeps `St.accessFree`: the
activation (`FnAttrs.envAct`, Sem/Frame.lean:241-245) has `readwrite` rights, `errnomem` included. -/
theorem accessFree_pushEnv_mem {e : EnvFrame} {s : St} (hm : e.attrs.mem = {})
    (hA : s.accessFree = true) : (pushEnv e s).accessFree = true := by
  have hu : e.attrs.mem.uniform? = some .readwrite := by rw [hm]; rfl
  simp only [StG.accessFree, pushEnv, Bool.and_eq_true, Bool.or_eq_true] at hA ⊢
  simp [StG.setActs, FnAttrs.envAct, hu] at hA ⊢
  exact hA
end

section
open LLVM2Lean.IR LLVM2Lean.IR.Own FVM
local instance : Who := Who.main
/-- **`puts(q)` under a zero environment, from the string's loads**: where LLVM2Lean's `i8` loads
from `q` answer `xs` (no zero byte) and then `0` (`readCStr_of_loads`'s premises), and the caller's
activations let a read through `q` pass, the call writes `xs` and a newline and returns `1`,
keeping the memory. -/
theorem puts_call_loads (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St) (xs : List (BitVec 8))
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : dc.attrs.meet site = {})
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a)
    (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hl : ∀ i ≤ xs.length,
      s.mem.loadU (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8))))
    (k : _) (hk : s.mem.meta? q.blk = some k) (hh : s.mem.hiddenAt q.blk = false)
    (hck : s.mem.check q 1 1 .read = .ok k) (hkl : k.live ≠ .dead) (hsz : xs.length ≤ k.size)
    (hpass : s.accessFree = true) (hos : s.os.started = false) :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret [Event.out 1 (cBytes xs ++ [10])] (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 1)))), s') ∧
      s'.mem = s.mem := by
  have hr := readCStr_of_loads s.mem q xs hnz hl k hk hh hck hkl hsz
  have hpass' : (pushEnv { decl := d, args := [], argTys := [], attrs := {} } s).accessFree = true :=
    accessFree_pushEnv_mem rfl hpass
  exact Equiv.Whole.LibIOF4.L.puts_call m d dc q a tys site o s _ h0 hd hb hrep hat hpa hK ht hp
    (run_cStr_free hr hpass') hos
end

section
/-- Vellvm's output bytes of `puts` are LLVM2Lean's: the string's bytes and a newline. -/
theorem puts_bytes (xs : List (BitVec 8)) :
    Equiv.V.bytes (xs.map (fun x : BitVec 8 => Equiv.Bridge.Int.ofBV 8 x) ++ [Integers.repr 8 10]) =
      LLVM2Lean.IR.Own.cBytes xs ++ [10] := by
  simp only [Equiv.V.bytes, List.map_append, List.map_map, List.map_cons, List.map_nil,
    VellvmDriver.Interpreter.char_of_I8]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, VellvmDriver.Interpreter.char_of_I8]
  rw [Equiv.Bridge.Int.unsigned_toInt, Equiv.Bridge.Int.toBV_ofBV 8 (x : BitVec (positive.toNat 8))]
  rfl
end

section
theorem ne_zero_eq (x : BitVec 8) (h : x ≠ 0#8) :
    Integers.eq 8 (Equiv.Bridge.Int.ofBV 8 x) (Integers.zero 8) = false := by
  rw [Equiv.Bridge.Int.eq_bits, Equiv.Bridge.Int.toBV_ofBV 8 (x : BitVec (positive.toNat 8)),
    Equiv.Bridge.Int.toBV_zero]
  change (x == (0#8 : BitVec 8)) = false
  exact beq_false_of_ne h

open Equiv.Ops Equiv.Bridge LLVM2Lean.IR LLVM2Lean.IR.Own FVM Equiv.Sim.VInstr
local instance : Who := Who.main
/-- **`puts` on both sides**. Under `MemInv`, at the pointer
`(addr, some [aid])` that `μ` places at block `b`, where LLVM2Lean's `i8` loads answer the string
`xs` (no zero byte) and then `0` at accesses `MemInv` covers:
- Vellvm's `puts` reaches, keeping its state, the one output event of `xs` and a newline, then
  returns `0`;
- LLVM2Lean's call under a zero environment (`LibOk`) writes the same bytes
  (`Equiv.V.bytes` of Vellvm's event), returns `1`, and keeps the memory.
The two results differ and are unused (D-0019, `GlueF4.LibStep`). -/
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
    (hrep : m.replaces? .puts = none) (hat : dc.attrs.meet site = {})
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
      s'.mem = s.mem := by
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
    exact puts_call_loads m d dc _ a tys site o s xs h0 hd hb hrep hat hpa hK ht hp hnz
      (fun i hi => (hacc i hi).2.2.2.2) k hk hh hck hkl hsz hpass hos
end

end Equiv.Whole.LibIOF4.Puts
