import LLVM2Lean.Tests.CaseStudies.F2.Matmul2dIR
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.LoopInv
import LLVM2Lean.IR.Own.GepSigned
import LLVM2Lean.IR.Progress.Violation
import LLVM2Lean.IR.Progress.Noalias

/-!
# F2 `matmul_2d`, ported: `at(a, i, j)` with signed indices (`-O2nv`, target `at_safe`)

The card (`LLVM2Lean/Tests/CaseStudies/F2/Matmul2d.lean`; the module `matMod` is in
`LLVM2Lean/Tests/CaseStudies/F2/Matmul2dIR.lean`) states `at_safe` for non-negative `i` and `j`. Here the indices
are read signed (`Spec.gep_sval64`, `IR/Own/GepSigned.lean`), so the same body proof covers every
pair the IR allows inside the array: the first `inbounds` step `a + 12 i` inside the array
(`0 ≤ 3 i ≤ |xs|`), the element `3 i + j` inside it (`0 ≤ 3 i + j < |xs|`), `j` of either sign.
`a[1][-1]` reads element 2 (`main_neg_call_indices`); `a[0][3]` (element 3, past the row) is
covered too.

`at` is proved over owned memory, with no whole-state proof underneath: its one block in body mode
(`at_blk`, from its entry in the cut map `cutBody` of `envA`, walked by `llvm_bwalk`; `at_body_rooted`
by `LTriple.runBM_body`), the array owned as its stored bytes with their read guards off a
snapshot (`ownStoredG`) and read as the `int`s `xs` (`ReadsInts`), the two signed steps' guards by
the array's room (`ReadInvG.roomZ`, `ReadInvG.roomZ_addZ`) and the load at the address they compute
(`body_loadInt32G_eq`, `at_ptr`). `at_call_bytes` is the call's contract; the statements with
`Mem.Wf` at the call (`at_spec_signed`, `at_safe_signed`, `at_safe`) and the card's are read from
it.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B2 MProp

namespace CaseStudies.Ported.F2.Matmul2d

open CaseStudies.F2.Matmul2d (matMod matMod.f1)

section
variable [Who]

/-- The arguments of a call of `at`. -/
abbrev args (a : Ptr) (i j : BitVec 32) : List Val :=
  [.ptr (.val a), .int 32 (.val i), .int 32 (.val j)]

/-- The activations `bindRoots` prunes the argument's roots over, entering `at` from `s₀`. -/
abbrev atActs (s₀ : St) : List Act := (matMod.f1.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `at`'s body receives for the caller's `a`. -/
abbrev atArg (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (atActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (atActs s₀)).tags }

end

section
variable {w : Who}

theorem at_rootVals (a : Ptr) (hb : a.blk ≠ 0) (i j : BitVec 32) (s₀ : St) :
    rootVals {} matMod.f1 {} (args a i j) s₀ = args (atArg a s₀) i j := by
  root_simp [hb, atActs]

/-- The size of a row of three `int`s, `[12 x i8]`. -/
theorem allocSize_arr12_i8 : (Ty.arr 12 (Ty.int 8)).allocSize = 12 := rfl

/-- `sext i32 → i64` read signed is the value read signed. -/
theorem toInt_signExtend32 (x : BitVec 32) : (x.signExtend 64).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

/-- The address `at` loads: two signed steps from `a`, element `3 i + j` of the array. -/
theorem at_ptr {m : Mem} {a : Ptr} {n : Nat} (hr : Room m a (n * 4)) (i j : BitVec 32)
    (hi0 : 0 ≤ i.toInt) (hi : 3 * i.toInt ≤ n) (hk0 : 0 ≤ 3 * i.toInt + j.toInt) :
    ptrAddZ (ptrAddZ a (i.toInt * 12)) (j.toInt * 4) = a.add ((3 * i.toInt + j.toInt).toNat * 4) := by
  obtain ⟨-, k, -, -, h2⟩ := hr
  rw [ptrAddZ_addZ a _ _ (by omega) (by omega)]
  exact ptrAddZ_eq_add a (by omega)

end

section
variable [Who]

/-- The index conditions of `at`'s signed reading, bundled so that a walk's simplifier
leaves them alone: the first step `a + 12 i` inside the `n` elements, the element `3 i + j` too. -/
def AtIdx (n : Nat) (i j : BitVec 32) : Prop :=
  0 ≤ i.toInt ∧ 3 * i.toInt ≤ n ∧ 0 ≤ 3 * i.toInt + j.toInt ∧ 3 * i.toInt + j.toInt < n

/-- **What `at`'s block keeps inside its call** from `s₀`: the guarded reader's state facts
(`ReadInvG`) of the pointer the body received. -/
abbrev InvA (g : FnId) (s₀ : St) (a : Ptr) (xs : List (BitVec 32)) : St → Prop :=
  ReadInvG g s₀ (atArg a s₀) xs.length

/-- The functional part of the cut map of `at`'s one block: the entry's environment. -/
def envA (q : Ptr) (i j : BitVec 32) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = (args q i j).toArray ∧ K
  | _, _ => False

/-- The measure: one block, no jump. -/
def μA (_ : Label × Env) : Nat := 0

end

section
variable {w : Who}

attribute [-lspec_pres] Spec.gep_val64 in
attribute [local lspec_pres] Spec.gep_sval64 in
/-- **`at`'s block inside its call from `s₀`, in body mode** at the frame `R`, over the stored
bytes of the array the body received, guarded: from its entry in the cut map `cutBody` of `envA`, both
signed steps stay inside the array, the load reads element `3 i + j` (`body_loadInt32G_eq`), the
`ret` gives the caller its state back (`body_popFrame_kept`). -/
theorem at_blk (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem)
    (a : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (atArg a s₀) bs xs)
    (hA : IntsOK m₀ 32 (atArg a s₀) 4 xs.length .read) (i j : BitVec 32)
    (hix : AtIdx xs.length i j) (call : CallTarget → M Ret) (R : LProp) (ρ : Env) :
    ⦃cutBody stL (envA (atArg a s₀) i j) (InvA g s₀ a xs)
        [ownStoredG m₀ 32 (atArg a s₀) π .read 4 xs.length bs] R (0, ρ)⦄
      fnBody {} mdl call g matMod.f1 (0, ρ)
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
        (v = .ret (.int 32 (.val (xs.getD (3 * i.toInt + j.toInt).toNat 0))) ∧ St.KeptR s₀ s) ∧
          ownStoredG m₀ 32 (atArg a s₀) π .read 4 xs.length bs r) (stL.get s);
      (fun j' => ⌜μA j' < μA (0, ρ)⌝ ⊓ cutBody stL (envA (atArg a s₀) i j) (InvA g s₀ a xs)
        [ownStoredG m₀ 32 (atArg a s₀) π .read 4 xs.length bs] R j',
        (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
          DivPost.total))⦄ := by
  obtain ⟨hi0, hi, hk0, hk⟩ := hix
  have hpos : 0 < xs.length := by omega
  have hd1 : 0 ≤ i.toInt * ((12 : Nat) : Int) ∧ i.toInt * ((12 : Nat) : Int) ≤ (xs.length : Int) * 4 ∧
      0 ≤ i.toInt * ((12 : Nat) : Int) + j.toInt * ((4 : Nat) : Int) ∧
      i.toInt * ((12 : Nat) : Int) + j.toInt * ((4 : Nat) : Int) ≤ (xs.length : Int) * 4 := by
    push_cast; omega
  have hr : ptrAddZ (ptrAddZ (atArg a s₀) (i.toInt * 12)) (j.toInt * 4) =
      (atArg a s₀).add ((3 * i.toInt + j.toInt).toNat * 4) :=
    at_ptr (hA.room (Nat.le_refl _)) i j hi0 hi hk0
  have hkL : (3 * i.toInt + j.toInt).toNat < xs.length := by omega
  llvm_bwalk [LTriple.bodySpecAtLit (L := stL)
      (body_loadInt32G_eq (π := π) (acc := .read) (L := xs.length) (InvA g s₀ a xs)
        (fun _ h => h.kept hK₀) (fun _ h => h.readsInts hR₀) hr hkL rfl DivPost.total) R
      [ownStoredG m₀ 32 (atArg a s₀) π .read 4 xs.length bs]
      [ownStoredG m₀ 32 (atArg a s₀) π .read 4 xs.length bs] [] [] rfl rfl,
    LTriple.bodySpec0 (L := stL) (body_popFrame_kept (w := w) s₀ (InvA g s₀ a xs)
      (fun _ h => h.inK) DivPost.total) R [ownStoredG m₀ 32 (atArg a s₀) π .read 4 xs.length bs]]
    using toInt_signExtend32, allocSize_arr12_i8
  all_goals rename_i hb
  case vc1 =>
    refine ⟨rfl, ?_⟩
    rw [toInt_signExtend32, allocSize_arr12_i8]
    exact hb.facts.roomZ hK₀ hA ⟨hd1.1, hd1.2.1⟩
  case vc2 =>
    refine ⟨rfl, ?_⟩
    rw [toInt_signExtend32, show (Ty.arr 4 (Ty.int 8)).allocSize = 4 from rfl]
    have hd2 : 0 ≤ i.toInt * 12 ∧ i.toInt * 12 ≤ (xs.length : Int) * 4 ∧
        0 ≤ i.toInt * 12 + j.toInt * ((4 : Nat) : Int) ∧
        i.toInt * 12 + j.toInt * ((4 : Nat) : Int) ≤ (xs.length : Int) * 4 := by
      push_cast; omega
    exact hb.facts.roomZ_addZ hK₀ hA hd2
  case vc3 => exact (hb.facts.pass hpos).effectOK rfl rfl rfl
  case vc4 => exact hb.toPost1 rfl

/-- **`at`'s body inside its call from `s₀`**, as function `g` of any module, under its own
`memory(argmem: read)` activation, over the stored bytes `bs` of the array the body received,
owned at `π` with their read guards (off a snapshot `m₀` whose guards `s₀` keeps) and read as `xs`
in `s₀`, total: it returns element `3 i + j`, gives the bytes back and the caller its state
(`St.KeptR s₀`); no UB. -/
theorem at_body_rooted (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hK₀ : GuardsKept m₀ s₀.mem) (a : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (atArg a s₀) bs xs)
    (hA : IntsOK m₀ 32 (atArg a s₀) 4 xs.length .read) (i j : BitVec 32)
    (hix : AtIdx xs.length i j) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g matMod.f1) (0, (args (atArg a s₀) i j).toArray))
      (fun _ s _ r => InvA g s₀ a xs s ∧ ownStoredG m₀ 32 (atArg a s₀) π .read 4 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (xs.getD (3 * i.toInt + j.toInt).toNat 0))) ∧
        St.KeptR s₀ s) ∧ ownStoredG m₀ 32 (atArg a s₀) π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envA (atArg a s₀) i j) (InvA g s₀ a xs)
      [ownStoredG m₀ 32 (atArg a s₀) π .read 4 xs.length bs] R) μA _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact at_blk mdl g s₀ m₀ hK₀ a π bs xs hR₀ hA i j hix call R ρ
  | _ + 1 => exact ⟨fun _ _ _ h => h.elim⟩

/-- The entry, run from the caller state `s₀`: `%a` rooted (`atArg a s₀`), inside the call. -/
theorem enter_invA (g : FnId) (a : Ptr) (xs : List (BitVec 32)) (i j : BitVec 32) (s₀ : St)
    (hc : s₀.CallerPasses a false) (hb : a.blk ≠ 0)
    (hroot : rootsNeeded {} matMod.f1 {} (args a i j) = true) :
    InvA g s₀ a xs (enterR {} g matMod.f1 {} (args a i j) s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR {} g matMod.f1 {} (args a i j) s₀).2.mem.blocks = s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct : (enterR {} g matMod.f1 {} (args a i j) s₀).2.mem.contents = s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    fun _ => ArgPassR.ofEntered he hc (fun _ h => List.mem_cons_of_mem _ h) rfl rfl
      (by root_simp [hb])⟩

/-- **`at` over the array's stored bytes, signed indices**, total correctness, at `-O2nv`: in
every module `mdl` that has `at` as its function `g`, from a caller state `s₀` where `at` is not
active and whose activations let a read through `a` pass (`a` may carry roots), with the bytes `bs`
stored from `a` owned at `π` with the read guards of `|xs|` `int`s (`ownStoredG`, off a snapshot
`m₀` whose guards the caller's state keeps) and read as the `int`s `xs` (`ReadsInts`), and the
indices inside the array (`AtIdx`: `0 ≤ 3 i ≤ |xs|`, `0 ≤ 3 i + j < |xs|`), the call returns
element `3 i + j`, gives the bytes back and the caller its stack, blocks and bytes (`St.KeptR`); no
run has UB or diverges. Any other owned memory passes the call (the frame rule). -/
theorem at_call_bytes (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some matMod.f1) (a : Ptr)
    (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) (i j : BitVec 32)
    (hix : AtIdx xs.length i j) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args a i j, tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses a false ∧ GuardsKept m₀ s.mem ∧
        ReadsInts 32 (globOf s.mem) a bs xs) ∧ ownStoredG m₀ 32 a π .read 4 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (xs.getD (3 * i.toInt + j.toInt).toNat 0))) ∧
        St.KeptR s₀ s) ∧ ownStoredG m₀ 32 a π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = (args (atArg a s₀) i j).toArray ∧
        (InvA g s₀ a xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) a bs xs) ∧
        ownStoredG m₀ 32 a π .read 4 xs.length bs r)
    ((ltripleL_enterFn {} mdl g (args a i j) {}
      (Ψ := fun ρ _ s _ => ρ = (args (atArg a s₀) i j).toArray ∧
        InvA g s₀ a xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) a bs xs)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownStoredG m₀ 32 a π .read 4 xs.length bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hK, hR⟩ => ?_⟩
    subst hs
    have hRm := hK.room hA.1
    have hb : a.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} matMod.f1 {} (args a i j) = true := by root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl)
          (.cons (Or.inl rfl) (.nil _ _))), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot, at_rootVals a hb i j s]
    · exact ⟨enter_invA g a xs i j s hc hb hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact ((at_body_rooted mdl g s₀ m₀ hK₀ a π bs xs hR₀
        (hA.retag rfl rfl (Ptr.masksKept_argRoot a _ _ _ _)) i j hix _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-! ## The statements, from the native contract

`IntArr` (the array as loads see it, not empty since `3 i + j < |xs|`) gives what `at_call_bytes`
asks: its stored bytes, owned in full and read as its values, its read guards, off the caller's own
state. The added hypotheses are `Mem.Wf` at the call and `NoArgFrag` of the stored bytes: an integer
load of a fragment of a parameter-based pointer is refused under `captures(none)`. -/

/-- **`at` reads `a[i][j]` as element `3 i + j` of the object, `j` of either sign** (total
correctness at `-O2nv`, relative to the caller's state `s₀`): as the card's `at_spec`, for every
`i`, `j` with `0 ≤ 3 i ≤ |xs|` and `0 ≤ 3 i + j < |xs|`, from a caller state whose memory is well
formed (`Mem.Wf`) and whose array holds no fragment of a parameter-based pointer (`NoArgFrag`: an
integer load of one is refused under `captures(none)`). From `at_call_bytes`. -/
theorem at_spec_signed (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some matMod.f1) (a : Ptr)
    (xs : List (BitVec 32)) (i j : BitVec 32) (hi0 : 0 ≤ i.toInt) (hi : 3 * i.toInt ≤ xs.length)
    (hk0 : 0 ≤ 3 * i.toInt + j.toInt) (hk : 3 * i.toInt + j.toInt < xs.length) (tys : List Ty)
    (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses a false ∧ IntArr s.mem 32 4 4 a xs ∧
      NoArgFrag (storedBytes s.mem a (xs.length * 4)) ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a i j, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (xs[(3 * i.toInt + j.toInt).toNat]'(by omega)))) ∧
      St.KeptR s₀ s; ET⦄ := by
  have hpos : 0 < xs.length := by omega
  have hx : xs[(3 * i.toInt + j.toInt).toNat]'(by omega) =
      xs.getD (3 * i.toInt + j.toInt).toNat 0 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show (3 * i.toInt + j.toInt).toNat < xs.length by omega)]
    rfl
  rw [hx]
  llvm_from_native fun bs => at_call_bytes mdl g hg a Perm.full bs xs i j ⟨hi0, hi, hk0, hk⟩ tys
    s₀.mem s₀ using hpos

/-- **`at_safe_signed`** (the card's target, `SafeCallStrip`), with signed indices: for `a` pointing to 6
readable `int`s and `0 ≤ 3 i ≤ 6`, `0 ≤ 3 i + j < 6` (the card's `0 ≤ 3 i + j < 6`, plus the first
step inside the object, without which the IR's first `inbounds` step is poison), from a caller
state whose memory is well formed, the call of `at` has no UB at any oracle and never ends
`unsupported`, `illFormed`, exits or traps. Stated as `SafeCallStrip`, the claim for the binary built without the module's alias metadata
(`strip`): `at`'s text carries `!tbaa`, and the claim with it (`SafeCall`) waits for the alias
judgement's proof rules. -/
theorem at_safe_signed (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some matMod.f1) (a : Ptr)
    (xs : List (BitVec 32)) (h6 : xs.length = 6) (i j : BitVec 32) (hi0 : 0 ≤ i.toInt)
    (hi : 3 * i.toInt ≤ 6) (hk0 : 0 ≤ 3 * i.toInt + j.toInt) (hk : 3 * i.toInt + j.toInt < 6)
    (tys : List Ty) (s₀ : St) (hna : g ∉ s₀.active) (hc : s₀.CallerPasses a false)
    (harr : IntArr s₀.mem 32 4 4 a xs) (hf : NoArgFrag (storedBytes s₀.mem a (xs.length * 4)))
    (hw : s₀.mem.Wf) :
    SafeCallStrip mdl ⟨.fn g, args a i j, tys, {}⟩ s₀ := by
  apply safeCallAt_of_wp_total
  intro o
  have := (at_spec_signed (w := w) mdl g hg a xs i j hi0 (by omega) hk0 (by omega) tys s₀).le_wp
    o s₀ [] ⟨rfl, hna, hc, harr, hf, hw⟩
  exact Memory.wp_mono (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h.elim) this

/-- **`at_safe`**, the card's statement (non-negative `i`, `j`, `3 i + j < 6`, a well-formed
memory): a corollary of `at_safe_signed`. -/
theorem at_safe (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some matMod.f1) (a : Ptr)
    (xs : List (BitVec 32)) (h6 : xs.length = 6) (i j : BitVec 32) (hi : i.msb = false)
    (hj : j.msb = false) (hk : 3 * i.toNat + j.toNat < 6) (tys : List Ty) (s₀ : St)
    (hna : g ∉ s₀.active) (hc : s₀.CallerPasses a false) (harr : IntArr s₀.mem 32 4 4 a xs)
    (hf : NoArgFrag (storedBytes s₀.mem a (xs.length * 4))) (hw : s₀.mem.Wf) :
    SafeCallStrip mdl ⟨.fn g, args a i j, tys, {}⟩ s₀ := by
  have hi' := BitVec.toInt_eq_toNat_of_msb hi
  have hj' := BitVec.toInt_eq_toNat_of_msb hj
  exact at_safe_signed mdl g hg a xs h6 i j (by omega) (by omega) (by omega) (by omega) tys s₀ hna
    hc harr hf hw

/-- **Witness**: `main`'s call `at(a, 0, 3)` (element 3, past the row) meets the hypotheses. -/
theorem main_call_indices : 0 ≤ (0#32).toInt ∧ 3 * (0#32).toInt ≤ 6 ∧
    0 ≤ 3 * (0#32).toInt + (3#32).toInt ∧ 3 * (0#32).toInt + (3#32).toInt < 6 := by decide

/-- **A negative column**, out of the card's reach: `at(a, 1, -1)` reads element 2. -/
theorem main_neg_call_indices : 0 ≤ (1#32).toInt ∧ 3 * (1#32).toInt ≤ 6 ∧
    0 ≤ 3 * (1#32).toInt + (-1#32).toInt ∧ 3 * (1#32).toInt + (-1#32).toInt < 6 ∧
    (3 * (1#32).toInt + (-1#32).toInt).toNat = 2 := by decide

/-- **Mutant `matmul_2d_past`** (`at(a, 1, 3)`, offset 24 of the 24-byte object): refuted. -/
theorem past_call_indices : ¬ (3 * (1#32).toInt + (3#32).toInt < 6) := by decide

end

end CaseStudies.Ported.F2.Matmul2d
