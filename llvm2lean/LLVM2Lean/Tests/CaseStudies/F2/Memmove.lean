import LLVM2Lean.Tests.CaseStudies.F2.MemmoveOverlap
import LLVM2Lean.IR.Own.MemIntrinsic
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.WriterCall
import LLVM2Lean.IR.Own.WriterPair
import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Progress.AliasMd
import Std.Tactic.Do

/-!
# F2 `memmove_overlap`: `shift(d, s, n)` is safe (`-O1`, target `shift_safe`)

`shift_safe`: for `d` and `s` at `dd` and `ds` bytes into a writable byte array `xs` at `q`, with
`n ≠ 0` bytes inside `xs` from each, the call of `shift` has no UB, never ends `unsupported` or
`illFormed`, and returns (`SafeCallStrip`). The two ranges may overlap: `main`'s
`shift(buf + 1, buf, 6)` is such a call (`main_call_ranges`, `MemmoveOverlap.main_ranges_overlap`).

`shift` (`mvMod.f0`, `LLVM2Lean/Tests/CaseStudies/F2/MemmoveOverlap.lean`) is one block, `tail call
void @llvm.memmove.p0.p0.i64(ptr align 1 %d, ptr align 1 %s, i64 %n, i1 false)` and `ret void`,
under `memory(argmem: readwrite)`, `%d` `writeonly` and `%s` `readonly`, both `captures(none)`.

The proof is over owned memory, in three layers:
* **the block** (`shift_body_of`, `shift_body`): the move through the two-pointer specification
  `lspec_memmove_policed` (`IR/Own/MemIntrinsic.lean`), each pointer under its own parameter's
  root. The read through `%s` passes the access policy with the state unchanged (`ArgPassR`); the
  write through the `writeonly` `%d` is noted by the activation (`ArgNoteR`, `polPass_noted`), so
  the facts before the move (`ShInv`) and after it (`ShPost`) differ. The `tail` call hides the
  caller's frame around the intrinsic (`beginCall_intrinsic_hide`), a case the library's lift
  `Spec.beginCall_intrinsic` leaves out; the frame owns no block, so the hide changes nothing. The
  block is proved over abstract facts `Φ` and `Ψ`: the walk takes a structure apart, and could then
  not give the frame pop's precondition (`ltripleL_popFrame_keptG`) again.
* **the call** (`shift_call_of`, `shift_local`): the entry roots both pointers, and the caller's
  facts (`ShPre`) give `ShInv` in the entered state.
* **the whole state** (`shift_ok`): the caller's bytes as loads see them (`IntArr`), owned in full
  (`own_storedInts_of_intArr`), each pointer's guard cut from the array's write guard
  (`AccessOK.sub_at`).

`shift_safe` is the claim without the module's alias metadata: `shift` carries no `!tbaa`, but
`main`'s loads do, so the module's table has statements and `SafeCall` waits for the alias
judgement's proof rules.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

namespace CaseStudies.F2.Memmove

open CaseStudies.F2.MemmoveOverlap (mvMod mvMod.f0)

section
variable [Who]

/-- The arguments of a call of `shift`. -/
abbrev args (d s : Ptr) (n : BitVec 64) : List Val :=
  [.ptr (.val d), .ptr (.val s), .int 64 (.val n)]

/-- **What `shift`'s block has inside its call from `s₀`, before the move**: inside the call
(`InCallG`), the write through `d` noted by the top activation (`ArgNoteR`: `%d` is `writeonly`, so
the activation tracks its writes and a plain pass, `ArgPassR 0 true`, never holds), the read through
`s` let pass by every activation (`ArgPassR`), and their guards at alignment 1. -/
structure ShInv (g : FnId) (s₀ : St) (d s : Ptr) (n : Nat) (st : St) : Prop where
  inG : InCallG g s₀ st
  noteD : ArgNoteR 0 d st
  passS : ArgPassR 1 false s st
  rd : AccessOK (globOf st.mem) s n 1 .read
  wr : AccessOK (globOf st.mem) d n 1 .write

/-- **What `shift`'s block keeps after the write through `d` is noted**: inside the call
(`InCallG`), and the two guards at alignment 1. -/
structure ShPost (g : FnId) (s₀ : St) (d s : Ptr) (n : Nat) (st : St) : Prop where
  inG : InCallG g s₀ st
  rd : AccessOK (globOf st.mem) s n 1 .read
  wr : AccessOK (globOf st.mem) d n 1 .write

/-- **A `tail` call of an intrinsic that accesses memory, begun** (`beginCall`): its arguments, the
caller's frame hidden, the intrinsic, the frame revealed, the result's checks. This is
`Spec.beginCall_intrinsic`'s program with the hide around the run, which that specification's static
checks (`intrinsicOK`) leave out; here they are asked of the call as if it were not `tail`, and the
hide (`hh`) of its tail kind and intrinsic, both decided on the literal call. -/
theorem beginCall_intrinsic_hide (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env)
    (i : Intrinsic) (fty : FnTy) (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs)
    (tk : TailKind) (md : ValMd) (cc : Option CallConv)
    (hh : ((tk == .tail || tk == .musttail) && i.accessesMemory) = true)
    (h : intrinsicOK i fty attrs ra .none args = true) :
    beginCall cfg m fn ρ ⟨.intrinsic i, fty, args, attrs, ra, tk, md, cc⟩ = (do
      let vs ← evalCallArgs cfg 0 ρ [] 0 args
      hideFrame fn ρ true
      let v ← Intrinsic.exec i vs fty cfg
      hideFrame fn ρ false
      let w ← callResult ⟨.intrinsic i, fty, args, attrs, ra, tk, md, cc⟩ {} vs v
      return Sum.inr w : M (CallTarget ⊕ Val)) := by
  simp only [intrinsicOK, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
    Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hra, hat⟩, -⟩, hini⟩, habi⟩, hargs⟩, hwb⟩ := h
  have hany : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
    List.any_eq_false.mpr fun a ha => by simp [List.all_eq_true.mp hini a ha]
  have hwb' : args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false :=
    List.any_eq_false.mpr fun a ha => by
      have := List.all_eq_true.mp hwb a ha
      simp_all
  have hbv : args.any (fun a => a.attrs.byval.isSome) = false :=
    List.any_eq_false.mpr fun a ha => by
      have := List.all_eq_true.mp hwb a ha
      simp_all
  simp only [beginCall, Call.intrinsicWriteRefusal?, Call.intrinsicRefusal?,
    Call.refusal?, hra, hat, hh, hany, hbv, habi, abiMismatchReads_none habi, hargs, hwb',
    Bool.false_eq_true, Bool.or_self, ↓reduceIte]

/-- The cut map of a body of one block: block 0 from the entry `ρ₀`, `Φ` on the state, the owned
memory `S`. -/
def cut0 (ρ₀ : Env) (Φ : St → Prop) (S : LProp) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = ρ₀ ∧ Φ s ∧ S r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

/-- **A pointer argument under `align 1`** (both of `shift`'s pointers at its call of
`llvm.memmove`) passes its call-site check when an access at alignment 1 through it is allowed
(`AccessOK`): its block exists, at an alignment above zero. -/
theorem ptrArgsOK_align1 {m : Mem} {q : Ptr} {n : Nat} {acc : Mem.Access}
    (h : AccessOK (globOf m) q n 1 acc) : PtrArgsOK m [{ align := some 1 }, {}] q := by
  obtain ⟨hb, kg, hkg, -, -, -, ⟨hal, -⟩, -⟩ := h
  simp only [globOf, Array.getElem?_map] at hkg
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hkg
  have hm : m.meta? q.blk = some k := hk
  refine ⟨⟨k.addr + q.off, by simp [Mem.addrOf, hm], fun h => absurd h (by decide), ?_⟩,
    Or.inl (by decide)⟩
  intro a ha
  simp only [List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  subst ha
  simp only [Mem.alignedAt, hb, hm, ite_false]
  exact decide_eq_true ⟨hal, Nat.mod_one _, Nat.mod_one _⟩

/-- A write that keeps the global part keeps `ShPost`. -/
theorem ShPost.keep {g : FnId} {s₀ : St} {d s : Ptr} {n : Nat} :
    ∀ st m, ShPost g s₀ d s n st → glob m = glob (stL.get st) → ShPost g s₀ d s n (stL.set m st) :=
  fun _ _ h hg => ⟨h.inG.of_glob hg, AccessOK.congr h.rd (congrArg Glob.blocks hg),
    AccessOK.congr h.wr (congrArg Glob.blocks hg)⟩

/-- A store that the top activation notes (`ArgNoteR`) is admitted by every activation. -/
theorem argNoteR_admitsWritePtr {i : Nat} {p : Ptr} {s : St} (h : ArgNoteR i p s) :
    s.admitsWritePtr p = true := by
  obtain ⟨-, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  exact St.admitsWritePtr_enter (s₀ := s.setActs rest) (q := { p with tags := T }) hs
    (St.admitsWritePtr_of_passesPtr hr) hT ha hid hpa rfl hp rfl

/-- **The policy's verdicts in `ShInv`**: the read through `s` passes unchanged, and the write
through `d` passes to the state that notes it, where `ShPost` holds (`polPass_noted`). -/
theorem ShInv.verdicts {g : FnId} {s₀ : St} {d s : Ptr} {n : Nat} {st : St}
    (h : ShInv g s₀ d s n st) (k : Nat) :
    PolRead st s k ∧ PolPass (ShPost g s₀ d s n) st d k true := by
  refine ⟨polRead_of_passesPtr _ (h.passS.passesPtr rfl rfl),
    polPass_noted k (St.accessFree_of_tagged h.noteD.1) (argNoteR_admitsWritePtr h.noteD) ?_⟩
  have hm := (noteWriteAt_fields st d k).1
  exact ⟨h.inG.noteWriteAt h.noteD rfl k, by rw [hm]; exact h.rd, by rw [hm]; exact h.wr⟩

/-- **`shift`'s block, from any facts `Φ` on the state**: `n ≠ 0` bytes moved from `s` to `d`, two
pointers into the array `bs` owned in full at `q`, at offsets `ds` and `dd`. `Φ` gives the frame
empty, the two pointer arguments' checks, and the policy's verdicts on the read through `s` and the
write through `d`, the write's to a state of `Ψ`; `Ψ` gives the frame empty and the guards, survives
a write that keeps the global part, and the `ret`'s frame pop turns it into `KeptG s₀`. After, the
array holds `moveBytes bs dd ds n`. The facts stay abstract here: the walk takes a structure apart,
and then cannot give the pop's precondition again. -/
theorem shift_body_of (mdl : Module) (g : FnId) (s₀ : St) (Φ Ψ : St → Prop) (q d s : Ptr)
    (bs : List Byte) (dd ds : Nat) (n : BitVec 64) (hn : n.toNat ≠ 0) (hdb : d.blk = q.blk)
    (hdo : d.off.toNat = q.off.toNat + dd) (hsb : s.blk = q.blk)
    (hso : s.off.toNat = q.off.toNat + ds) (hd : dd + n.toNat ≤ bs.length)
    (hs : ds + n.toNat ≤ bs.length)
    (htop : ∀ st, Φ st → TopFrameEmpty st.mem) (htop' : ∀ st, Ψ st → TopFrameEmpty st.mem)
    (hpd : ∀ st, Φ st → PtrArgsOK st.mem [{ align := some 1 }, {}] d)
    (hps : ∀ st, Φ st → PtrArgsOK st.mem [{ align := some 1 }, {}] s)
    (hR : ∀ st, Φ st → PolRead st s n.toNat ∧ PolPass Ψ st d n.toNat true)
    (hG : ∀ st, Ψ st → AccessOK (glob (stL.get st)) s n.toNat 1 .read ∧
      AccessOK (glob (stL.get st)) d n.toNat 1 .write)
    (hkeep : ∀ st m, Ψ st → glob m = glob (stL.get st) → Ψ (stL.set m st))
    (hpop : ∀ (F : LProp) (QE : OwnQE), LTriple stL (IR.popFrame : M Unit)
      (fun _ st _ r => Ψ st ∧ F r) (fun _ _ st _ r => KeptG s₀ st ∧ F r) QE DivPost.total) :
    LTriple stL (runBM (fnBody {} mdl (Module.call {} mdl) g mvMod.f0) (0, (args d s n).toArray))
      (fun _ st _ r => Φ st ∧ ownArr q Perm.full bs r)
      (fun v _ st _ r => (v = .ret .unit ∧ KeptG s₀ st) ∧
        ownArr q Perm.full (moveBytes bs dd ds n.toNat) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut0 (args d s n).toArray Φ (ownArr q Perm.full bs)) (fun _ => 0) _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hΦ, hS⟩ => ⟨rfl, hΦ, hS⟩
  match l with
  | 0 =>
    llvm_bm_flat
    rw [beginCall_intrinsic_hide]
    · llvm_lvcgen [cut0] specs [lspec_memmove_policed (w := w) (q := q) (bs := bs) (dd := dd)
        (ds := ds) (hn := hn) (hdb := hdb) (hdo := hdo) (hsb := hsb) (hso := hso) (hd := hd)
        (hs := hs) (Φ := Φ) (Ψ := Ψ) (hR := hR) (hG := hG) (hkeep := hkeep), hpop]
        using htop, htop', hpd, hps
    all_goals decide
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`shift`'s block inside its call from `s₀`** (`shift_body_of` at `ShInv`): `n ≠ 0` bytes moved
from `s` to `d`, two pointers into the array `bs` owned in full at `q`, at offsets `ds` and `dd`;
after, the array holds `moveBytes bs dd ds n`, the caller's stack and global part's blocks kept
(`KeptG`). -/
theorem shift_body (mdl : Module) (g : FnId) (s₀ : St) (q d s : Ptr) (bs : List Byte)
    (dd ds : Nat) (n : BitVec 64) (hn : n.toNat ≠ 0) (hdb : d.blk = q.blk)
    (hdo : d.off.toNat = q.off.toNat + dd) (hsb : s.blk = q.blk)
    (hso : s.off.toNat = q.off.toNat + ds) (hd : dd + n.toNat ≤ bs.length)
    (hs : ds + n.toNat ≤ bs.length) :
    LTriple stL (runBM (fnBody {} mdl (Module.call {} mdl) g mvMod.f0) (0, (args d s n).toArray))
      (fun _ st _ r => ShInv g s₀ d s n.toNat st ∧ ownArr q Perm.full bs r)
      (fun v _ st _ r => (v = .ret .unit ∧ KeptG s₀ st) ∧
        ownArr q Perm.full (moveBytes bs dd ds n.toNat) r)
      (fun _ _ _ _ => False) DivPost.total :=
  shift_body_of mdl g s₀ (ShInv g s₀ d s n.toNat) (ShPost g s₀ d s n.toNat) q d s bs dd ds n hn
    hdb hdo hsb hso hd hs (fun _ h => h.inG.frame) (fun _ h => h.inG.frame)
    (fun _ h => ptrArgsOK_align1 h.wr) (fun _ h => ptrArgsOK_align1 h.rd)
    (fun _ h => h.verdicts _) (fun _ h => ⟨h.rd, h.wr⟩) ShPost.keep
    (fun F QE => ltripleL_popFrame_keptG (w := w) s₀ (ShPost g s₀ d s n.toNat) (fun _ h => h.inG) F
      QE DivPost.total)
end

section
variable [Who]

/-- The activations `bindRoots` prunes the arguments' roots over, entering `shift`. -/
abbrev shActs (s₀ : St) : List Act :=
  (mvMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `shift`'s body receives at parameter `i` for the caller's `p`. -/
abbrev shArg (p : Ptr) (s₀ : St) (i : Nat) : Ptr :=
  { p.pruneRoots (shActs s₀) with
    tags := .arg s₀.nextAct i .none :: (p.pruneRoots (shActs s₀)).tags }

/-- **What `shift`'s caller gives** at a state `st`, for a move of `n` bytes from `s` to `d`:
`shift` (`g`) not active (`norecurse`), the write through `d` and the read through `s` passing the
caller's activations (`StG.CallerPasses`), and their guards at alignment 1. -/
structure ShPre (g : FnId) (d s : Ptr) (n : Nat) (st : St) : Prop where
  inact : g ∉ st.active
  passD : st.CallerPasses d true
  passS : st.CallerPasses s false
  rd : AccessOK (globOf st.mem) s n 1 .read
  wr : AccessOK (globOf st.mem) d n 1 .write

end

section
variable {w : Who}

/-- A write's guard gives the read's. -/
theorem accessOK_read_of_write {g : Glob} {q : Ptr} {n a : Nat}
    (h : AccessOK g q n a .write) : AccessOK g q n a .read := by
  obtain ⟨h0, k, hk, hh, -, hs, ha, ho⟩ := h
  exact ⟨h0, k, hk, hh, fun h => absurd h (by decide), hs, ha, ho⟩

/-- `shift`'s arguments rooted on entry: each pointer under its own parameter. -/
theorem shift_rootVals (d s : Ptr) (hd : d.blk ≠ 0) (hs : s.blk ≠ 0) (n : BitVec 64) (s₀ : St) :
    rootVals {} mvMod.f0 {} (args d s n) s₀ =
      [.ptr (.val (shArg d s₀ 0)), .ptr (.val (shArg s s₀ 1)), .int 64 (.val n)] := by
  root_simp [hd, hs, shActs]

/-- **`shift`'s call from its body**, the entry's checks from `ShPre`: for a body proved from the
state entering it, at the pointers it receives, with `ShInv` there (`InCallG.enter`,
`ArgNoteR.ofEntered` for `%d`, `ArgPassR.ofEntered` for `%s`, the guards kept by the entry). -/
theorem shift_call_of (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some mvMod.f0) (d s : Ptr)
    (n : BitVec 64) (tys : List Ty) (s₀ : St) (F : LProp)
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    (hbody : LTriple stL (runBM (fnBody {} mdl (Module.call {} mdl) g mvMod.f0)
        (0, (args (shArg d s₀ 0) (shArg s s₀ 1) n).toArray))
      (fun _ st _ r => ShInv g s₀ (shArg d s₀ 0) (shArg s s₀ 1) n.toNat st ∧ F r) Q
      (fun _ _ _ _ => False) DivPost.total) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args d s n, tys, {}⟩)
      (fun _ st _ r => (st = s₀ ∧ ShPre g d s n.toNat st) ∧ F r) Q
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_of_body (cfg := {}) (A := fun st => st = s₀ ∧ ShPre g d s n.toNat st) hg
    rfl (fun st ⟨_, h⟩ => ⟨NorecOK.of_not_mem h.inact,
      .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta (AccessOK.meta_isSome h.wr) rfl rfl rfl rfl))
      (.cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta (AccessOK.meta_isSome h.rd) rfl rfl rfl rfl))
      (.cons (Or.inl rfl) (.nil _ _))), trivial⟩) fun st ⟨hs, h⟩ => ?_
  subst hs
  have hd0 : d.blk ≠ 0 := h.wr.1
  have hs0 : s.blk ≠ 0 := h.rd.1
  have hroot : rootsNeeded {} mvMod.f0 {} (args d s n) = true := by root_simp [hd0]
  have he := EnteredR.enter (f := g) st hroot
  have hm : (enterR {} g mvMod.f0 {} (args d s n) st).2.mem.blocks = st.mem.blocks := by
    rw [enterR_mem]; rfl
  have hacts : ∀ c ∈ st.acts, c ∈ shActs st := fun c hc => List.mem_cons_of_mem _ hc
  have hgl := globOf_blocks_congr hm
  have hρ : (enterR {} g mvMod.f0 {} (args d s n) st).1.toArray =
      (args (shArg d st 0) (shArg s st 1) n).toArray := by
    rw [enterR_of_rooted (f := g) st hroot]; simp only [shift_rootVals d s hd0 hs0 n st]
  rw [hρ]
  exact hbody.pre fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs ▸ ⟨InCallG.enter he hm,
    ArgNoteR.ofEntered he h.passD hacts rfl rfl (by root_simp [hd0, hs0]),
    ArgPassR.ofEntered he h.passS hacts rfl rfl (by root_simp [hd0, hs0]),
    AccessOK.congr (AccessOK.sub_at h.rd (d := 0) rfl rfl (Nat.le_of_eq (Nat.zero_add _))) hgl,
    AccessOK.congr (AccessOK.sub_at h.wr (d := 0) rfl rfl (Nat.le_of_eq (Nat.zero_add _))) hgl⟩, hr⟩

/-- **`shift`'s call over owned memory** (`shift_call_of`, `shift_body`): from a caller state `s₀`
that gives `ShPre`, `n ≠ 0` bytes moved from `s` to `d`, two pointers into the array `bs` owned in
full at `q`, at offsets `ds` and `dd`; after, the array holds `moveBytes bs dd ds n` and the
caller's stack and global part's blocks are kept (`KeptG`); no UB, the call returns. -/
theorem shift_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some mvMod.f0) (q d s : Ptr)
    (bs : List Byte) (dd ds : Nat) (n : BitVec 64) (hn : n.toNat ≠ 0) (hdb : d.blk = q.blk)
    (hdo : d.off.toNat = q.off.toNat + dd) (hsb : s.blk = q.blk)
    (hso : s.off.toNat = q.off.toNat + ds) (hd : dd + n.toNat ≤ bs.length)
    (hs : ds + n.toNat ≤ bs.length) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args d s n, tys, {}⟩)
      (fun _ st _ r => (st = s₀ ∧ ShPre g d s n.toNat st) ∧ ownArr q Perm.full bs r)
      (fun v _ st _ r => (v = .ret .unit ∧ KeptG s₀ st) ∧
        ownArr q Perm.full (moveBytes bs dd ds n.toNat) r)
      (fun _ _ _ _ => False) DivPost.total :=
  shift_call_of mdl g hg d s n tys s₀ _
    (shift_body mdl g s₀ q _ _ bs dd ds n hn hdb hdo hsb hso hd hs)

/-- **`shift`'s call, total correctness, whole state**: from a caller state where `shift` is not
active, whose activations let a write through `d` and a read through `s` pass
(`StG.CallerPasses`), whose memory is well formed (`Mem.Wf`), with `q` holding the bytes `xs` as
loads see them (`IntArr`, `i8`), writable at alignment 1 (`AccessOK`) and holding no fragment of a
parameter-based pointer (`NoArgFrag`), and `d`, `s` at `dd`, `ds` bytes past `q` with `n ≠ 0` bytes
inside `xs` from each, the call returns and keeps the caller's stack and blocks (`KeptG`); no run
has UB or diverges. The two ranges may overlap. -/
theorem shift_ok (q d s : Ptr) (xs : List (BitVec 8)) (dd ds : Nat) (n : BitVec 64)
    (hn : n.toNat ≠ 0) (hdb : d.blk = q.blk) (hdo : d.off.toNat = q.off.toNat + dd)
    (hsb : s.blk = q.blk) (hso : s.off.toNat = q.off.toNat + ds) (hd : dd + n.toNat ≤ xs.length)
    (hs : ds + n.toNat ≤ xs.length) (tys : List Ty) (s₀ : St) :
    ⦃fun _ st _ => st = s₀ ∧ 0 ∉ st.active ∧ (st.CallerPasses d true ∧ st.CallerPasses s false) ∧
      IntArr st.mem 8 1 1 q xs ∧ AccessOK (globOf st.mem) q xs.length 1 .write ∧
      NoArgFrag (storedBytes st.mem q xs.length) ∧ st.mem.Wf⦄
      Module.call {} mvMod ⟨.fn 0, args d s n, tys, {}⟩
    ⦃fun r _ st _ => r = .ret .unit ∧ KeptG s₀ st; ET⦄ := by
  have hL : (storedBytes s₀.mem q (xs.length * (Ty.int 8).storeSize)).length = xs.length := by
    simp [storedBytes, Ty.storeSize_int]
  refine triple_of_ltripleL_pure (shift_local mvMod 0 rfl q d s _ dd ds n hn hdb hdo hsb hso
      (by rw [hL]; exact hd) (by rw [hL]; exact hs) tys s₀)
    (fun _ st _ ⟨hst, hna, ⟨hpd, hps⟩, harr, hwr, hf, hw⟩ => ?_)
    (fun _ _ _ _ _ _ _ _ h => h)
  subst hst
  have hne : 0 < xs.length := by omega
  refine ⟨hw, ⟨rfl, hna, hpd, hps, AccessOK.sub_at (accessOK_read_of_write hwr) hsb hso hs,
    AccessOK.sub_at hwr hdb hdo hd⟩, ?_⟩
  exact (own_storedInts_of_intArr (wd := 8) (by decide) harr hne
    (by simpa [Ty.storeSize_int] using hf)).1

/-- **`shift_safe`** (the card's target; docs: termination and progress, "The safety claims"): for
`d` and `s` at `dd` and `ds` bytes into the bytes `xs` at `q`, writable at alignment 1 in a
well-formed memory, `n ≠ 0` bytes inside `xs` from each (the ranges may overlap), from a caller
that lets the write through `d` and the read through `s` pass, the call of `shift` has no UB at any
oracle (`mustprogress` and `willreturn` included), never ends `unsupported` or `illFormed`, and
never exits or traps; by `shift_ok` and `safeCallAt_of_wp_total`. Stated as `SafeCallStrip`, the
claim for the binary built without the module's alias metadata (`strip`): `shift`'s own text
carries no `!tbaa`, but the module's table has statements (`main`'s loads), so the claim with it
(`SafeCall`) waits for the alias judgement's proof rules (`SafeCall.of_strip` asks a table without
statements). -/
theorem shift_safe (q d s : Ptr) (xs : List (BitVec 8)) (dd ds : Nat) (n : BitVec 64)
    (hn : n.toNat ≠ 0) (hdb : d.blk = q.blk) (hdo : d.off.toNat = q.off.toNat + dd)
    (hsb : s.blk = q.blk) (hso : s.off.toNat = q.off.toNat + ds) (hd : dd + n.toNat ≤ xs.length)
    (hs : ds + n.toNat ≤ xs.length) (tys : List Ty) (s₀ : St) (hna : 0 ∉ s₀.active)
    (hpd : s₀.CallerPasses d true) (hps : s₀.CallerPasses s false)
    (harr : IntArr s₀.mem 8 1 1 q xs) (hwr : AccessOK (globOf s₀.mem) q xs.length 1 .write)
    (hf : NoArgFrag (storedBytes s₀.mem q xs.length)) (hw : s₀.mem.Wf) :
    SafeCallStrip mvMod ⟨.fn 0, args d s n, tys, {}⟩ s₀ := by
  apply safeCallAt_of_wp_total
  intro o
  exact Memory.wp_mono (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h.elim)
    ((shift_ok (w := w) q d s xs dd ds n hn hdb hdo hsb hso hd hs tys s₀).le_wp o s₀ []
      ⟨rfl, hna, ⟨hpd, hps⟩, harr, hwr, hf, hw⟩)

/-- **Witness**, the index side: `main`'s call `shift(buf + 1, buf, 6)` on its 8 bytes meets
`shift_safe`'s range hypotheses (`dd = 1`, `ds = 0`, `n = 6`). -/
theorem main_call_ranges : (6#64).toNat ≠ 0 ∧ 1 + (6#64).toNat ≤ 8 ∧ 0 + (6#64).toNat ≤ 8 := by
  decide

end

end CaseStudies.F2.Memmove
