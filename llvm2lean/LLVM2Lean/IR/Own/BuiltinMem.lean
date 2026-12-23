import LLVM2Lean.IR.Own.BuiltinStr
import LLVM2Lean.IR.Memory.Model.Bulk
import LLVM2Lean.IR.Memory.Model.Effects
import LLVM2Lean.IR.Own.PolicyCall
import LLVM2Lean.IR.Own.Pop

/-!
# `memcpy` and the string copies, called, over owned memory

The C library's `memcpy` (`Libc.Fn.memcpy`, C17 7.24.2.1) checks both areas as accesses of the
caller's (`Libc.cArea`: valid pointers even for `n = 0`, alive objects, the effect check), makes an
overlap UB, and copies the bytes (the memory's `memcpy`, `Op.memcpy`).

**The copy's local specification** (`memcpy_localG`): the destination's `n` cells owned in full,
whatever they hold (`ownOut`), and the source's bytes `bs` owned at any permission (`ownArr`),
both in readable (writable) ranges; after, the destination holds `bs` (`ownArr … Perm.full bs`)
and the source is unchanged. Owning both records separately puts the two areas in different blocks
(a full record excludes any other share), so the copy never overlaps, in the block or in the
address space (`Mem.Placed`: alive blocks are disjoint).

**The call** (`ltripleL_call_memcpy`): the built-in's steps (`ltripleL_call_builtin`), with its
checks decided on the literal module and the two accesses allowed by every live activation
(`MemcpyArgsOK`: the caller's `memory(...)` as `StG.passesPtr`, stricter than
`checkEffect`; docs: attributes and operand bundles, "The effect check").

**The string copies.** `strcpy` (`ltripleL_call_strcpy`) reads its source to its NUL, checks the
destination, applies the `captures` bar to the bytes the NUL scan read, then copies the string and
its NUL as `memcpy` does (`ltripleL_copyArea_own`). `strncpy` reads its source to its NUL or `n`
bytes. When the source's `n` bytes hold no NUL before the last one (`ltripleL_call_strncpy`,
`readCStrN_of_own`), the write is the same verbatim copy. When the string and its NUL are shorter
than `n` (`ltripleL_call_strncpy_pad`), the write is one store of the bytes read and the NULs
(`Libc.storeBytes`), whose rule `ltripleL_storeBytes_own` turns owned cells into the bytes stored
as integers. The bar is discharged from ownership: owned integer bytes are no fragment of a pointer
(`ltripleL_barCheck_own`); the copy moves bytes verbatim and is exempt. All are built from the
call's generic rule (`ltripleL_call_builtin_of`); the destination's record owned in full puts the
source in another block, so no overlap.

**`strcat`** (`ltripleL_call_strcat`) owns its destination as `L` cells whatever they hold, the
first `|xs| + 1` holding the string `xs` and its NUL (`StrAt`). The destination's string is read
from that prefix, seen as owned bytes (`ownOut_eq_strAt`). The source's string and its NUL are
copied into the sub-range from the old NUL (`ownOut_split_sub`, `ltripleL_copyArea_own`). After,
the cells hold `catCells`: `xs ++ ys` and its NUL, the rest unchanged (`catCells_own`), again a
destination for `strcat` (`strAt_catCells`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-- The bytes an owned array holds, read back: the array. -/
theorem readOwned_arrCells (q : Ptr) (bs : List Byte) :
    readOwned q bs.length (arrCells q bs) .alive = bs := by
  apply List.ext_getElem
  · simp [readOwned]
  · intro i h1 h2
    simp [readOwned, arrCells, List.getElem?_eq_getElem h2]

/-- **`memcpy` between owned areas** (`Op.memcpy`), `n ≠ 0` bytes: the destination's cells in full,
whatever they hold, and the source's bytes `bs` at any permission, both records alive (in
different blocks, as their separate ownership forces); after, the destination holds `bs`, the
source is unchanged; the global part is unchanged; no failure. -/
theorem memcpy_localG (d s : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte) (bs : List Byte)
    (hl : bs.length ≠ 0) :
    LocalG Mem (Op.memcpy (.val d) (.val s) bs.length)
      (fun g => AccessOK g s bs.length 1 .read ∧ AccessOK g d bs.length 1 .write)
      (ownOut d bs.length f ∗ ownArr s π bs)
      (fun _ => ownArr d Perm.full bs ∗ ownArr s π bs)
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec_w
  intro m b c hwf hG hj hb
  obtain ⟨b₁, b₂, hjb, hd, hs⟩ := hb
  have hne : d.blk ≠ s.blk := by
    intro he
    have h1 := hjb.2 d.blk
    rw [hd.2.2.1, he, hs.2.2.1] at h1
    exact EJoin.full_excl h1
  have hbd : ∀ l, cellsIn d.blk d.off.toNat bs.length l → b.cells l = some (Perm.full, f l) :=
    fun l hl' => by
      have h1 := hjb.1 l
      rw [hd.1 l hl', hs.2.1 l (fun h => hne (hl'.1.symm.trans h.1))] at h1
      exact EJoin.none_right.mp h1
  have hbs : ∀ l, cellsIn s.blk s.off.toNat bs.length l →
      b.cells l = some (π, arrCells s bs l) := fun l hl' => by
    have h1 := hjb.1 l
    rw [hs.1 l hl', hd.2.1 l (fun h => hne (h.1.symm.trans hl'.1))] at h1
    exact EJoin.none_left.mp h1
  have hrd : b.recs d.blk = some (Perm.full, .alive) := by
    have h1 := hjb.2 d.blk
    rw [hd.2.2.1, hs.2.2.2 d.blk hne] at h1
    exact EJoin.none_right.mp h1
  have hrs : b.recs s.blk = some (π, .alive) := by
    have h1 := hjb.2 s.blk
    rw [hs.2.2.1, hd.2.2.2 s.blk (Ne.symm hne)] at h1
    exact EJoin.none_left.mp h1
  have his : infoOf m s.blk = some .alive := Res.info_of_join hj hrs
  have hid : infoOf m d.blk = some .alive := Res.info_of_join hj hrd
  obtain ⟨ks, hksm, hks, hcks⟩ := check_of_guard hG.1 his (by decide) (fun h => nomatch h)
  obtain ⟨kd, hkdm, hkd, hckd⟩ := check_of_guard hG.2 hid (by decide) (fun _ => rfl)
  have hbytes : m.bytesOf ks s bs.length = bs := by
    conv => rhs; rw [← readOwned_arrCells s bs]
    simp only [Mem.bytesOf, readOwned, hks]
    simp only [Mem.readBytes, ite_false, reduceCtorEq]
    apply List.map_congr_left
    intro i hi'
    have hin : cellsIn s.blk s.off.toNat bs.length (s.blk, s.off.toNat + i) :=
      ⟨rfl, Nat.le_add_right _ _, by have := List.mem_range.mp hi'; show _ < _; omega⟩
    simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?,
      contents_of_cellOf (Res.cell_of_join hj (hbs _ hin))]
  have hsz : ∀ {q : Ptr} {k : BlockMeta} {acc : Mem.Access},
      AccessOK (globOf m) q bs.length 1 acc → m.meta? q.blk = some k →
      q.off.toNat + bs.length ≤ k.size := by
    intro q k acc h hk
    obtain ⟨-, kg, hkg, -, -, hs', -⟩ := h
    simp only [globOf, Array.getElem?_map] at hkg
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hkg
    have : k' = k := Option.some.inj ((show m.meta? q.blk = some k' from hk').symm.trans hk)
    subst this
    exact hs'
  have hns := hsz hG.1 hksm
  have hnd := hsz hG.2 hkdm
  have hno : ¬ Mem.addrOverlap ks kd d s bs.length := by
    have hdis := hwf.placed.disjoint s.blk d.blk ks kd (Ne.symm hne) hksm hkdm
      (by rw [hks]) (by rw [hkd])
    unfold Mem.addrOverlap Layout.Disjoint at *
    simp only [BlockMeta.range, Layout.Range.stop] at hdis
    omega
  have hrun : MemModel.run (μ := Mem) (Op.memcpy (.val d) (.val s) bs.length) m =
      .ok ((), m.writeBytes d.blk d.off.toNat bs) := by
    show unitAns (m.memcpy (.val d) (.val s) bs.length) = _
    unfold Mem.memcpy
    simp only [hl, ↓reduceIte, Mem.deref, bind, Except.bind, Mem.copySrc_of_ok hcks, hckd, hne,
      false_and, hno, pure, Except.pure, hbytes]
    rfl
  have hfp : MemModel.fp (μ := Mem) (Op.memcpy (.val d) (.val s) bs.length) m = _ :=
    fp_memcpy_val hl
  have hw : ∀ l, (MemModel.fp (μ := Mem) (Op.memcpy (.val d) (.val s) bs.length) m).wcells l →
      (cell? m l).isSome → Full (b₁.cells l) := fun l hl' _ => by
    rw [hfp] at hl'; exact ⟨f l, hd.1 l hl'.1⟩
  have hwr : ∀ k, (MemModel.fp (μ := Mem) (Op.memcpy (.val d) (.val s) bs.length) m).wrecs k →
      (info? m k).isSome → Full (b₁.recs k) := fun k hk' _ => by
    rw [hfp] at hk'; exact hk'.elim
  refine ⟨fun l hl' hs' => ?_, fun k hk' hs' => ?_, ?_⟩
  · rw [hfp] at hl'; exact ⟨f l, hbd l hl'.1⟩
  · rw [hfp] at hk'; exact hk'.elim
  · rw [hrun]
    refine ⟨rfl, b₁.after m (m.writeBytes d.blk d.off.toNat bs), b₂,
      (frame_after_join_w hwf hrun hjb.comm hj hw hwr).comm, ?_, hs⟩
    refine blockPt_after hd (fun l => cellOf_writeBytes_isSome _ _ _ _ l)
      (fun k => by simp [infoOf, Mem.meta?_writeBytes]) (fun l hl' => ?_)
      (by simp only [infoOf, Mem.meta?_writeBytes]; exact hid)
    have hc : cellOf m l = some (f l) := Res.cell_of_join hj (hbd l hl')
    rw [cellOf_writeBytes_in hl' (by rw [hc]; rfl)]
    rfl

/-- `llvm.memmove`'s `memmove` (`memWrite`) is the generic memory operation. -/
theorem memWrite_memmove (d s : PPtr) (n : Nat) :
    (memWrite (·.memmove d s n) : M Unit) = memOp stL id (Op.memmove d s n) :=
  memWrite_eq _ _ fun _ => rfl

/-- `llvm.memset`'s `memset` (`memWrite`) is the generic memory operation. -/
theorem memWrite_memset (d : PPtr) (v : PVal 8) (n : Nat) :
    (memWrite (·.memset d v n) : M Unit) = memOp stL id (Op.memset d v n) :=
  memWrite_eq _ _ fun _ => rfl

/-- `Inst.exec`'s and the built-ins' `memcpy` (`memWrite`) is the generic memory operation. -/
theorem memWrite_memcpy (d s : PPtr) (n : Nat) :
    (memWrite (·.memcpy d s n) : M Unit) = memOp stL id (Op.memcpy d s n) :=
  SemM.ext fun o st => by
    rw [run_memWrite, run_memOp]
    have hrun : MemModel.run (μ := Mem) (Op.memcpy d s n) (stL.get st) =
        unitAns (st.mem.memcpy d s n) := rfl
    rw [hrun]
    cases st.mem.memcpy d s n <;> rfl

/-- **A state that differs from `t` only in its memory** stays so when the memory changes. -/
theorem memIndep_memOnly (t : St) : MemIndep stL (fun _ s _ => MemOnly t s : Assn St Event) :=
  fun _ s _ m h => by
    unfold MemOnly at h ⊢
    show t.setMem m = s.setMem m
    rw [← h]; rfl

end

/-! ## The built-in's steps -/

section
variable [Who]

/-- **What `memcpy` of `n` bytes from `src` to `dst` asks of the state**: the source readable and
the destination writable (`AccessOK`), `n` an `i64`, and both accesses let through unchanged by
every live activation (`StG.passesPtr`), the caller's `memory(...)` among them
(docs: attributes and operand bundles, "The effect check"). `StG.passesPtr` is stricter than
`checkEffect`: it excludes a caller stack with an activation that tracks its writes
(`memory(write)`, `argmem: write`, a `writeonly` parameter, on a block it does not exempt), whose
check notes the write (`StG.admitsWritePtr`) or masks the read, where the semantics goes on. -/
def MemcpyArgsOK (dst src : Ptr) (n : Nat) (s : St) : Prop :=
  AccessOK (globOf s.mem) src n 1 .read ∧ AccessOK (globOf s.mem) dst n 1 .write ∧ n < 2 ^ 64 ∧
    s.passesPtr src false = true ∧ s.passesPtr dst true = true

/-- **An integer parameter the built-in's argument check passes on any defined integer**: its
declared attributes, as the built-in checks them, are `plain` (`noundef` at most) and ask no
`range`. Decided on the literal declaration (by `rfl`). -/
def intParamOK (a : ParamAttrs) : Bool :=
  ({ Libc.builtinChecks a with range := none } : ParamAttrs).plain &&
    (Libc.builtinChecks a).range.isNone

end

section
variable {w : Who}

/-- The block of an accessible range exists. -/
theorem AccessOK.meta_isSome {m : Mem} {q : Ptr} {n a : Nat} {acc : Mem.Access}
    (h : AccessOK (globOf m) q n a acc) : (m.meta? q.blk).isSome = true := by
  obtain ⟨-, kg, hkg, -⟩ := h
  simp only [globOf, Array.getElem?_map] at hkg
  obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp hkg
  exact Option.isSome_iff_exists.mpr ⟨k, hk⟩

/-- The block of an owned range is alive. -/
theorem blockPt_alive {m : Mem} {b c : MemInst.LRes} {S : BlockId × Nat → Prop} {p q : Perm}
    {f : BlockId × Nat → Option Byte} {blk : BlockId} (hj : InView c b m)
    (hb : blockPt S p f blk q .alive b) : ∃ k, m.meta? blk = some k ∧ k.live = .alive := by
  have hi : infoOf m blk = some .alive := Res.info_of_join hj hb.2.2.1
  cases hk : m.meta? blk with
  | none => simp [infoOf, hk] at hi
  | some k => exact ⟨k, rfl, by simpa [infoOf, hk] using hi⟩

/-- **A writer's relation from a step that changed only the memory, keeping its global part**:
`KeptG`. -/
theorem keptG_of_memOnly {s₀ s : St} (h : MemOnly s₀ s) (hg : globOf s.mem = globOf s₀.mem) :
    KeptG s₀ s := by
  unfold MemOnly at h
  rw [← h]
  have hf : s.mem.frames = s₀.mem.frames := congrArg Glob.frames hg
  have hu : s.mem.used = s₀.mem.used := congrArg Glob.used hg
  exact ⟨⟨⟨hf, rfl, rfl, id, hu, rfl⟩, Nat.le_refl _⟩, congrArg Glob.blocks hg⟩

/-- **A writer's relation from a step that changed only the memory and the oracle counters,
keeping its global part**: `KeptG` (`keptG_of_memOnly` for a built-in that reads an oracle). -/
theorem keptG_of_memTicksOnly {s₀ s : St} (h : MemTicksOnly s₀ s)
    (hg : globOf s.mem = globOf s₀.mem) : KeptG s₀ s := by
  unfold MemTicksOnly at h
  rw [← h]
  have hf : s.mem.frames = s₀.mem.frames := congrArg Glob.frames hg
  have hu : s.mem.used = s₀.mem.used := congrArg Glob.used hg
  exact ⟨⟨⟨hf, rfl, rfl, id, hu, rfl⟩, Nat.le_refl _⟩, congrArg Glob.blocks hg⟩

/-- A defined integer argument at a parameter of `intParamOK` attributes passes the built-in's check
unchanged. -/
theorem run_checkAttrs_intParam {a : ParamAttrs} (ha : intParamOK a = true) {wd : Nat}
    (x : BitVec wd) (o : Orc) (s : St) :
    (checkAttrs "library call argument" (Libc.builtinChecks a) (.int wd (.val x)) : M Val).run o s =
      .ret [] (.ok (.int wd (.val x)), s) := by
  simp only [intParamOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
  exact run_checkAttrs_int _ ha.1 x (by rw [ha.2]; rfl) o s

/-- **`Libc.cArea`, passing**: a pointer with provenance whose access of `n` bytes the memory's
check lets through, not to an object whose lifetime ended, and, for `n ≠ 0`, an effect check that
lets it pass (`StG.passesPtr`): the pointer, nothing masked, no `initializes` byte; the state
unchanged, no event. -/
theorem run_cArea {q : Ptr} {n : Nat} {acc : Mem.Access} {o : Orc} {s : St} {k : BlockMeta}
    (hck : s.mem.check q n 1 acc = .ok k) (hlv : k.live ≠ .dead)
    (hp : s.passesPtr q (acc == .write) = true) :
    (Libc.cArea (.ptr (.val q)) n acc : M (Ptr × List Nat × Option InitPz)).run o s =
      .ret [] (.ok (q, [], none), s) := by
  -- The block is neither hidden nor reused (the check passed), so `cArea`'s liveness, with the
  -- reuse set aside, is the memory's.
  obtain ⟨-, hk, -, hhk, hw, -, -, -, hr⟩ := Mem.check_eq_ok_iff.mp hck
  have hr' : s.mem.reused k = false := by
    cases acc with
    | read => exact hr rfl
    | write => exact Mem.reused_of_live_ne (by rw [(hw rfl).1]; decide)
  have hlv' : s.mem.livenessOf q.blk = ⟨k.live, false, false, k.noModRef⟩ := by
    simp [Mem.livenessOf, hk, hhk, hr']
  have hrec : Mem.checkRec (s.mem.fixedOf q.blk) ⟨k.live, false, false, k.noModRef⟩ q n 1 acc =
      .ok (k.fixed, ⟨k.live, false, false, k.noModRef⟩) := by
    have h := Mem.check_map_eq s.mem q n 1 acc
    rw [hck, hlv'] at h
    simpa [Except.map, hhk, hr'] using h.symm
  have hrecC : Mem.checkRecC (s.mem.fixedOf q.blk) ⟨k.live, false, false, k.noModRef⟩ q n 1 acc =
      .ok (k.fixed, ⟨k.live, false, false, k.noModRef⟩) := Mem.checkRecC_eq_ok.mpr hrec
  unfold Libc.cArea
  simp only [Val.asPtr_ptr, pure_bind, Mem.deref, liftExcept_ok]
  rw [run_bind_ok (run_access_fixedOf _ _ _)]
  simp only [T.prepend_nil]
  rw [run_bind_ok (run_access_liveOf _ _ _)]
  simp only [T.prepend_nil, hlv', Bool.false_eq_true, false_and, ↓reduceIte, hrecC,
    liftExcept_ok, pure_bind, beq_iff_eq, hlv]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]; rfl
  · simp only [hn, ↓reduceIte]
    cases acc with
    | write =>
      simp only [↓reduceIte, discard, LawfulFunctor.map_const, Function.comp_apply,
        map_eq_pure_bind, bind_assoc, pure_bind]
      rw [run_bind_ok (checkEffect_passesPtr_run n true o s hp), T.prepend_nil]
      rfl
    | read =>
      simp only [reduceCtorEq, ↓reduceIte] at hp ⊢
      have hr := checkEffect_passesPtr_run n false o s hp
      have hz := unmarkedInits_of_run_nil hr
      unfold checkRead
      simp only [bind_assoc]
      rw [M.run_get_bind, run_bind_ok (checkEffect_defer_of_ok true hr), T.prepend_nil,
        readInits_of_run_ok hr, hz]
      rfl

/-- The interpreter's bulk cap lets `n` bytes through. -/
theorem run_bulkGuard {cfg : SemCfg} {what : String} {n : Nat} {o : Orc} {s : St}
    (h : cfg.bulkLimit.any (· < n) = false) :
    (Libc.bulkGuard cfg what n : M Unit).run o s = .ret [] (.ok (), s) := by
  simp [Libc.bulkGuard, h]

end

/-! ## `memcpy`, called -/

section
variable {w : Who}

/-- **`memcpy`, called**, over owned memory, total: for a declaration of the module that is the
built-in `memcpy` (`hd`, `hf`), whose static checks pass at the call site (`callOK`; the arguments'
declared attributes `ptrParamOK`, `ptrParamOK`, `intParamOK`; the built-in's own `memory(...)`
letting a read and a write pass, `envPasses`; all decided on the literal module), a copy of
`n = |bs|` bytes, `n ≠ 0` (`hn`: the copy of no byte, which still asks valid pointers, is not
covered), the interpreter's bulk cap allowing it (none in the reference semantics), from a caller
state `s₀` where both accesses are let through unchanged by every live activation
(`MemcpyArgsOK`: stricter than `checkEffect`, it excludes an activation that tracks its writes),
with the destination's `n` cells owned in full whatever they hold and the source's bytes `bs` owned
at any permission, the two areas in different blocks (the destination block's record is owned in
full, `ownOut`, which excludes a source in the same block), the call returns `dst`, the destination
holds `bs`, the source is unchanged, and the caller keeps its stack and its blocks' records
(`KeptG`); no UB, no divergence. Any other owned memory passes the call (the frame rule). -/
theorem ltripleL_call_memcpy {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some .memcpy) {site : FnAttrs}
    (hok : callOK .memcpy dc site = true) (hp0 : ptrParamOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : ptrParamOK (paramAt dc.paramAttrs 1) = true)
    (hp2 : intParamOK (paramAt dc.paramAttrs 2) = true)
    (henR : envPasses (dc.attrs.meet site) false = true)
    (henW : envPasses (dc.attrs.meet site) true = true) (dst src : Ptr) (π : Perm)
    (f : BlockId × Nat → Option Byte) (bs : List Byte) (hn : bs.length ≠ 0)
    (hbulk : cfg.bulkLimit.any (· < bs.length) = false) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val dst), .ptr (.val src),
        .int 64 (.val (BitVec.ofNat 64 bs.length))], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ MemcpyArgsOK dst src bs.length s) ∧
        (ownOut dst bs.length f ∗ ownArr src π bs) r)
      (fun v _ s _ r => (v = .ret (.ptr (.val dst)) ∧ KeptG s₀ s) ∧
        (ownArr dst Perm.full bs ∗ ownArr src π bs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_builtin hd hf rfl
    (A := fun as _ s _ r => (as = [.ptr (.val dst), .ptr (.val src),
        .int 64 (.val (BitVec.ofNat 64 bs.length))] ∧ s = s₀ ∧ MemcpyArgsOK dst src bs.length s₀) ∧
      (ownOut dst bs.length f ∗ ownArr src π bs) r)
    (B := fun _ v _ s _ r => (v = .ptr (.val dst) ∧ KeptG s₀ s) ∧
      (ownArr dst Perm.full bs ∗ ownArr src π bs) r) ?_
    (fun _ _ _ _ _ _ => callOK.pending hok rfl _ _ _ _ _) (fun as => ?_) (fun as v => ?_)
  · refine ltripleL_of_run (fun s => s = s₀ ∧ MemcpyArgsOK dst src bs.length s)
      (fun as s => as = [.ptr (.val dst), .ptr (.val src),
        .int 64 (.val (BitVec.ofNat 64 bs.length))] ∧ s = s₀ ∧ MemcpyArgsOK dst src bs.length s₀)
      (fun o s ⟨hs, hc⟩ => ⟨_, s, run_prelude ?_ rfl (callOK.prelude hok _ _ _)
        (kindExcluded?_of_none _ rfl rfl), rfl, rfl, hs, hs ▸ hc⟩) _ _ _
    refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [envOf, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact run_checkAttrs_ptrParam hp0 dst o s (AccessOK.meta_isSome hc.2.1)
    · exact run_checkAttrs_ptrParam hp1 src o s (AccessOK.meta_isSome hc.1)
    · exact run_checkAttrs_intParam hp2 _ o s
  · refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun has => ?_
    subst has
    refine ltripleL_pure_of (fun _ _ _ _ h => h.1.2.2) fun hc => ?_
    let e := envOf d dc [.ptr (.val dst), .ptr (.val src),
      .int 64 (.val (BitVec.ofNat 64 bs.length))] tys site
    let t := pushEnv e s₀
    have hx : LTriple stL (Libc.exec cfg m .memcpy e dc [.ptr (.val dst), .ptr (.val src),
          .int 64 (.val (BitVec.ofNat 64 bs.length))] : M Libc.Res)
        (fun _ s _ r => s = t ∧ (ownOut dst bs.length f ∗ ownArr src π bs) r)
        (fun v _ s _ r => (v = .ret (.ptr (.val dst)) ∧ MemOnly t s ∧
          globOf s.mem = globOf s₀.mem) ∧ (ownArr dst Perm.full bs ∗ ownArr src π bs) r)
        (fun _ _ _ _ => False) DivPost.total := by
      refine ltripleL_fact_of_own (fun s => (∃ k, s.mem.meta? dst.blk = some k ∧ k.live = .alive) ∧
        (∃ k, s.mem.meta? src.blk = some k ∧ k.live = .alive) ∧ dst.blk ≠ src.blk)
        (fun s c b _ hj hb _ => ?_) ?_
      · obtain ⟨b₁, b₂, hjb, hd', hs'⟩ := hb
        obtain ⟨c₁, hc₁⟩ := (ViewPart.split hjb ⟨c, hj⟩).1
        obtain ⟨c₂, hc₂⟩ := (ViewPart.split hjb ⟨c, hj⟩).2
        refine ⟨blockPt_alive hc₁ hd', blockPt_alive hc₂ hs', fun he => ?_⟩
        have h2 := hjb.2 dst.blk
        rw [hd'.2.2.1, he, hs'.2.2.1] at h2
        exact EJoin.full_excl h2
      refine ltripleL_pure_of (φ := (∃ k, t.mem.meta? dst.blk = some k ∧ k.live = .alive) ∧
          (∃ k, t.mem.meta? src.blk = some k ∧ k.live = .alive) ∧ dst.blk ≠ src.blk)
        (fun _ s _ _ ⟨⟨hs, hφ⟩, _⟩ => by subst hs; exact hφ)
        fun ⟨⟨kd, hkd, hkdl⟩, ⟨ks, hks, hksl⟩, hne⟩ => ?_
      refine LTriple.pre (P := fun _ s _ r => s = t ∧ (ownOut dst bs.length f ∗ ownArr src π bs) r)
        ?_ fun _ _ _ _ ⟨⟨hs, _⟩, hr⟩ => ⟨hs, hr⟩
      have hmem : t.mem = s₀.mem := rfl
      have hcs : t.mem.check src bs.length 1 .read = .ok ks := by
        obtain ⟨k', hk', -, hck⟩ := check_of_guard (m := t.mem) (lv := .alive) hc.1
          (by simp [infoOf, hks, hksl]) (by decide) (fun h => nomatch h)
        rw [hks] at hk'; cases hk'; exact hck
      have hcd : t.mem.check dst bs.length 1 .write = .ok kd := by
        obtain ⟨k', hk', -, hck⟩ := check_of_guard (m := t.mem) (lv := .alive) hc.2.1
          (by simp [infoOf, hkd, hkdl]) (by decide) (fun _ => rfl)
        rw [hkd] at hk'; cases hk'; exact hck
      simp only [Libc.exec, Libc.execString]
      refine LTriple.bind (ltripleL_of_run (fun s => s = t) (fun n s => n = bs.length ∧ s = t)
        (fun o s hs => ⟨bs.length, s, by
          simp only [Libc.natArg, Val.asInt]
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.2.2.1], rfl, rfl, hs⟩) _ _ _) fun n => ?_
      refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hn' => ?_
      subst hn'
      -- Both pointers have provenance: the order of the operands' checks is the plain one.
      simp only [Val.asPtr_ptr, pure_bind, Mem.deref]
      refine LTriple.bind (ltripleL_of_run (fun s => True ∧ s = t)
        (fun x s => x = (src, [], none) ∧ s = t) (fun o s ⟨_, hs⟩ => ⟨_, s, by
          subst hs
          exact run_cArea hcs (by rw [hksl]; decide) (passesPtr_pushEnv hc.2.2.2.1 henR),
          rfl, rfl, hs⟩) _ _ _) fun x => ?_
      refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hx' => ?_
      subst hx'
      refine LTriple.bind (ltripleL_of_run (fun s => (src, ([] : List Nat), (none : Option InitPz)) =
          (src, [], none) ∧ s = t)
        (fun x s => x = (dst, [], none) ∧ s = t) (fun o s ⟨_, hs⟩ => ⟨_, s, by
          subst hs
          exact run_cArea hcd (by rw [hkdl]; decide) (passesPtr_pushEnv hc.2.2.2.2 henW),
          rfl, rfl, hs⟩) _ _ _) fun y => ?_
      refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hy' => ?_
      subst hy'
      simp only [hne, false_and, and_false, ↓reduceIte, poisonInits_none, List.isEmpty_nil,
        pure_bind, hbulk, Bool.false_eq_true]
      refine LTriple.bind (ltripleL_of_run (fun s => True ∧ s = t) (fun _ s => s = t)
        (fun o s ⟨_, hs⟩ => ⟨(), s, run_bulkGuard hbulk, rfl, hs⟩) _ _ _) fun _ => ?_
      rw [access_mem, memAccess_copy]
      simp only [↓reduceIte]
      rw [memWrite_memcpy]
      refine LTriple.bind ((LTriple.memOpF (memcpy_localG dst src π f bs hn)
        (φ := fun g => (AccessOK g src bs.length 1 .read ∧ AccessOK g dst bs.length 1 .write) ∧
          g = globOf s₀.mem) (ψ := fun _ g => g = globOf s₀.mem)
        (F := fun _ s _ => MemOnly t s) (memIndep_memOnly t) (fun _ h => h.1)
        (fun _ _ _ hφ hg' => hg'.trans hφ.2) (fun _ he => he.elim) (QE := fun _ _ _ _ => False)
        (D := DivPost.total)).pre fun _ s _ _ ⟨hs, hr⟩ => by
          subst hs
          exact ⟨⟨⟨⟨hc.1, hc.2.1⟩, rfl⟩, MemOnly.refl _⟩, hr⟩) fun _ => ?_
      exact LTriple.ret fun _ s _ _ ⟨⟨hg, hM⟩, hr⟩ => ⟨⟨rfl, hM, hg⟩, hr⟩
    refine (ltripleL_withLimits _ _ _ s₀ (B := fun v => v = .ret (.ptr (.val dst)))
      (C := fun mm => globOf mm = globOf s₀.mem) hx fun v hv => by subst hv; rfl).conseq
      (fun _ _ _ _ ⟨⟨_, hs, _⟩, hr⟩ => ⟨hs, hr⟩)
      (fun v _ s _ _ ⟨⟨hv, hM, hg⟩, hr⟩ => Or.inl ⟨_, hv, ⟨rfl, keptG_of_memOnly hM hg⟩, hr⟩)
      (fun _ _ _ _ h => h)
  · exact ltripleL_of_run (fun s => v = .ptr (.val dst) ∧ KeptG s₀ s)
      (fun v' s => Ret.ret v' = .ret (.ptr (.val dst)) ∧ KeptG s₀ s)
      (fun o s ⟨hv, hs⟩ => ⟨v, s, run_builtinResult (callOK.result hok _ _ _), rfl, by rw [hv], hs⟩)
      _ _ _

end

/-! ## `strncpy`, the bounded read and the copy -/

section
variable {w : Who}

/-- **The bounded string read, byte by byte**: where the loads of the bytes `i < |ys|` from `q`
answer `ys`, and no byte but the last is zero, the read bounded by `|ys|` from byte `i` (with the
`i` bytes before it accumulated) answers all `|ys|` bytes, or the `|ys| - 1` before a final NUL. -/
theorem readCStrN_go_of_loads (m : Mem) (q : Ptr) (ys : List (BitVec 8))
    (hl : ∀ i (h : i < ys.length), m.load (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val ys[i])))
    (hnz : ∀ i (h : i < ys.length), i + 1 < ys.length → ys[i] ≠ 0#8) :
    ∀ (fuel i : Nat) (acc : Array UInt8), acc.size = i → i ≤ ys.length → ys.length < i + fuel →
      ∃ bs, Mem.readCStr.go m q ys.length fuel i acc = .ok bs ∧
        (bs.length = ys.length ∨ bs.length + 1 = ys.length)
  | 0, i, _, _, hi, hf => absurd hf (by omega)
  | fuel + 1, i, acc, hs, hi, hf => by
    unfold Mem.readCStr.go
    by_cases hle : ys.length ≤ i
    · simp only [hle, ↓reduceIte]
      exact ⟨_, rfl, Or.inl (by rw [Array.length_toList, hs]; omega)⟩
    · have hlt : i < ys.length := by omega
      simp only [hle, ↓reduceIte,
        show ({ q with off := q.off + BitVec.ofNat 64 i } : Ptr) = q.add i from rfl,
        Mem.loadU_of_load_int (hl i hlt)]
      by_cases h0 : ys[i] = 0
      · simp only [bind, Except.bind, h0, ↓reduceIte]
        have hlast : ¬ (i + 1 < ys.length) := fun h => hnz i hlt h h0
        exact ⟨_, rfl, Or.inr (by rw [Array.length_toList, hs]; omega)⟩
      · simp only [bind, Except.bind, h0, ↓reduceIte]
        exact readCStrN_go_of_loads m q ys hl hnz fuel (i + 1) _ (by simp [hs]) (by omega)
          (by omega)

/-- **The C string at `q` read to its NUL or `|ys|` bytes**, from its owner: the bytes `ys`, none
zero but perhaps the last, owned at any permission in a readable range (`RangeOK`), make the
memory's bounded string read answer bytes whose count, as the libraries count it
(`Libc.cStrBytes`), is `|ys|`: all of them, or those before a final NUL and the NUL. -/
theorem readCStrN_of_own {m : Mem} {b c : MemInst.LRes} (hwf : m.Wf) {q : Ptr} {π : Perm}
    {ys : List (BitVec 8)} (hn : ys.length ≠ 0)
    (hnz : ∀ i (h : i < ys.length), i + 1 < ys.length → ys[i] ≠ 0#8)
    (hG : RangeOK (globOf m) q ys.length) (hj : InView c b m) (hb : ownBytes q π ys b) :
    ∃ bs, m.readCStr (.val q) (some ys.length) = .ok bs ∧
      Libc.cStrBytes bs.length (some ys.length) = ys.length := by
  have hlenB : (intBytes 8 ys).length = ys.length := by
    rw [length_intBytes, show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one]
  have hi : infoOf m q.blk = some .alive := Res.info_of_join hj hb.2.2.1
  have hnw : q.off.toNat + ys.length < 2 ^ 64 := hG.2
  have hl : ∀ i (hlt : i < ys.length),
      m.load (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val ys[i])) := by
    intro i hlt
    have ho : (q.add i).off.toNat = q.off.toNat + i := Ptr.add_off_toNat q (by omega)
    have hd : i + (Ty.int 8).storeSize ≤ (intBytes 8 ys).length := by
      rw [hlenB]; exact hlt
    have hans : ∀ g, loadAns g (.int 8) (q.add i) (arrCells q (intBytes 8 ys)) .alive =
        .int 8 (.val ys[i]) := fun g => by
      have := loadAns_arr g (t := .int 8) (q := q) (bs := intBytes 8 ys)
        (d := i * (Ty.int 8).storeSize) (v := .int 8 (.val ys[i])) (by decide)
        (by simp [Ty.admits]) (by simpa using hd) (by rw [hlenB]; exact hnw)
        (by simpa using take_drop_intBytes ys hlt)
      simp only [show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one] at this
      exact this
    have hL := load_localG_sub (.int 8) (q.add i) 1 (by decide)
      (cellsIn q.blk q.off.toNat (intBytes 8 ys).length)
      (fun l ⟨h1, h2, h3⟩ => ⟨h1, by rw [ho] at h2; omega, by
        rw [ho] at h3; show l.2 < _; rw [hlenB]; exact Nat.lt_of_lt_of_le h3 (by
          show q.off.toNat + i + 1 ≤ _; omega)⟩)
      π π (arrCells q (intBytes 8 ys)) .alive (by decide)
    obtain ⟨v, m', hrun, ⟨-, hv⟩, -⟩ := hL.run_ok hwf
      ⟨hG.accessOK_byte (by omega), LoadOK.of_int_val (hans _)⟩ hj hb
    have hrun' : MemModel.run (μ := Mem) (Op.load {} (.int 8) (.val (q.add i)) 1) m =
        withMem m (m.loadU (.int 8) (.val (q.add i)) 1) := rfl
    rw [hrun'] at hrun
    apply Mem.load_of_loadU
    revert hrun
    cases hld : m.loadU (.int 8) (.val (q.add i)) 1 with
    | error e => intro h; cases h
    | ok v' =>
      intro h
      simp only [withMem, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [hv, hans]
  obtain ⟨k, hk, hkl, hck⟩ := check_of_guard (hG.accessOK_byte (i := 0) (by omega))
    hi (by decide) (fun h => nomatch h)
  have hq0 : q.add 0 = q := by simp [Ptr.add]
  rw [hq0] at hck hk
  have hsz : q.off.toNat + ys.length ≤ k.size := by
    obtain ⟨-, kg, hkg, -, -, hs, -⟩ := hG.1
    simp only [globOf, Array.getElem?_map] at hkg
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hkg
    have : k' = k := Option.some.inj ((show m.meta? q.blk = some k' from hk').symm.trans hk)
    subst this
    exact hs
  obtain ⟨bs, hbs, hlen⟩ :=
    readCStrN_go_of_loads m q ys hl hnz (k.size + 1) 0 #[] rfl (by omega) (by omega)
  refine ⟨bs, ?_, ?_⟩
  · unfold Mem.readCStr
    simp only [Mem.deref, bind, Except.bind, hck, hkl, hk, Option.map_some, Option.getD_some, reduceCtorEq, Mem.hiddenAt_of_check_ok hck, Bool.false_eq_true,
      ↓reduceIte]
    exact hbs
  · rcases hlen with h | h
    · simp [Libc.cStrBytes, h]
    · rw [← h]; simp [Libc.cStrBytes]

/-- **`Libc.cStr` bounded by `n` on a string the memory holds**, under an effect check that lets
the read pass (`StG.passesPtr`), the read counting `n ≠ 0` bytes: the bytes read, the state
unchanged, no event. -/
theorem run_cStrN_own {q : Ptr} {n : Nat} {o : Orc} {s : St} {bs : List UInt8}
    (hr : s.mem.readCStr (.val q) (some n) = .ok bs) (hc : Libc.cStrBytes bs.length (some n) = n)
    (hn : n ≠ 0) (hp : s.passesPtr q false = true) :
    (Libc.cStr (.val q) (some n) : M (List UInt8)).run o s = .ret [] (.ok bs, s) := by
  unfold Libc.cStr
  have h1 : (LHeap.access w (.readCStr (.val q) (some n) []) : M (List UInt8)).run o s =
      .ret [] (.ok bs, s) := by
    rw [access_mem, memAccess_readCStr, run_memRead, Mem.maskUnread_nil, hr]
  rw [run_bind_ok h1, T.prepend_nil]
  simp only [hc, ne_eq, hn, not_false_eq_true, ↓reduceIte]
  rw [run_bind_ok (checkEffect_passesPtr_run _ false o s hp), T.prepend_nil,
    access_mem, memAccess_readCStr, run_memRead, Mem.maskUnread_nil, hr]

/-- **`Libc.readStrN` through a pointer with provenance**, `n ≠ 0`, on the bounded read of
`run_cStrN_own`: the pointer and the bytes read, the state unchanged, no event. -/
theorem run_readStrN_val {q : Ptr} {n : Nat} {o : Orc} {s : St} {bs : List UInt8}
    (hr : s.mem.readCStr (.val q) (some n) = .ok bs) (hc : Libc.cStrBytes bs.length (some n) = n)
    (hn : n ≠ 0) (hp : s.passesPtr q false = true) :
    (Libc.readStrN (.ptr (.val q)) n : M (Ptr × List UInt8)).run o s =
      .ret [] (.ok (q, bs), s) := by
  unfold Libc.readStrN
  simp only [hn, ↓reduceIte, Val.asPtr_ptr, pure_bind]
  rw [run_bind_ok (run_cStrN_own hr hc hn hp), T.prepend_nil]
  simp only [Mem.deref, liftExcept_ok, pure_bind]
  rfl

/-- **The `captures` bar on `|ys| ≠ 0` owned bytes** (`run_barCheck_own` without the
terminator): the bytes `ys` owned at any permission in a readable range, the bar passes and
changes nothing. -/
theorem run_barCheckN_own {q : Ptr} {π : Perm} {ys : List (BitVec 8)} {o : Orc} {s : St}
    (hn : ys.length ≠ 0) (hG : RangeOK (globOf s.mem) q ys.length)
    (ho : own (ownBytes q π ys) s.mem) :
    (Libc.barCheck (.val q) ys.length : M Unit).run o s = .ret [] (.ok (), s) := by
  have hlen : (intBytes 8 ys).length = ys.length := by
    rw [length_intBytes]; simp
  have hst : (Ty.arr ys.length (.int 8)).storeSize = ys.length := by
    rw [Ty.storeSize_arr, show (Ty.int 8).allocSize = 1 from rfl, Nat.mul_one]
  have ht : (Ty.arr ys.length (.int 8)).storable = true := by simp [Ty.storable]
  have hI : IntReadOK s (.arr ys.length (.int 8)) (.val q) 1 := by
    have h := intReadOK_of_ownArr (t := .arr ys.length (.int 8)) (d := 0) (a := 1) ho
      (by rw [hst, hlen]; omega) (by rw [hlen]; exact hG.2) (NoArgFrag.intBytes 8 _)
    rwa [Ptr.add_zero] at h
  obtain ⟨b, c, hj, hb⟩ := ho
  have hi : infoOf s.mem q.blk = some .alive := Res.info_of_join hj hb.2.2.1
  obtain ⟨k, -, hkl, hck⟩ := check_of_guard (m := s.mem)
    (n := (Ty.arr ys.length (.int 8)).storeSize) (a := 1) (acc := .read)
    (by rw [hst]; exact hG.1) hi rfl (fun h => nomatch h)
  have hc : ∀ l, cellsIn q.blk q.off.toNat (Ty.arr ys.length (.int 8)).storeSize l →
      cellOf s.mem l = some (arrCells q (intBytes 8 ys) l) := fun l hl =>
    Res.cell_of_join hj (hb.1 l (by rw [hst] at hl; rw [hlen]; exact hl))
  have hr : Fixed.loadRefusal s.mem.fixedOf (.arr ys.length (.int 8))
      (s.mem.bytesOf k q (Ty.arr ys.length (.int 8)).storeSize) = none := by
    rw [bytesOf_eq_readOwned hkl hc]
    exact Fixed.loadRefusal_of_allBits (allBits_of_notBits (readOwned_all rfl
      (fun _ _ b hb => arrCells_all (intBytes_bits 8 _) _ b hb)))
  have hU : s.mem.loadUB s.addrBarSet (.arr ys.length (.int 8)) (.val q) 1 =
      s.mem.load (.arr ys.length (.int 8)) (.val q) 1 := by
    rw [hI, Mem.loadU_eq_load ht hck hr]
  rw [Mem.load_eq ht hck] at hU
  obtain ⟨v, hv⟩ : ∃ v, s.mem.loadUB s.addrBarSet (.arr ys.length (.int 8)) (.val q) 1 =
      .ok v := ⟨_, hU⟩
  have h1 : (LHeap.access w (.load {} (.arr ys.length (.int 8)) (.val q) 1 [] none
      s.addrBarSet) : M Val).run o s = .ret [] (.ok v, s) := by
    rw [access_mem, memAccess_loadB, run_memRead, Mem.maskUnread_nil,
      show ∀ (m : Mem) bar t p a, m.loadViaUB bar {} t p a = m.loadUB bar t p a from
        fun _ _ _ _ _ => rfl, hv]
  unfold Libc.barCheck
  simp only [hn, ↓reduceIte]
  rw [M.run_get_bind, run_bind_ok h1, T.prepend_nil]
  rfl

/-- **A step that answers `v` and keeps the state `t`**, before the rest `k`: the rest's triple
from `t` is the whole's. -/
theorem ltripleL_keepSt {α β : Type} {x : M α} {k : α → M β} {t : St} {P : LProp} (v : α)
    (hx : ∀ o, x.run o t = .ret [] (.ok v, t))
    {Q : β → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hk : LTriple stL (k v) (fun _ s _ r => s = t ∧ P r) Q QE D) :
    LTriple stL (x >>= k) (fun _ s _ r => s = t ∧ P r) Q QE D := by
  refine LTriple.bind (ltripleL_of_run (fun s => s = t) (fun v' s => v' = v ∧ s = t)
    (fun o s hs => ⟨v, s, by subst hs; exact hx o, rfl, rfl, hs⟩) _ _ _) fun v' => ?_
  refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hv => ?_
  subst hv
  exact hk.pre fun _ _ _ _ h => ⟨h.1.2, h.2⟩

end

/-! ## `strncpy`, called -/

section
variable [Who]

/-- **What `strncpy` of `n` bytes from `src` to `dst` asks of the state**: the source's `n` bytes
readable (`RangeOK`) and the destination's writable (`AccessOK`), `n` an `i64`, and both accesses
let through unchanged by every live activation (`StG.passesPtr`), the caller's `memory(...)` among
them (as `MemcpyArgsOK`). -/
def StrNCopyOK (dst src : Ptr) (n : Nat) (s : St) : Prop :=
  RangeOK (globOf s.mem) src n ∧ AccessOK (globOf s.mem) dst n 1 .write ∧ n < 2 ^ 64 ∧
    s.passesPtr src false = true ∧ s.passesPtr dst true = true

end

section
variable {w : Who}

/-- **The semantics of `strncpy` copying verbatim**, under the built-in's activation `t`: with the
destination's `n = |ys|` cells owned in full and the source's bytes `ys`, no NUL but perhaps the
last, owned at any permission, the bounded read covers all `n` bytes (`readCStrN_of_own`), so the
write is `memcpy`'s copy (`Libc.putStr`'s first branch, `memcpy_localG`); it returns `dst`, the
destination holds `ys`, the source is unchanged, only the memory changed and its global part is
kept; no failure. -/
theorem ltripleL_exec_strncpy {cfg : SemCfg} {m : Module} (e : EnvFrame) (dc : Decl)
    (dst src : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte) (ys : List (BitVec 8))
    (hn : ys.length ≠ 0) (hnz : ∀ i (h : i < ys.length), i + 1 < ys.length → ys[i] ≠ 0#8)
    (hbulk : cfg.bulkLimit.any (· < ys.length) = false) (t : St)
    (hR : RangeOK (globOf t.mem) src ys.length)
    (hW : AccessOK (globOf t.mem) dst ys.length 1 .write) (hN : ys.length < 2 ^ 64)
    (hpR : t.passesPtr src false = true) (hpW : t.passesPtr dst true = true) :
    LTriple stL (Libc.exec cfg m (.strWrite .strncpy) e dc [.ptr (.val dst), .ptr (.val src),
        .int 64 (.val (BitVec.ofNat 64 ys.length))] : M Libc.Res)
      (fun _ s _ r => s = t ∧ (ownOut dst ys.length f ∗ ownBytes src π ys) r)
      (fun v _ s _ r => (v = .ret (.ptr (.val dst)) ∧ MemOnly t s ∧
        globOf s.mem = globOf t.mem) ∧ (ownBytes dst Perm.full ys ∗ ownBytes src π ys) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hL : (intBytes 8 ys).length = ys.length := by
    rw [length_intBytes, show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one]
  refine ltripleL_fact_of_own (fun s => (∃ k, s.mem.meta? dst.blk = some k ∧ k.live = .alive) ∧
      (∃ k, s.mem.meta? src.blk = some k ∧ k.live = .alive) ∧ dst.blk ≠ src.blk ∧
      (∃ bs, s.mem.readCStr (.val src) (some ys.length) = .ok bs ∧
        Libc.cStrBytes bs.length (some ys.length) = ys.length) ∧
      own (ownBytes src π ys) s.mem)
    (fun s c b hwf hj hb hA => ?_) ?_
  · subst hA
    obtain ⟨b₁, b₂, hjb, hd', hs'⟩ := hb
    obtain ⟨c₁, hc₁⟩ := (ViewPart.split hjb ⟨c, hj⟩).1
    obtain ⟨c₂, hc₂⟩ := (ViewPart.split hjb ⟨c, hj⟩).2
    refine ⟨blockPt_alive hc₁ hd', blockPt_alive hc₂ hs', fun he => ?_,
      readCStrN_of_own hwf hn hnz hR hc₂ hs', ⟨b₂, c₂, hc₂, hs'⟩⟩
    have h2 := hjb.2 dst.blk
    rw [hd'.2.2.1, he, hs'.2.2.1] at h2
    exact EJoin.full_excl h2
  refine ltripleL_pure_of (φ := (∃ k, t.mem.meta? dst.blk = some k ∧ k.live = .alive) ∧
      (∃ k, t.mem.meta? src.blk = some k ∧ k.live = .alive) ∧ dst.blk ≠ src.blk ∧
      (∃ bs, t.mem.readCStr (.val src) (some ys.length) = .ok bs ∧
        Libc.cStrBytes bs.length (some ys.length) = ys.length) ∧
      own (ownBytes src π ys) t.mem)
    (fun _ s _ _ ⟨⟨hs, hφ⟩, _⟩ => by subst hs; exact hφ)
    fun ⟨⟨kd, hkd, hkdl⟩, ⟨ks, hks, hksl⟩, hne, ⟨bs, hrd, hcb⟩, hown⟩ => ?_
  refine LTriple.pre (P := fun _ s _ r => s = t ∧ (ownOut dst ys.length f ∗ ownBytes src π ys) r)
    ?_ fun _ _ _ _ ⟨⟨hs, _⟩, hr⟩ => ⟨hs, hr⟩
  have hcs : t.mem.check src ys.length 1 .read = .ok ks := by
    obtain ⟨k', hk', -, hck⟩ := check_of_guard (m := t.mem) (lv := .alive) hR.1
      (by simp [infoOf, hks, hksl]) (by decide) (fun h => nomatch h)
    rw [hks] at hk'; cases hk'; exact hck
  have hcd : t.mem.check dst ys.length 1 .write = .ok kd := by
    obtain ⟨k', hk', -, hck⟩ := check_of_guard (m := t.mem) (lv := .alive) hW
      (by simp [infoOf, hkd, hkdl]) (by decide) (fun _ => rfl)
    rw [hkd] at hk'; cases hk'; exact hck
  simp only [Libc.exec, Libc.execStrWrite, ↓reduceIte]
  -- `n`, an `i64`.
  refine ltripleL_keepSt ys.length (fun o => by
    simp only [Libc.natArg, Val.asInt]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]) ?_
  try dsimp only
  simp only [derefFirst_val, pure_bind]
  -- The bounded read of the source: all `n` bytes count (`readCStrN_of_own`).
  refine ltripleL_keepSt (src, bs) (fun o => run_readStrN_val hrd hcb hn hpR) ?_
  try dsimp only
  simp only [hcb]
  -- The destination's check.
  refine ltripleL_keepSt (dst, [], none) (fun o => run_cArea hcd (by rw [hkdl]; decide) hpW) ?_
  try dsimp only
  -- No overlap: two blocks.
  refine ltripleL_keepSt () (fun o => by
    unfold Libc.overlapUB
    simp only [hne, false_and, and_false, ↓reduceIte]
    rfl) ?_
  try dsimp only
  -- The `captures` bar on the `n` bytes read.
  refine ltripleL_keepSt () (fun o => run_barCheckN_own hn hR hown) ?_
  try dsimp only
  -- `putStr` with all `n` bytes read: `copyArea`, as `memcpy`.
  simp only [Libc.putStr, Libc.copyArea, Nat.le_refl, ↓reduceIte, discard, Val.asPtr_ptr,
    pure_bind, Mem.deref, LawfulFunctor.map_const, Function.comp_apply, map_eq_pure_bind,
    bind_assoc]
  refine ltripleL_keepSt (src, [], none) (fun o => run_cArea hcs (by rw [hksl]; decide) hpR) ?_
  try dsimp only
  try simp only [bind_assoc, pure_bind]
  refine ltripleL_keepSt (dst, [], none) (fun o => run_cArea hcd (by rw [hkdl]; decide) hpW) ?_
  try dsimp only
  simp only [hne, false_and, and_false, ↓reduceIte, poisonInits_none, List.isEmpty_nil,
    pure_bind, hbulk, Bool.false_eq_true, bind_assoc]
  refine ltripleL_keepSt () (fun o => run_bulkGuard hbulk) ?_
  try dsimp only
  rw [access_mem, memAccess_copy]
  simp only [↓reduceIte]
  rw [memWrite_memcpy]
  rw [← hL]
  refine LTriple.bind ((LTriple.memOpF (memcpy_localG dst src π f (intBytes 8 ys)
      (by rw [hL]; exact hn))
    (φ := fun g => (AccessOK g src (intBytes 8 ys).length 1 .read ∧
      AccessOK g dst (intBytes 8 ys).length 1 .write) ∧ g = globOf t.mem)
    (ψ := fun _ g => g = globOf t.mem)
    (F := fun _ s _ => MemOnly t s) (memIndep_memOnly t) (fun _ h => h.1)
    (fun _ _ _ hφ hg' => hg'.trans hφ.2) (fun _ he => he.elim) (QE := fun _ _ _ _ => False)
    (D := DivPost.total)).pre fun _ s _ _ ⟨hs, hr⟩ => by
      subst hs
      exact ⟨⟨⟨⟨by rw [hL]; exact hR.1, by rw [hL]; exact hW⟩, rfl⟩, MemOnly.refl _⟩, hr⟩)
    fun _ => ?_
  try simp only [poisonInits_none, List.isEmpty_nil, eq_self_iff_true, ↓reduceIte, pure_bind,
    bind_assoc]
  exact LTriple.ret fun _ s _ _ ⟨⟨hg, hM⟩, hr⟩ => ⟨⟨rfl, hM, hg⟩, hr⟩

/-- **`strncpy`, called, copying verbatim**, over owned memory, total: for a declaration of the
module that is the built-in `strncpy` (`hd`, `hf`, `hr`), whose static checks pass at the call site
(`callOK`; the arguments' declared attributes `ptrParamOK`, `ptrParamOK`, `intParamOK`; the
built-in's own `memory(...)` letting a read and a write pass, `envPasses`; all decided on the
literal module), a copy of `n = |ys| ≠ 0` bytes (the interpreter's bulk cap allowing it), from a
caller state `s₀` where both accesses are let through unchanged by every live activation
(`StrNCopyOK`), with the destination's `n` cells owned in full whatever they hold (`ownOut`: a full
record, so another block than the source's) and the source's bytes `ys` owned at any permission,
none of them zero but perhaps the last (so `strncpy` reads all `n` and pads nothing: C17 7.24.2.4p2),
the call returns `dst`, the destination holds `ys`, the source is unchanged, and the caller keeps
its stack and its blocks' records (`KeptG`); no UB, no divergence. Any other owned memory passes
the call (the frame rule). -/
theorem ltripleL_call_strncpy {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.strWrite .strncpy))
    (hr : m.replaces? (.strWrite .strncpy) = none) {site : FnAttrs}
    (hok : callOK (.strWrite .strncpy) dc site = true)
    (hp0 : ptrParamOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : ptrParamOK (paramAt dc.paramAttrs 1) = true)
    (hp2 : intParamOK (paramAt dc.paramAttrs 2) = true)
    (henR : envPasses (dc.attrs.meet site) false = true)
    (henW : envPasses (dc.attrs.meet site) true = true) (dst src : Ptr) (π : Perm)
    (f : BlockId × Nat → Option Byte) (ys : List (BitVec 8)) (hn : ys.length ≠ 0)
    (hnz : ∀ i (h : i < ys.length), i + 1 < ys.length → ys[i] ≠ 0#8)
    (hbulk : cfg.bulkLimit.any (· < ys.length) = false) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val dst), .ptr (.val src),
        .int 64 (.val (BitVec.ofNat 64 ys.length))], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ StrNCopyOK dst src ys.length s) ∧
        (ownOut dst ys.length f ∗ ownBytes src π ys) r)
      (fun v _ s _ r => (v = .ret (.ptr (.val dst)) ∧ KeptG s₀ s) ∧
        (ownBytes dst Perm.full ys ∗ ownBytes src π ys) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleL_call_builtin_of hd hf hr hok rfl rfl rfl
    (args := [.ptr (.val dst), .ptr (.val src), .int 64 (.val (BitVec.ofNat 64 ys.length))])
    (tys := tys) (fun s => StrNCopyOK dst src ys.length s)
    (ownOut dst ys.length f ∗ ownBytes src π ys) (ownBytes dst Perm.full ys ∗ ownBytes src π ys)
    (fun w => w = .ptr (.val dst)) (fun s₀ s => MemOnly s₀ s ∧ globOf s.mem = globOf s₀.mem)
    (fun _ _ ⟨hM, hg⟩ => ⟨MemOnly.pop _ hM, hg⟩) rfl
    (fun o s hc => ?_) (fun s₀' hc => ?_) s₀).conseq
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨⟨_, hv, hw⟩, hM, hg⟩, hr⟩ => ⟨⟨by rw [hv, hw], keptG_of_memOnly hM hg⟩, hr⟩)
    (fun _ _ _ _ h => h)
  · refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact run_checkAttrs_ptrParam hp0 dst o s (AccessOK.meta_isSome hc.2.1)
    · exact run_checkAttrs_ptrParam hp1 src o s (AccessOK.meta_isSome hc.1.1)
    · exact run_checkAttrs_intParam hp2 _ o s
  · have hx := ltripleL_exec_strncpy (w := w) (cfg := cfg) (m := m)
      (envOf d dc [.ptr (.val dst), .ptr (.val src), .int 64 (.val (BitVec.ofNat 64 ys.length))] tys
        site) dc dst src π f ys hn hnz hbulk
      (pushEnv (envOf d dc [.ptr (.val dst), .ptr (.val src),
        .int 64 (.val (BitVec.ofNat 64 ys.length))] tys site) s₀')
      hc.1 hc.2.1 hc.2.2.1 (passesPtr_pushEnv hc.2.2.2.1 henR) (passesPtr_pushEnv hc.2.2.2.2 henW)
    exact hx.conseq
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨hv, hM, hg⟩, hr⟩ => ⟨⟨⟨_, hv, rfl⟩, hM, hg⟩, hr⟩)
      (fun _ _ _ _ h => h)

end

/-! ## `strcpy`: the copy between owned areas, and the call -/

section
variable {w : Who}

/-- **`Libc.copyArea` between owned areas**, `n = |bs| ≠ 0` bytes, from the state `t`: the
destination's cells owned in full whatever they hold (`ownOut`, with its block's record, so the
source lies in another block) and the source's bytes `bs` at any permission, both areas accessible
(`AccessOK`) and let through unchanged by every live activation (`StG.passesPtr`), the
interpreter's bulk cap allowing `n` bytes; after, the destination holds `bs`, the source is
unchanged, only the memory changed (`MemOnly`) and its global part is kept; the result is the
destination; no failure. The copy moves the bytes verbatim, as `memcpy` (`memcpy_localG`). -/
theorem ltripleL_copyArea_own {cfg : SemCfg} (what : String) (dst src : Ptr) (π : Perm)
    (f : BlockId × Nat → Option Byte) (bs : List Byte) (n : Nat) (hbn : bs.length = n)
    (hn : n ≠ 0) (hbulk : cfg.bulkLimit.any (· < n) = false) (t : St) (g₀ : Glob)
    (hrd : AccessOK (globOf t.mem) src n 1 .read) (hwr : AccessOK (globOf t.mem) dst n 1 .write)
    (hg : globOf t.mem = g₀) (hpr : t.passesPtr src false = true)
    (hpw : t.passesPtr dst true = true) :
    LTriple stL (Libc.copyArea cfg what (.ptr (.val dst)) (.ptr (.val src)) n : M Ptr)
      (fun _ s _ r => s = t ∧ (ownOut dst n f ∗ ownArr src π bs) r)
      (fun v _ s _ r => (v = dst ∧ MemOnly t s ∧ globOf s.mem = g₀) ∧
        (ownArr dst Perm.full bs ∗ ownArr src π bs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  subst hbn
  refine ltripleL_fact_of_own (fun s => (∃ k, s.mem.meta? dst.blk = some k ∧ k.live = .alive) ∧
    (∃ k, s.mem.meta? src.blk = some k ∧ k.live = .alive) ∧ dst.blk ≠ src.blk)
    (fun s c b _ hj hb _ => ?_) ?_
  · obtain ⟨b₁, b₂, hjb, hd', hs'⟩ := hb
    obtain ⟨c₁, hc₁⟩ := (ViewPart.split hjb ⟨c, hj⟩).1
    obtain ⟨c₂, hc₂⟩ := (ViewPart.split hjb ⟨c, hj⟩).2
    refine ⟨blockPt_alive hc₁ hd', blockPt_alive hc₂ hs', fun he => ?_⟩
    have h2 := hjb.2 dst.blk
    rw [hd'.2.2.1, he, hs'.2.2.1] at h2
    exact EJoin.full_excl h2
  refine ltripleL_pure_of (φ := (∃ k, t.mem.meta? dst.blk = some k ∧ k.live = .alive) ∧
      (∃ k, t.mem.meta? src.blk = some k ∧ k.live = .alive) ∧ dst.blk ≠ src.blk)
    (fun _ s _ _ ⟨⟨hs, hφ⟩, _⟩ => by subst hs; exact hφ)
    fun ⟨⟨kd, hkd, hkdl⟩, ⟨ks, hks, hksl⟩, hne⟩ => ?_
  refine LTriple.pre (P := fun _ s _ r => s = t ∧ (ownOut dst bs.length f ∗ ownArr src π bs) r)
    ?_ fun _ _ _ _ ⟨⟨hs, _⟩, hr⟩ => ⟨hs, hr⟩
  have hcs : t.mem.check src bs.length 1 .read = .ok ks := by
    obtain ⟨k', hk', -, hck⟩ := check_of_guard (m := t.mem) (lv := .alive) hrd
      (by simp [infoOf, hks, hksl]) (by decide) (fun h => nomatch h)
    rw [hks] at hk'; cases hk'; exact hck
  have hcd : t.mem.check dst bs.length 1 .write = .ok kd := by
    obtain ⟨k', hk', -, hck⟩ := check_of_guard (m := t.mem) (lv := .alive) hwr
      (by simp [infoOf, hkd, hkdl]) (by decide) (fun _ => rfl)
    rw [hkd] at hk'; cases hk'; exact hck
  simp only [Libc.copyArea, Val.asPtr_ptr, pure_bind, Mem.deref]
  refine LTriple.bind (ltripleL_of_run (fun s => s = t)
    (fun x s => x = (src, [], none) ∧ s = t) (fun o s hs => ⟨_, s, by
      subst hs
      exact run_cArea hcs (by rw [hksl]; decide) hpr, rfl, rfl, hs⟩) _ _ _) fun x => ?_
  refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hx' => ?_
  subst hx'
  refine LTriple.bind (ltripleL_of_run (fun s => (src, ([] : List Nat), (none : Option InitPz)) =
      (src, [], none) ∧ s = t)
    (fun x s => x = (dst, [], none) ∧ s = t) (fun o s ⟨_, hs⟩ => ⟨_, s, by
      subst hs
      exact run_cArea hcd (by rw [hkdl]; decide) hpw, rfl, rfl, hs⟩) _ _ _) fun y => ?_
  refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hy' => ?_
  subst hy'
  simp only [hne, false_and, and_false, ↓reduceIte, poisonInits_none, List.isEmpty_nil,
    pure_bind, hbulk, Bool.false_eq_true]
  refine LTriple.bind (ltripleL_of_run (fun s => True ∧ s = t) (fun _ s => s = t)
    (fun o s ⟨_, hs⟩ => ⟨(), s, run_bulkGuard hbulk, rfl, hs⟩) _ _ _) fun _ => ?_
  rw [access_mem, memAccess_copy]
  simp only [↓reduceIte]
  rw [memWrite_memcpy]
  refine LTriple.bind ((LTriple.memOpF (memcpy_localG dst src π f bs hn)
    (φ := fun g => (AccessOK g src bs.length 1 .read ∧ AccessOK g dst bs.length 1 .write) ∧
      g = g₀) (ψ := fun _ g => g = g₀)
    (F := fun _ s _ => MemOnly t s) (memIndep_memOnly t) (fun _ h => h.1)
    (fun _ _ _ hφ hg' => hg'.trans hφ.2) (fun _ he => he.elim) (QE := fun _ _ _ _ => False)
    (D := DivPost.total)).pre fun _ s _ _ ⟨hs, hr⟩ => by
      subst hs
      exact ⟨⟨⟨⟨hrd, hwr⟩, hg⟩, MemOnly.refl _⟩, hr⟩) fun _ => ?_
  exact LTriple.ret fun _ s _ _ ⟨⟨hg', hM⟩, hr⟩ => ⟨⟨rfl, hM, hg'⟩, hr⟩

end

section
variable [Who]

/-- **What `strcpy(dst, src)` of a string of `n` bytes before its NUL asks of the state**: the
source's string readable and its read let through unchanged by every live activation (`CStrOK`),
the destination's `n + 1` bytes writable (`AccessOK`) and the write let through
(`StG.passesPtr`: stricter than `checkEffect`, it excludes an activation that tracks its writes),
and the declaration's checks of both pointers at its parameters `a₀` and `a₁` passing
(`DeclPtrOK`: its `nonnull`, `align`, `dereferenceable`, if any). -/
def StrcpyArgsOK (a₀ a₁ : ParamAttrs) (dst src : Ptr) (n : Nat) (s : St) : Prop :=
  CStrOK src n s ∧ AccessOK (globOf s.mem) dst (n + 1) 1 .write ∧ s.passesPtr dst true = true ∧
    DeclPtrOK a₀ s.mem dst ∧ DeclPtrOK a₁ s.mem src

end

section
variable {w : Who}

/-- **`strcpy`, called**, over owned memory, total: for a declaration of the module that is the
built-in `strcpy` (`hd`, `hf`), whose static checks pass at the call site (`callOK`; the pointer
parameters' declared attributes `ptrDeclOK`; the built-in's own `memory(...)` letting a read and a
write pass, `envPasses`; all decided on the literal module), a source string of the bytes `xs` (no
zero byte, `hnz`) and its NUL owned at any permission, the destination's `|xs| + 1` cells owned in
full whatever they hold, with its block's record (`ownOut`: the source lies in another block, so
the copy never overlaps), the interpreter's bulk cap allowing the copy (none in the reference
semantics), from a caller state `s₀` of `StrcpyArgsOK`, the call returns `dst`, the destination
holds the string and its NUL, the source is unchanged, and the caller keeps its stack and its
blocks' records (`KeptG`); no UB, no divergence. The NUL scan's `captures` bar passes on the owned
integer bytes (`ltripleL_barCheck_own`); the copy moves the bytes verbatim, reads no address, and
is not barred (`ltripleL_copyArea_own`). Any other owned memory passes the call (the frame
rule). -/
theorem ltripleL_call_strcpy {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.strWrite .strcpy)) {site : FnAttrs}
    (hok : callOK (.strWrite .strcpy) dc site = true)
    (hp0 : ptrDeclOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : ptrDeclOK (paramAt dc.paramAttrs 1) = true)
    (henR : envPasses (dc.attrs.meet site) false = true)
    (henW : envPasses (dc.attrs.meet site) true = true) (dst src : Ptr) (π : Perm)
    (f : BlockId × Nat → Option Byte) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hbulk : cfg.bulkLimit.any (· < xs.length + 1) = false) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val dst), .ptr (.val src)], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ StrcpyArgsOK (paramAt dc.paramAttrs 0) (paramAt dc.paramAttrs 1)
          dst src xs.length s) ∧
        (ownOut dst (xs.length + 1) f ∗ ownBytes src π (xs ++ [0#8])) r)
      (fun v _ s _ r => (v = .ret (.ptr (.val dst)) ∧ KeptG s₀ s) ∧
        (ownBytes dst Perm.full (xs ++ [0#8]) ∗ ownBytes src π (xs ++ [0#8])) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hlen : (intBytes 8 (xs ++ [0#8])).length = xs.length + 1 := by
    rw [length_intBytes8, List.length_append, List.length_singleton]
  refine (ltripleL_call_builtin_of (args := [.ptr (.val dst), .ptr (.val src)]) (tys := tys)
    hd hf rfl hok rfl rfl rfl
    (fun s => StrcpyArgsOK (paramAt dc.paramAttrs 0) (paramAt dc.paramAttrs 1) dst src
      xs.length s)
    (ownOut dst (xs.length + 1) f ∗ ownBytes src π (xs ++ [0#8]))
    (ownBytes dst Perm.full (xs ++ [0#8]) ∗ ownBytes src π (xs ++ [0#8]))
    (fun w => w = .ptr (.val dst)) (fun a b => MemOnly a b ∧ globOf b.mem = globOf a.mem)
    (fun _ _ h => ⟨MemOnly.pop _ h.1, h.2⟩) rfl
    (fun o s hc => run_checkArgs_of _ _ _ _ o s fun x hx => ?_) (fun s₁ hc => ?_) s₀).conseq
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨⟨w, hv, hw⟩, hM, hg⟩, hr⟩ =>
      ⟨⟨by rw [hv, hw], keptG_of_memOnly hM hg⟩, hr⟩)
    (fun _ _ _ _ h => h)
  · simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact run_checkAttrs_ptrDecl hp0 dst o s hc.2.2.2.1
    · exact run_checkAttrs_ptrDecl hp1 src o s hc.2.2.2.2
  · have hrS : RangeOK (globOf (pushEnv (envOf d dc [.ptr (.val dst), .ptr (.val src)] tys site)
        s₁).mem) src (xs.length + 1) := hc.1.1
    have hpS := passesPtr_pushEnv (e := envOf d dc [.ptr (.val dst), .ptr (.val src)] tys site)
      hc.1.2 henR
    have hwD : AccessOK (globOf (pushEnv (envOf d dc [.ptr (.val dst), .ptr (.val src)] tys site)
        s₁).mem) dst (xs.length + 1) 1 .write := hc.2.1
    have hpD := passesPtr_pushEnv (e := envOf d dc [.ptr (.val dst), .ptr (.val src)] tys site)
      hc.2.2.1 henW
    generalize pushEnv (envOf d dc [.ptr (.val dst), .ptr (.val src)] tys site) s₁ = t
      at hrS hpS hwD hpD ⊢
    refine ltripleL_fact_of_own (fun s => ∃ k, s.mem.meta? dst.blk = some k ∧ k.live = .alive)
      (fun s c b _ hj hb _ => ?_) ?_
    · obtain ⟨b₁, b₂, hjb, hd', -⟩ := hb
      obtain ⟨c₁, hc₁⟩ := (ViewPart.split hjb ⟨c, hj⟩).1
      exact blockPt_alive hc₁ hd'
    refine ltripleL_pure_of (φ := ∃ k, t.mem.meta? dst.blk = some k ∧ k.live = .alive)
      (fun _ s _ _ ⟨⟨hs, hφ⟩, _⟩ => by subst hs; exact hφ) fun ⟨kd, hkd, hkdl⟩ => ?_
    refine LTriple.pre (P := fun _ s _ r => s = t ∧
      (ownOut dst (xs.length + 1) f ∗ ownBytes src π (xs ++ [0#8])) r) ?_
      fun _ _ _ _ ⟨⟨hs, _⟩, hr⟩ => ⟨hs, hr⟩
    have hcd : t.mem.check dst (xs.length + 1) 1 .write = .ok kd := by
      obtain ⟨k', hk', -, hck⟩ := check_of_guard (m := t.mem) (lv := .alive) hwD
        (by simp [infoOf, hkd, hkdl]) (by decide) (fun _ => rfl)
      rw [hkd] at hk'; cases hk'; exact hck
    simp only [Libc.exec, Libc.execStrWrite, derefFirst_val, pure_bind, ↓reduceIte]
    -- The source's string, read to its NUL over its owner.
    refine LTriple.bind (Q := fun v _ s _ r => (v = (src, cBytes xs) ∧ s = t) ∧
        (ownOut dst (xs.length + 1) f ∗ ownBytes src π (xs ++ [0#8])) r)
      ((ltripleL_readStr_own src π xs hnz (fun s => s = t)
        (fun s hs => by subst hs; exact ⟨hrS, hpS⟩) (ownOut dst (xs.length + 1) f) _ _).conseq
        (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [sep_comm]; exact hr⟩)
        (fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨hv, by rw [sep_comm]; exact hr⟩)
        (fun _ _ _ _ h => h)) fun v => ?_
    refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hv => ?_
    subst hv
    refine LTriple.pre (P := fun _ s _ r => s = t ∧
      (ownOut dst (xs.length + 1) f ∗ ownBytes src π (xs ++ [0#8])) r) ?_
      fun _ _ _ _ ⟨⟨_, hs⟩, hr⟩ => ⟨hs, hr⟩
    rw [show (cBytes xs).length = xs.length by simp [cBytes]]
    -- The destination's check, as a write of the caller's.
    refine LTriple.bind (ltripleL_of_run (fun s => s = t) (fun _ s => s = t)
      (fun o s hs => ⟨(), s, ?_, rfl, hs⟩) _ _ _) fun _ => ?_
    · subst hs
      simp only [discard, LawfulFunctor.map_const, Function.comp_apply, map_eq_pure_bind]
      rw [run_bind_ok (run_cArea hcd (by rw [hkdl]; decide) hpD), T.prepend_nil]
      rfl
    -- The NUL scan's `captures` bar passes on the owned integer bytes.
    refine LTriple.bind (Q := fun _ _ s _ r => s = t ∧
        (ownOut dst (xs.length + 1) f ∗ ownBytes src π (xs ++ [0#8])) r)
      ((ltripleL_barCheck_own src π xs (fun s => s = t) (fun s hs => by subst hs; exact hrS)
        (ownOut dst (xs.length + 1) f) _ _).conseq
        (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [sep_comm]; exact hr⟩)
        (fun _ _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [sep_comm]; exact hr⟩)
        (fun _ _ _ _ h => h)) fun _ => ?_
    -- The copy of the string and its NUL, as `memcpy`.
    refine LTriple.bind (ltripleL_copyArea_own _ dst src π f (intBytes 8 (xs ++ [0#8]))
      (xs.length + 1) hlen (by omega) hbulk t (globOf t.mem) hrS.1 hwD rfl hpS hpD) fun _ => ?_
    exact LTriple.ret fun _ s _ _ ⟨⟨_, hM, hg⟩, hr⟩ => ⟨⟨⟨_, rfl, rfl⟩, hM, hg⟩, hr⟩

end

/-! ## `strncpy`'s padded case: one store of the bytes and the NULs -/

section
variable {w : Who}

/-- The bytes `cBytes ys` as `Libc.storeBytes` stores them: the `[n x i8]` value of `ys`. -/
theorem bytesVal_cBytes (ys : List (BitVec 8)) :
    Libc.bytesVal (cBytes ys) = .agg (ys.map fun x => .int 8 (.val x)) := by
  simp only [Libc.bytesVal, cBytes, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  congr 2
  have key : ∀ k, k < 256 → k.toUInt8.toNat = k := by decide +kernel
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, key _ x.isLt, Nat.mod_eq_of_lt x.isLt]

/-- The bytes a string `xs` reads as, then `k` NULs: the bytes of `xs` then `k` zero bytes. -/
theorem cBytes_append_zeros (xs : List (BitVec 8)) (k : Nat) :
    cBytes xs ++ List.replicate k 0 = cBytes (xs ++ List.replicate k 0#8) := by
  simp only [cBytes, List.map_append, List.map_replicate]
  rfl

/-- **`Libc.storeBytes` into owned cells**: the one `[n x i8]` store of integers of the writers
that write bytes their source does not hold (`strncpy`'s and `stpncpy`'s NUL padding, the NUL
`strncat` and `strndup` add). The `|ys|` cells at `d` owned in full whatever they hold (`ownOut`),
from a fact `Φ` on the state that gives the write guard and that a write keeping the global part
keeps; after, the cells hold `ys` as integers (`ownBytes`); `Φ` and any framed `F` are kept; no
error. The store reads no address: it stores integers (`store_localG`). -/
theorem ltripleL_storeBytes_own (d : Ptr) (ys : List (BitVec 8)) (f : BlockId × Nat → Option Byte)
    (Φ : St → Prop) (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) d ys.length 1 .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (Libc.storeBytes (.val d) (cBytes ys) : M Unit)
      (fun _ s _ r => Φ s ∧ (ownOut d ys.length f ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ (ownBytes d Perm.full ys ∗ F) r) QE D := by
  have hL : (cBytes ys).length = ys.length := by simp [cBytes]
  have hst : (Ty.arr ys.length (.int 8)).storeSize = ys.length := by
    rw [Ty.storeSize_arr, show (Ty.int 8).allocSize = 1 from rfl, Nat.mul_one]
  have henc : encode (.arr ys.length (.int 8)) (.agg (ys.map fun x => .int 8 (.val x))) =
      intBytes 8 ys := by
    simp only [encode, List.length_map, ↓reduceIte, intBytes, List.map_map]
    congr 1
    all_goals (try (apply List.map_congr_left; intro x _; simp [Byte.poisons]))
  have hadm : (Ty.arr ys.length (.int 8)).admits (.agg (ys.map fun x => .int 8 (.val x))) =
      true := by
    simp [Ty.admits]
  unfold Libc.storeBytes
  rw [hL, bytesVal_cBytes, access_mem, memAccess_store]
  simp only [Mem.storeVia_generic]
  rw [memWrite_store_eq]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False)
    (store_localG (.arr ys.length (.int 8)) d _ 1 (by simp [Ty.storable]) hadm
      Perm.full f)
    (fun _ s _ => Φ s) (fun _ _ s _ => Φ s) (fun _ s _ h => by rw [hst]; exact hG s h)
    (fun _ _ s _ m' h hg => hkeep s m' h hg) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro o s hi res ⟨hg, a, b, hj, ha, hb⟩
    refine ⟨b, a, hj.comm, hb, hg, ?_⟩
    rw [hst]; exact ha
  · rintro _ o s hi res ⟨a, b, hj, ha, hg, hb⟩
    refine ⟨hg, b, a, hj.comm, ?_, ha⟩
    rw [hst] at hb
    show blockPt (cellsIn d.blk d.off.toNat (intBytes 8 ys).length) Perm.full
      (arrCells d (intBytes 8 ys)) d.blk Perm.full .alive b
    rw [length_intBytes8]
    refine blockPt_congr hb fun l _ => ?_
    simp only [arrCells, henc]
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-- **`Libc.cStr` on a string the memory holds, with any bound**, under an effect check that lets
the read pass (`StG.passesPtr`), the read counting a byte: the bytes read, the state unchanged, no
event. -/
theorem run_cStr_max_own {q : Ptr} {mx : Option Nat} {o : Orc} {s : St} {bs : List UInt8}
    (hr : s.mem.readCStr (.val q) mx = .ok bs) (hn : Libc.cStrBytes bs.length mx ≠ 0)
    (hp : s.passesPtr q false = true) :
    (Libc.cStr (.val q) mx : M (List UInt8)).run o s = .ret [] (.ok bs, s) := by
  unfold Libc.cStr
  have h1 : (LHeap.access w (.readCStr (.val q) mx []) : M (List UInt8)).run o s =
      .ret [] (.ok bs, s) := by
    rw [access_mem, memAccess_readCStr, run_memRead, Mem.maskUnread_nil, hr]
  rw [run_bind_ok h1, T.prepend_nil]
  simp only [ne_eq, hn, not_false_eq_true, ↓reduceIte]
  rw [run_bind_ok (checkEffect_passesPtr_run _ false o s hp), T.prepend_nil,
    access_mem, memAccess_readCStr, run_memRead, Mem.maskUnread_nil, hr]

/-- **`Libc.readStrN` through a pointer with provenance**, `n ≠ 0`, on a bounded read that counts a
byte (`run_cStr_max_own`): the pointer and the bytes read, the state unchanged, no event. -/
theorem run_readStrN_own {q : Ptr} {n : Nat} {o : Orc} {s : St} {bs : List UInt8}
    (hr : s.mem.readCStr (.val q) (some n) = .ok bs) (hc : Libc.cStrBytes bs.length (some n) ≠ 0)
    (hn : n ≠ 0) (hp : s.passesPtr q false = true) :
    (Libc.readStrN (.ptr (.val q)) n : M (Ptr × List UInt8)).run o s =
      .ret [] (.ok (q, bs), s) := by
  unfold Libc.readStrN
  simp only [hn, ↓reduceIte, Val.asPtr_ptr, pure_bind]
  rw [run_bind_ok (run_cStr_max_own hr hc hp), T.prepend_nil]
  simp only [Mem.deref, liftExcept_ok, pure_bind]
  rfl

/-- **The semantics of `strncpy` padding with NULs**, under the built-in's activation `t`: with
the destination's `n` cells owned in full and the source's string `xs` (no zero byte) and its NUL
owned at any permission, `|xs| + 1 < n`, the bounded read stops at the NUL
(`readCStr_of_own_max`), and the write is one store of the bytes read and `n - |xs|` NULs
(`Libc.putStr`'s second branch, `ltripleL_storeBytes_own`); it returns `dst`, the destination holds
`xs` and the NULs, the source is unchanged, only the memory changed and its global part is kept;
no failure. -/
theorem ltripleL_exec_strncpy_pad {cfg : SemCfg} {m : Module} (e : EnvFrame) (dc : Decl)
    (dst src : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (n : Nat) (hlt : xs.length + 1 < n)
    (hbulk : cfg.bulkLimit.any (· < n) = false) (t : St)
    (hR : RangeOK (globOf t.mem) src (xs.length + 1))
    (hW : AccessOK (globOf t.mem) dst n 1 .write) (hN : n < 2 ^ 64)
    (hpR : t.passesPtr src false = true) (hpW : t.passesPtr dst true = true) :
    LTriple stL (Libc.exec cfg m (.strWrite .strncpy) e dc [.ptr (.val dst), .ptr (.val src),
        .int 64 (.val (BitVec.ofNat 64 n))] : M Libc.Res)
      (fun _ s _ r => s = t ∧ (ownOut dst n f ∗ ownBytes src π (xs ++ [0#8])) r)
      (fun v _ s _ r => (v = .ret (.ptr (.val dst)) ∧ MemOnly t s ∧
        globOf s.mem = globOf t.mem) ∧
        (ownBytes dst Perm.full (xs ++ List.replicate (n - xs.length) 0#8) ∗
          ownBytes src π (xs ++ [0#8])) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hlen : (xs ++ List.replicate (n - xs.length) 0#8).length = n := by
    simp only [List.length_append, List.length_replicate]; omega
  refine ltripleL_fact_of_own (fun s => (∃ k, s.mem.meta? dst.blk = some k ∧ k.live = .alive) ∧
      dst.blk ≠ src.blk ∧ s.mem.readCStr (.val src) (some n) = .ok (cBytes xs) ∧
      own (ownBytes src π (xs ++ [0#8])) s.mem)
    (fun s c b hwf hj hb hA => ?_) ?_
  · subst hA
    obtain ⟨b₁, b₂, hjb, hd', hs'⟩ := hb
    obtain ⟨c₁, hc₁⟩ := (ViewPart.split hjb ⟨c, hj⟩).1
    obtain ⟨c₂, hc₂⟩ := (ViewPart.split hjb ⟨c, hj⟩).2
    refine ⟨blockPt_alive hc₁ hd', fun he => ?_,
      readCStr_of_own_max hwf hnz hR hc₂ hs' (some n) (fun _ h => by cases h; omega),
      ⟨b₂, c₂, hc₂, hs'⟩⟩
    have h2 := hjb.2 dst.blk
    rw [hd'.2.2.1, he, hs'.2.2.1] at h2
    exact EJoin.full_excl h2
  refine ltripleL_pure_of (φ := (∃ k, t.mem.meta? dst.blk = some k ∧ k.live = .alive) ∧
      dst.blk ≠ src.blk ∧ t.mem.readCStr (.val src) (some n) = .ok (cBytes xs) ∧
      own (ownBytes src π (xs ++ [0#8])) t.mem)
    (fun _ s _ _ ⟨⟨hs, hφ⟩, _⟩ => by subst hs; exact hφ)
    fun ⟨⟨kd, hkd, hkdl⟩, hne, hrd, hown⟩ => ?_
  refine LTriple.pre (P := fun _ s _ r => s = t ∧
    (ownOut dst n f ∗ ownBytes src π (xs ++ [0#8])) r) ?_ fun _ _ _ _ ⟨⟨hs, _⟩, hr⟩ => ⟨hs, hr⟩
  have hcd : t.mem.check dst n 1 .write = .ok kd := by
    obtain ⟨k', hk', -, hck⟩ := check_of_guard (m := t.mem) (lv := .alive) hW
      (by simp [infoOf, hkd, hkdl]) (by decide) (fun _ => rfl)
    rw [hkd] at hk'; cases hk'; exact hck
  have hcb : Libc.cStrBytes (cBytes xs).length (some n) = xs.length + 1 := by
    simp only [Libc.cStrBytes, cBytes, List.length_map, Option.any_some, decide_eq_true_eq]
    split <;> omega
  simp only [Libc.exec, Libc.execStrWrite, ↓reduceIte]
  -- `n`, an `i64`.
  refine ltripleL_keepSt n (fun o => by
    simp only [Libc.natArg, Val.asInt]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]) ?_
  try dsimp only
  simp only [derefFirst_val, pure_bind]
  -- The bounded read of the source stops at its NUL (`readCStr_of_own_max`).
  refine ltripleL_keepSt (src, cBytes xs)
    (fun o => run_readStrN_own hrd (by rw [hcb]; omega) (by omega) hpR) ?_
  try dsimp only
  simp only [hcb]
  -- The destination's check.
  refine ltripleL_keepSt (dst, [], none) (fun o => run_cArea hcd (by rw [hkdl]; decide) hpW) ?_
  try dsimp only
  -- No overlap: two blocks.
  refine ltripleL_keepSt () (fun o => by
    unfold Libc.overlapUB
    simp only [hne, false_and, and_false, ↓reduceIte]
    rfl) ?_
  try dsimp only
  -- The `captures` bar on the string and its NUL.
  refine ltripleL_keepSt () (fun o => run_barCheck_own hR hown) ?_
  try dsimp only
  -- `putStr` past the bytes read: one store of the bytes and the NULs.
  simp only [Libc.putStr, show ¬ (n ≤ xs.length + 1) by omega, ↓reduceIte, discard,
    Val.asPtr_ptr, pure_bind, Mem.deref, liftExcept_ok, LawfulFunctor.map_const,
    Function.comp_apply, map_eq_pure_bind, bind_assoc]
  refine ltripleL_keepSt () (fun o => run_bulkGuard hbulk) ?_
  try dsimp only
  rw [show (cBytes xs).length = xs.length by simp [cBytes], cBytes_append_zeros]
  refine LTriple.bind ((ltripleL_storeBytes_own dst (xs ++ List.replicate (n - xs.length) 0#8) f
    (fun s => MemOnly t s ∧ globOf s.mem = globOf t.mem)
    (fun s hs => by
      rw [hlen]; show AccessOK (globOf s.mem) dst n 1 .write; rw [hs.2]; exact hW)
    (fun s m hs hg => ⟨by
      unfold MemOnly at hs ⊢; show t.setMem m = s.setMem m; rw [← hs.1]; rfl, hg.trans hs.2⟩)
    (ownBytes src π (xs ++ [0#8])) _ _).pre fun _ s _ r ⟨hs, hr⟩ => by
      subst hs; exact ⟨⟨MemOnly.refl _, rfl⟩, by rw [hlen]; exact hr⟩) fun _ => ?_
  try simp only [pure_bind]
  exact LTriple.ret fun _ s _ _ ⟨⟨hM, hg⟩, hr⟩ => ⟨⟨rfl, hM, hg⟩, hr⟩

end

section
variable [Who]

/-- **What `strncpy` of `n` bytes from a string of `k < n - 1` bytes asks of the state**: the
source's string readable and its read let through (`CStrOK`), the destination's `n` bytes writable
(`AccessOK`), `n` an `i64`, and the write let through unchanged by every live activation
(`StG.passesPtr`). Only the string and its NUL are read (C17 7.24.2.4p2-3). -/
def StrNPadOK (dst src : Ptr) (k n : Nat) (s : St) : Prop :=
  CStrOK src k s ∧ AccessOK (globOf s.mem) dst n 1 .write ∧ n < 2 ^ 64 ∧
    s.passesPtr dst true = true

end

section
variable {w : Who}

/-- **`strncpy`, called, padding with NULs**, over owned memory, total: for a declaration of the
module that is the built-in `strncpy` (`hd`, `hf`, `hr`), whose static checks pass at the call site
(as `ltripleL_call_strncpy`'s), a copy of `n` bytes from a source string `xs` (no zero byte) with
`|xs| + 1 < n` (the interpreter's bulk cap allowing `n`), from a caller state `s₀` of `StrNPadOK`,
with the destination's `n` cells owned in full whatever they hold (`ownOut`: a full record, so
another block than the source's) and the source's string and its NUL owned at any permission, the
call returns `dst`, the destination holds `xs` and `n - |xs|` NULs (C17 7.24.2.4p3), the source is
unchanged, and the caller keeps its stack and its blocks' records (`KeptG`); no UB, no divergence.
The write is one store of integers (`Libc.storeBytes`, `ltripleL_storeBytes_own`). Any other owned
memory passes the call (the frame rule). -/
theorem ltripleL_call_strncpy_pad {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.strWrite .strncpy))
    (hr : m.replaces? (.strWrite .strncpy) = none) {site : FnAttrs}
    (hok : callOK (.strWrite .strncpy) dc site = true)
    (hp0 : ptrParamOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : ptrParamOK (paramAt dc.paramAttrs 1) = true)
    (hp2 : intParamOK (paramAt dc.paramAttrs 2) = true)
    (henR : envPasses (dc.attrs.meet site) false = true)
    (henW : envPasses (dc.attrs.meet site) true = true) (dst src : Ptr) (π : Perm)
    (f : BlockId × Nat → Option Byte) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (n : Nat) (hlt : xs.length + 1 < n) (hbulk : cfg.bulkLimit.any (· < n) = false)
    (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val dst), .ptr (.val src),
        .int 64 (.val (BitVec.ofNat 64 n))], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ StrNPadOK dst src xs.length n s) ∧
        (ownOut dst n f ∗ ownBytes src π (xs ++ [0#8])) r)
      (fun v _ s _ r => (v = .ret (.ptr (.val dst)) ∧ KeptG s₀ s) ∧
        (ownBytes dst Perm.full (xs ++ List.replicate (n - xs.length) 0#8) ∗
          ownBytes src π (xs ++ [0#8])) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleL_call_builtin_of hd hf hr hok rfl rfl rfl
    (args := [.ptr (.val dst), .ptr (.val src), .int 64 (.val (BitVec.ofNat 64 n))])
    (tys := tys) (fun s => StrNPadOK dst src xs.length n s)
    (ownOut dst n f ∗ ownBytes src π (xs ++ [0#8]))
    (ownBytes dst Perm.full (xs ++ List.replicate (n - xs.length) 0#8) ∗
      ownBytes src π (xs ++ [0#8]))
    (fun w => w = .ptr (.val dst)) (fun s₀ s => MemOnly s₀ s ∧ globOf s.mem = globOf s₀.mem)
    (fun _ _ ⟨hM, hg⟩ => ⟨MemOnly.pop _ hM, hg⟩) rfl
    (fun o s hc => ?_) (fun s₀' hc => ?_) s₀).conseq
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨⟨_, hv, hw⟩, hM, hg⟩, hr⟩ => ⟨⟨by rw [hv, hw], keptG_of_memOnly hM hg⟩, hr⟩)
    (fun _ _ _ _ h => h)
  · refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact run_checkAttrs_ptrParam hp0 dst o s (AccessOK.meta_isSome hc.2.1)
    · exact run_checkAttrs_ptrParam hp1 src o s hc.1.1.meta_isSome
    · exact run_checkAttrs_intParam hp2 _ o s
  · have hx := ltripleL_exec_strncpy_pad (w := w) (cfg := cfg) (m := m)
      (envOf d dc [.ptr (.val dst), .ptr (.val src), .int 64 (.val (BitVec.ofNat 64 n))] tys
        site) dc dst src π f xs hnz n hlt hbulk
      (pushEnv (envOf d dc [.ptr (.val dst), .ptr (.val src),
        .int 64 (.val (BitVec.ofNat 64 n))] tys site) s₀')
      hc.1.1 hc.2.1 hc.2.2.1 (passesPtr_pushEnv hc.1.2 henR) (passesPtr_pushEnv hc.2.2.2 henW)
    exact hx.conseq
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨hv, hM, hg⟩, hr⟩ => ⟨⟨⟨_, hv, rfl⟩, hM, hg⟩, hr⟩)
      (fun _ _ _ _ h => h)

end

/-! ## `strcat`: the destination's string read from its prefix, the copy after it -/

section
variable {w : Who}

/-- **A block's owner of the cells `S`, split at a part `S₁` of them**: the cells `S₁` with the
block's record, beside the rest of `S` without it. -/
theorem blockPt_split_sub {S S₁ : BlockId × Nat → Prop} [DecidablePred S₁] (h : ∀ l, S₁ l → S l)
    (p : Perm) (f : BlockId × Nat → Option Byte) (blk : BlockId) (q : Perm) (lv : Live) :
    blockPt S p f blk q lv = (blockPt S₁ p f blk q lv ∗
      ownPt (fun l => S l ∧ ¬ S₁ l) (fun _ => p) f : LProp) := by
  have hS : (ownPt S (fun _ => p) f : LProp) =
      (ownPt S₁ (fun _ => p) f ∗ ownPt (fun l => S l ∧ ¬ S₁ l) (fun _ => p) f : LProp) := by
    rw [ownPt_union (fun l h₁ h₂ => h₂.2 h₁)]
    congr 1
    funext l
    apply propext
    constructor
    · intro hl
      by_cases h₁ : S₁ l
      · exact Or.inl h₁
      · exact Or.inr ⟨hl, h₁⟩
    · rintro (h₁ | ⟨h₂, -⟩)
      · exact h l h₁
      · exact h₂
  rw [blockPt_eq_sep, blockPt_eq_sep, hS]
  ac_rfl

/-- **An owned destination split at a sub-range**: the `n` cells from `r`, inside the `L` cells
from `q` in the same block, with the block's record (`ownOut r n f`), beside the other cells. -/
theorem ownOut_split_sub {q r : Ptr} {L n : Nat} (hb : r.blk = q.blk)
    (hs : q.off.toNat ≤ r.off.toNat) (he : r.off.toNat + n ≤ q.off.toNat + L)
    (f : BlockId × Nat → Option Byte) :
    ownOut q L f = (ownOut r n f ∗ ownPt (fun l => cellsIn q.blk q.off.toNat L l ∧
      ¬ cellsIn r.blk r.off.toNat n l) (fun _ => Perm.full) f : LProp) := by
  unfold ownOut
  rw [hb]
  exact blockPt_split_sub (fun l ⟨h1, h2, h3⟩ => ⟨h1, by omega, by omega⟩) Perm.full f q.blk
    Perm.full .alive

/-- Owned cells, with other values outside them. -/
theorem ownPt_congr {S : BlockId × Nat → Prop} {P : BlockId × Nat → Perm}
    {f f' : BlockId × Nat → Option Byte} (hf : ∀ l, S l → f l = f' l) :
    (ownPt S P f : LProp) = ownPt S P f' := by
  funext r
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun l hl => by rw [h1 l hl, hf l hl], h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun l hl => by rw [h1 l hl, ← hf l hl], h2, h3⟩

theorem intBytes8_append (xs ys : List (BitVec 8)) :
    intBytes 8 (xs ++ ys) = intBytes 8 xs ++ intBytes 8 ys := by
  simp [intBytes, List.map_append, List.flatten_append]

end

/-- **The cells from `q` hold the C string `xs` and its NUL**, in the values `f` of an owner of
more cells (`ownOut`): `strcat`'s destination. -/
def StrAt (q : Ptr) (xs : List (BitVec 8)) (f : BlockId × Nat → Option Byte) : Prop :=
  ∀ l, cellsIn q.blk q.off.toNat (xs.length + 1) l → f l = arrCells q (intBytes 8 (xs ++ [0#8])) l

/-- **The cells after `strcat` appends `ys` to the string `xs` at `q`**: `xs ++ ys` and its NUL
from `q`, the other cells as `f`. -/
def catCells (q : Ptr) (xs ys : List (BitVec 8)) (f : BlockId × Nat → Option Byte) :
    BlockId × Nat → Option Byte := fun l =>
  if cellsIn q.blk q.off.toNat (xs.length + ys.length + 1) l then
    arrCells q (intBytes 8 (xs ++ ys ++ [0#8])) l else f l

section
variable {w : Who}

/-- After `strcat`, the cells from `q` hold the string `xs ++ ys` and its NUL: a destination for
the next `strcat`. -/
theorem strAt_catCells (q : Ptr) (xs ys : List (BitVec 8)) (f : BlockId × Nat → Option Byte) :
    StrAt q (xs ++ ys) (catCells q xs ys f) := fun l ⟨h1, h2, h3⟩ => by
  rw [List.length_append] at h3
  simp only [catCells]
  rw [ite_eq_left (show cellsIn q.blk q.off.toNat (xs.length + ys.length + 1) l from ⟨h1, h2, h3⟩)]

/-- **Bytes that begin with a string and its NUL hold it** (`StrAt`): an array whose first bytes
are `xs` and a NUL, then any bytes `rest`. -/
theorem strAt_arrCells (q : Ptr) (xs rest : List (BitVec 8)) :
    StrAt q xs (arrCells q (intBytes 8 (xs ++ [0#8] ++ rest))) := fun l ⟨_, h2, h3⟩ => by
  simp only [arrCells]
  rw [intBytes8_append (xs ++ [0#8]) rest, List.getElem?_append_left (by
    rw [length_intBytes8, List.length_append, List.length_singleton]; omega)]

/-- **A destination holding a string, read as owned bytes**: the `L` cells from `q` whose first
`|xs| + 1` hold `xs` and its NUL (`StrAt`) are the string owned in full (`ownBytes`) beside the
cells after it. -/
theorem ownOut_eq_strAt {q : Ptr} {L : Nat} {xs : List (BitVec 8)}
    {f : BlockId × Nat → Option Byte} (hS : StrAt q xs f) (hL : xs.length + 1 ≤ L) :
    ownOut q L f = (ownBytes q Perm.full (xs ++ [0#8]) ∗ ownPt (fun l =>
      cellsIn q.blk q.off.toNat L l ∧ ¬ cellsIn q.blk q.off.toNat (xs.length + 1) l)
      (fun _ => Perm.full) f : LProp) := by
  rw [ownOut_split_sub (r := q) (n := xs.length + 1) rfl (Nat.le_refl _) (by omega) f]
  congr 1
  funext r
  apply propext
  show blockPt (cellsIn q.blk q.off.toNat (xs.length + 1)) Perm.full f q.blk Perm.full .alive r ↔
    blockPt (cellsIn q.blk q.off.toNat (intBytes 8 (xs ++ [0#8])).length) Perm.full
      (arrCells q (intBytes 8 (xs ++ [0#8]))) q.blk Perm.full .alive r
  rw [length_intBytes8, List.length_append, List.length_singleton]
  exact ⟨fun h => blockPt_congr h hS, fun h => blockPt_congr h fun l hl => (hS l hl).symm⟩

/-- **The destination after `strcat`'s copy**: the copied string and its NUL owned in full from
the destination's old NUL, beside the other cells, are the `L` cells holding `catCells`. -/
theorem catCells_own {q : Ptr} {L : Nat} {xs ys : List (BitVec 8)}
    {f : BlockId × Nat → Option Byte} (hS : StrAt q xs f) (hL : xs.length + ys.length + 1 ≤ L)
    (hoff : (q.add xs.length).off.toNat = q.off.toNat + xs.length) :
    (ownArr (q.add xs.length) Perm.full (intBytes 8 (ys ++ [0#8])) ∗ ownPt (fun l =>
      cellsIn q.blk q.off.toNat L l ∧
        ¬ cellsIn (q.add xs.length).blk (q.add xs.length).off.toNat (ys.length + 1) l)
      (fun _ => Perm.full) f : LProp) = ownOut q L (catCells q xs ys f) := by
  have hblk : (q.add xs.length).blk = q.blk := rfl
  rw [ownOut_split_sub (r := q.add xs.length) (n := ys.length + 1) hblk (by rw [hoff]; omega)
    (by rw [hoff]; omega)]
  congr 1
  · funext r
    apply propext
    show blockPt (cellsIn (q.add xs.length).blk (q.add xs.length).off.toNat
        (intBytes 8 (ys ++ [0#8])).length) Perm.full
        (arrCells (q.add xs.length) (intBytes 8 (ys ++ [0#8]))) (q.add xs.length).blk Perm.full
        .alive r ↔ _
    rw [length_intBytes8, List.length_append, List.length_singleton]
    have hc : ∀ l, cellsIn (q.add xs.length).blk (q.add xs.length).off.toNat (ys.length + 1) l →
        arrCells (q.add xs.length) (intBytes 8 (ys ++ [0#8])) l = catCells q xs ys f l := by
      rintro l ⟨h1, h2, h3⟩
      rw [hoff] at h2 h3
      have hin : cellsIn q.blk q.off.toNat (xs.length + ys.length + 1) l :=
        ⟨h1, by omega, by omega⟩
      simp only [catCells]
      rw [ite_eq_left hin]
      simp only [arrCells, hoff, List.append_assoc]
      rw [intBytes8_append xs (ys ++ [0#8]),
        List.getElem?_append_right (l₁ := intBytes 8 xs) (by rw [length_intBytes8]; omega),
        length_intBytes8]
      congr 1
      omega
    exact ⟨fun h => blockPt_congr h hc, fun h => blockPt_congr h fun l hl => (hc l hl).symm⟩
  · refine ownPt_congr fun l ⟨⟨h1, h2, h3⟩, hn⟩ => ?_
    by_cases hlt : l.2 < q.off.toNat + xs.length
    · have hin : cellsIn q.blk q.off.toNat (xs.length + ys.length + 1) l :=
        ⟨h1, h2, by omega⟩
      rw [hS l ⟨h1, h2, by omega⟩]
      simp only [catCells]
      rw [ite_eq_left hin]
      simp only [arrCells, List.append_assoc]
      rw [intBytes8_append, intBytes8_append,
        List.getElem?_append_left (by rw [length_intBytes8]; omega),
        List.getElem?_append_left (by rw [length_intBytes8]; omega)]
    · have hout : ¬ cellsIn q.blk q.off.toNat (xs.length + ys.length + 1) l := by
        rintro ⟨-, -, h3'⟩
        exact hn ⟨h1, by rw [hoff]; omega, by rw [hoff]; omega⟩
      simp only [catCells]
      rw [ite_eq_right hout]

end

section
variable {w : Who}

/-- **The semantics of `strcat`**, under the built-in's activation `t`: with the `L` cells from
`dst` owned in full, the first `|xs| + 1` holding the string `xs` and its NUL (`StrAt`; `xs`, no
zero byte), `|xs| + |ys| + 1 ≤ L`, and the source's string `ys` (no zero byte) and its NUL owned at
any permission, both strings read to their NULs (`readCStr_of_own`, the destination's as owned
bytes, `ownOut_eq_strAt`), the bar passes on both, and the source's string and its NUL are copied
from the destination's NUL, as `memcpy` copies (`ltripleL_copyArea_own` on the sub-range,
`ownOut_split_sub`); it returns `dst`, the destination holds `xs ++ ys` and its NUL
(`catCells`), the source is unchanged, only the memory changed and its global part is kept; no
failure. The destination's record owned in full puts the source in another block: no overlap. -/
theorem ltripleL_exec_strcat {cfg : SemCfg} {m : Module} (e : EnvFrame) (dc : Decl)
    (dst src : Ptr) (π : Perm) (L : Nat) (f : BlockId × Nat → Option Byte)
    (xs ys : List (BitVec 8)) (hnx : ∀ x ∈ xs, x ≠ 0#8) (hny : ∀ y ∈ ys, y ≠ 0#8)
    (hS : StrAt dst xs f) (hL : xs.length + ys.length + 1 ≤ L)
    (hbulk : cfg.bulkLimit.any (· < ys.length + 1) = false) (t : St)
    (hRD : CStrOK dst xs.length t) (hRS : CStrOK src ys.length t)
    (hW : AccessOK (globOf t.mem) (dst.add xs.length) (ys.length + 1) 1 .write)
    (hpW : t.passesPtr dst true = true) :
    LTriple stL (Libc.exec cfg m (.strWrite .strcat) e dc [.ptr (.val dst), .ptr (.val src)] :
        M Libc.Res)
      (fun _ s _ r => s = t ∧ (ownOut dst L f ∗ ownBytes src π (ys ++ [0#8])) r)
      (fun v _ s _ r => (v = .ret (.ptr (.val dst)) ∧ MemOnly t s ∧
        globOf s.mem = globOf t.mem) ∧
        (ownOut dst L (catCells dst xs ys f) ∗ ownBytes src π (ys ++ [0#8])) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hoff : (dst.add xs.length).off.toNat = dst.off.toNat + xs.length :=
    Ptr.add_off_toNat dst (by have := hRD.1.2; omega)
  have hblk : (dst.add xs.length).blk = dst.blk := rfl
  have hpW' : t.passesPtr (dst.add xs.length) true = true := hpW
  have hsplit1 := ownOut_eq_strAt (L := L) hS (by omega)
  refine ltripleL_fact_of_own (fun s => (∃ k, s.mem.meta? dst.blk = some k ∧ k.live = .alive) ∧
      dst.blk ≠ src.blk ∧ s.mem.readCStr (.val dst) none = .ok (cBytes xs) ∧
      s.mem.readCStr (.val src) none = .ok (cBytes ys) ∧
      own (ownBytes dst Perm.full (xs ++ [0#8])) s.mem ∧
      own (ownBytes src π (ys ++ [0#8])) s.mem)
    (fun s c b hwf hj hb hA => ?_) ?_
  · subst hA
    obtain ⟨b₁, b₂, hjb, hd', hs'⟩ := hb
    obtain ⟨c₁, hc₁⟩ := (ViewPart.split hjb ⟨c, hj⟩).1
    obtain ⟨c₂, hc₂⟩ := (ViewPart.split hjb ⟨c, hj⟩).2
    have hd'' := hd'
    rw [hsplit1] at hd''
    obtain ⟨b₃, b₄, hjb', hb₃, -⟩ := hd''
    obtain ⟨c₃, hc₃⟩ := (ViewPart.split hjb' ⟨c₁, hc₁⟩).1
    refine ⟨blockPt_alive hc₁ hd', fun he => ?_, readCStr_of_own hwf hnx hRD.1 hc₃ hb₃,
      readCStr_of_own hwf hny hRS.1 hc₂ hs', ⟨b₃, c₃, hc₃, hb₃⟩, ⟨b₂, c₂, hc₂, hs'⟩⟩
    have h2 := hjb.2 dst.blk
    rw [hd'.2.2.1, he, hs'.2.2.1] at h2
    exact EJoin.full_excl h2
  refine ltripleL_pure_of (φ := (∃ k, t.mem.meta? dst.blk = some k ∧ k.live = .alive) ∧
      dst.blk ≠ src.blk ∧ t.mem.readCStr (.val dst) none = .ok (cBytes xs) ∧
      t.mem.readCStr (.val src) none = .ok (cBytes ys) ∧
      own (ownBytes dst Perm.full (xs ++ [0#8])) t.mem ∧
      own (ownBytes src π (ys ++ [0#8])) t.mem)
    (fun _ s _ _ ⟨⟨hs, hφ⟩, _⟩ => by subst hs; exact hφ)
    fun ⟨⟨kd, hkd, hkdl⟩, hne, hrdD, hrdS, hownD, hownS⟩ => ?_
  refine LTriple.pre (P := fun _ s _ r => s = t ∧
    (ownOut dst L f ∗ ownBytes src π (ys ++ [0#8])) r) ?_ fun _ _ _ _ ⟨⟨hs, _⟩, hr⟩ => ⟨hs, hr⟩
  have hcr : t.mem.check (dst.add xs.length) (ys.length + 1) 1 .write = .ok kd := by
    obtain ⟨k', hk', -, hck⟩ := check_of_guard (m := t.mem) (lv := .alive) hW
      (by simp [infoOf, hkd, hkdl]) (by decide) (fun _ => rfl)
    rw [hblk, hkd] at hk'; cases hk'; exact hck
  simp only [Libc.exec, Libc.execStrWrite, derefFirst_val, pure_bind, discard,
    LawfulFunctor.map_const, Function.comp_apply, map_eq_pure_bind, bind_assoc]
  -- Both strings, read to their NULs.
  refine ltripleL_keepSt (dst, cBytes xs) (fun o => by
    rw [readStr_val, run_bind_ok (run_cStr_own hrdD hRD.2), T.prepend_nil]; rfl) ?_
  try dsimp only
  refine ltripleL_keepSt (src, cBytes ys) (fun o => by
    rw [readStr_val, run_bind_ok (run_cStr_own hrdS hRS.2), T.prepend_nil]; rfl) ?_
  try dsimp only
  simp only [show (cBytes xs).length = xs.length by simp [cBytes],
    show (cBytes ys).length = ys.length by simp [cBytes]]
  rw [show Libc.ptrAt dst (some xs.length) = .ptr (.val (dst.add xs.length)) from rfl]
  -- The write's check, from the destination's NUL.
  refine ltripleL_keepSt (dst.add xs.length, [], none)
    (fun o => run_cArea hcr (by rw [hkdl]; decide) hpW') ?_
  try dsimp only
  try simp only [pure_bind]
  -- No overlap: two blocks.
  refine ltripleL_keepSt () (fun o => by
    unfold Libc.overlapUB
    simp only [hne, false_and, and_false, ↓reduceIte]
    rfl) ?_
  try dsimp only
  -- The `captures` bar on both strings.
  refine ltripleL_keepSt () (fun o => run_barCheck_own hRD.1 hownD) ?_
  try dsimp only
  refine ltripleL_keepSt () (fun o => run_barCheck_own hRS.1 hownS) ?_
  try dsimp only
  -- The copy of the source's string and its NUL from the destination's NUL, as `memcpy`.
  have hlenB : (intBytes 8 (ys ++ [0#8])).length = ys.length + 1 := by
    rw [length_intBytes8, List.length_append, List.length_singleton]
  have hsplit2 := ownOut_split_sub (q := dst) (r := dst.add xs.length) (L := L)
    (n := ys.length + 1) hblk (by rw [hoff]; omega) (by rw [hoff]; omega) f
  have hcat := catCells_own (L := L) (ys := ys) hS hL hoff
  refine LTriple.bind (LTriple.conseq (P' := fun _ s _ r => s = t ∧
        (ownOut dst L f ∗ ownBytes src π (ys ++ [0#8])) r)
      (Q' := fun v _ s _ r => (v = dst.add xs.length ∧ MemOnly t s ∧
        globOf s.mem = globOf t.mem) ∧
        (ownOut dst L (catCells dst xs ys f) ∗ ownBytes src π (ys ++ [0#8])) r)
      (QE' := fun _ _ _ _ => False)
      ((ltripleL_copyArea_own "strcat" (dst.add xs.length) src π f
      (intBytes 8 (ys ++ [0#8])) (ys.length + 1) hlenB (by omega) hbulk t (globOf t.mem)
      hRS.1.1 hW rfl hRS.2 hpW').frame (ownPt (fun l => cellsIn dst.blk dst.off.toNat L l ∧
        ¬ cellsIn (dst.add xs.length).blk (dst.add xs.length).off.toNat (ys.length + 1) l)
        (fun _ => Perm.full) f)) (fun _ s _ r ⟨hs, hr⟩ => ?_) (fun _ _ s _ r h => ?_)
      (fun _ _ _ _ h => (sep_elim_right h fun _ h => h).elim))
    fun _ => ?_
  · rw [hsplit2] at hr
    have e : ∀ A B C : LProp, ((A ∗ B) ∗ C) = (B ∗ (A ∗ C)) := fun A B C => by ac_rfl
    rw [e] at hr
    obtain ⟨a, b, hj, ha, hb⟩ := hr
    exact ⟨a, b, hj, ha, hs, hb⟩
  · obtain ⟨a, b, hj, ha, ⟨hv, hM, hg⟩, hb⟩ := h
    refine ⟨⟨hv, hM, hg⟩, ?_⟩
    rw [← hcat]
    have e : ∀ A B C : LProp, (B ∗ (A ∗ C)) = ((A ∗ B) ∗ C) := fun A B C => by ac_rfl
    exact (congrFun (e _ _ _) r).mp ⟨a, b, hj, ha, hb⟩
  · exact LTriple.ret fun _ s _ _ ⟨⟨_, hM, hg⟩, hr⟩ => ⟨⟨rfl, hM, hg⟩, hr⟩

end

section
variable [Who]

/-- **What `strcat(dst, src)` of a string of `ns` bytes onto one of `nd` bytes asks of the
state**: both strings readable and their reads let through (`CStrOK`), the `ns + 1` bytes from the
destination's NUL writable (`AccessOK`) and the write let through unchanged by every live
activation (`StG.passesPtr`: stricter than `checkEffect`, it excludes an activation that tracks its
writes), and the declaration's checks of both pointers at its parameters `a₀` and `a₁` passing
(`DeclPtrOK`). -/
def StrcatArgsOK (a₀ a₁ : ParamAttrs) (dst src : Ptr) (nd ns : Nat) (s : St) : Prop :=
  CStrOK dst nd s ∧ CStrOK src ns s ∧ AccessOK (globOf s.mem) (dst.add nd) (ns + 1) 1 .write ∧
    s.passesPtr dst true = true ∧ DeclPtrOK a₀ s.mem dst ∧ DeclPtrOK a₁ s.mem src

end

section
variable {w : Who}

/-- **`strcat`, called**, over owned memory, total: for a declaration of the module that is the
built-in `strcat` (`hd`, `hf`), whose static checks pass at the call site (`callOK`; the pointer
parameters' declared attributes `ptrDeclOK`; the built-in's own `memory(...)` letting a read and a
write pass, `envPasses`; all decided on the literal module), a destination of `L` cells owned in
full whatever they hold, its first `|xs| + 1` holding the string `xs` (no zero byte) and its NUL
(`StrAt`), with room for the result (`|xs| + |ys| + 1 ≤ L`), and a source string `ys` (no zero
byte) and its NUL owned at any permission, the interpreter's bulk cap allowing the copy (none in
the reference semantics), from a caller state `s₀` of `StrcatArgsOK`, the call returns `dst`, the
destination holds `xs ++ ys` and its NUL and its other cells as before (`catCells`, C17
7.24.3.1p2), the source is unchanged, and the caller keeps its stack and its blocks' records
(`KeptG`); no UB, no divergence. The `captures` bar passes on both strings' owned integer bytes;
the copy moves the bytes verbatim. Any other owned memory passes the call (the frame rule). -/
theorem ltripleL_call_strcat {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.strWrite .strcat)) {site : FnAttrs}
    (hok : callOK (.strWrite .strcat) dc site = true)
    (hp0 : ptrDeclOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : ptrDeclOK (paramAt dc.paramAttrs 1) = true)
    (henR : envPasses (dc.attrs.meet site) false = true)
    (henW : envPasses (dc.attrs.meet site) true = true) (dst src : Ptr) (π : Perm) (L : Nat)
    (f : BlockId × Nat → Option Byte) (xs ys : List (BitVec 8)) (hnx : ∀ x ∈ xs, x ≠ 0#8)
    (hny : ∀ y ∈ ys, y ≠ 0#8) (hS : StrAt dst xs f) (hL : xs.length + ys.length + 1 ≤ L)
    (hbulk : cfg.bulkLimit.any (· < ys.length + 1) = false) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val dst), .ptr (.val src)], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ StrcatArgsOK (paramAt dc.paramAttrs 0) (paramAt dc.paramAttrs 1)
          dst src xs.length ys.length s) ∧
        (ownOut dst L f ∗ ownBytes src π (ys ++ [0#8])) r)
      (fun v _ s _ r => (v = .ret (.ptr (.val dst)) ∧ KeptG s₀ s) ∧
        (ownOut dst L (catCells dst xs ys f) ∗ ownBytes src π (ys ++ [0#8])) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleL_call_builtin_of (args := [.ptr (.val dst), .ptr (.val src)]) (tys := tys)
    hd hf rfl hok rfl rfl rfl
    (fun s => StrcatArgsOK (paramAt dc.paramAttrs 0) (paramAt dc.paramAttrs 1) dst src
      xs.length ys.length s)
    (ownOut dst L f ∗ ownBytes src π (ys ++ [0#8]))
    (ownOut dst L (catCells dst xs ys f) ∗ ownBytes src π (ys ++ [0#8]))
    (fun w => w = .ptr (.val dst)) (fun a b => MemOnly a b ∧ globOf b.mem = globOf a.mem)
    (fun _ _ h => ⟨MemOnly.pop _ h.1, h.2⟩) rfl
    (fun o s hc => run_checkArgs_of _ _ _ _ o s fun x hx => ?_) (fun s₁ hc => ?_) s₀).conseq
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨⟨w, hv, hw⟩, hM, hg⟩, hr⟩ =>
      ⟨⟨by rw [hv, hw], keptG_of_memOnly hM hg⟩, hr⟩)
    (fun _ _ _ _ h => h)
  · simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact run_checkAttrs_ptrDecl hp0 dst o s hc.2.2.2.2.1
    · exact run_checkAttrs_ptrDecl hp1 src o s hc.2.2.2.2.2
  · have hx := ltripleL_exec_strcat (w := w) (cfg := cfg) (m := m)
      (envOf d dc [.ptr (.val dst), .ptr (.val src)] tys site) dc dst src π L f xs ys hnx hny hS
      hL hbulk (pushEnv (envOf d dc [.ptr (.val dst), .ptr (.val src)] tys site) s₁)
      ⟨hc.1.1, passesPtr_pushEnv hc.1.2 henR⟩ ⟨hc.2.1.1, passesPtr_pushEnv hc.2.1.2 henR⟩
      hc.2.2.1 (passesPtr_pushEnv hc.2.2.2.1 henW)
    exact hx.conseq (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨hv, hM, hg⟩, hr⟩ => ⟨⟨⟨_, hv, rfl⟩, hM, hg⟩, hr⟩)
      (fun _ _ _ _ h => h)

end

end LLVM2Lean.IR.Own
