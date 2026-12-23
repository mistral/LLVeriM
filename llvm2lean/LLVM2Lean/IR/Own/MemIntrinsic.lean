import LLVM2Lean.IR.Own.BuiltinMem
import LLVM2Lean.IR.Own.Intrinsic
import LLVM2Lean.IR.Own.LoadCheck
import LLVM2Lean.IR.Memory.Model.SepBulk
import LLVM2Lean.IR.Spec.MemIntrinsic

/-!
# The memory intrinsics over owned memory

`IR/Own/Intrinsic.lean` leaves a memory-touching intrinsic to a local specification of its step;
this module gives `llvm.memcpy`, `llvm.memmove` and `llvm.memset` of a defined length `n ≠ 0`, not
volatile (`i1 false`), under no `bulkLimit` cap (docs: intrinsic functions, "Standard C library
intrinsics"). Each replaces the intrinsic by its whole-state specification
(`IR/Spec/MemIntrinsic.lean`) through `LTriple.ofWPGuard`, then runs the memory's operation through
its locality (`LTriple.memOp`), whose global part is unchanged, so a fact on the state passes when
a write that keeps the global part keeps it (`hkeep`):

* **the steps**: `ltripleL_memcpy_owned` (the destination's `n` cells owned in full whatever they
  hold, `ownOut`, and the source's bytes `bs` at any permission, `ownArr`, two blocks; after, the
  destination holds `bs`), `ltripleL_memset_owned` (after, the cells hold `setBytes v n`) and
  `ltripleL_memmove_arr` (both ranges inside one array owned in full, which may overlap; after, the
  array holds `moveBytes bs dd ds n`, the source's bytes read before the write). The destination
  and the source are two pointers into the array, at offsets `dd` and `ds` from its start, each
  with its own roots (a callee's two parameters, `memmove_arr_localG`);
* **on the fast path** (`StG.accessFree`), `@[lspec]` for the walk: `lspec_memcpy`, `lspec_memset`
  and `lspec_memmove_shift` (`memmove(a + k, a, n)`, the source the array's start);
* **under any activations** (`lspec_memcpy_policed`, `lspec_memmove_policed`,
  `lspec_memset_policed`, passed in `specs […]`): the access policy lets the source's read pass with
  the state unchanged (`PolRead`) and the destination's write pass to a state where a fact `Ψ`
  holds (`PolPass`, `IR/Own/Policy.lean`), as inside a function under `memory(argmem: readwrite)`;
* the guards: a read guard of the source and a write guard of the destination at alignment 1
  (`AccessOK`); a sub-range of a guarded range is guarded too, through any pointer to it
  (`AccessOK.sub_at`, `AccessOK.sub`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-- **The guard of a sub-range at alignment 1**: `sz` bytes from offset `d` inside a range of `n`
bytes from `q` that its guard covers, for the same access, no offset past `2⁶⁴`
(`AccessOK.sub_at` at `q.add d`). -/
theorem AccessOK.sub {g : Glob} {q : Ptr} {n a d sz : Nat} {acc : Mem.Access}
    (h : AccessOK g q n a acc) (hd : d + sz ≤ n) (hnw : q.off.toNat + n < 2 ^ 64) :
    AccessOK g (q.add d) sz 1 acc :=
  h.sub_at rfl (Ptr.add_off_toNat q (by omega)) hd

/-- **`memcpy` of `|bs| ≠ 0` bytes between owned areas, through the lens** (`memcpy_localG`): the
destination's cells in full whatever they hold, the source's bytes `bs` at any permission; after,
the destination holds `bs` and the source is unchanged. The fact `Φ` gives both guards and passes
a write that keeps the global part (`hkeep`); the frame `F` passes; no error. -/
theorem ltripleL_memcpy_owned (d s : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte)
    (bs : List Byte) (hn : bs.length ≠ 0) (Φ : St → Prop)
    (hG : ∀ st, Φ st → AccessOK (glob (stL.get st)) s bs.length 1 .read ∧
      AccessOK (glob (stL.get st)) d bs.length 1 .write)
    (hkeep : ∀ st m, Φ st → glob m = glob (stL.get st) → Φ (stL.set m st)) (F : OwnP)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.memcpy (.val d) (.val s) bs.length) : M Unit)
      (fun _ st _ r => Φ st ∧ ((ownOut d bs.length f ∗ ownArr s π bs) ∗ F) r)
      (fun _ _ st _ r => Φ st ∧ ((ownArr d Perm.full bs ∗ ownArr s π bs) ∗ F) r) QE D := by
  rw [memWrite_memcpy]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False) (memcpy_localG d s π f bs hn)
    (fun _ st _ => Φ st) (fun _ _ st _ => Φ st) (fun _ st _ h => hG st h)
    (fun _ _ st _ m' h hg => hkeep st m' h hg) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro o st hi res ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro v o st hi res ⟨a, b, hj, ha, hg, hb⟩
    exact ⟨hg, b, a, hj.comm, hb, ha⟩
  · rintro e st hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-- **`llvm.memcpy` of `n ≠ 0` bytes, not volatile, for the walk**: on the fast path and under no
`bulkLimit` cap (`Spec.exec_memcpy`), `ltripleL_memcpy_owned` at `|bs| = n`; the intrinsic answers
`void`. -/
@[lspec] theorem lspec_memcpy {wd : Nat} (d s : Ptr) (n : BitVec wd) (t₁ t₂ t₄ rt : Ty) (va : Bool)
    (cfg : SemCfg) (π : Perm) (f : BlockId × Nat → Option Byte)
    (bs : List Byte) (hn : bs.length = n.toNat) (hz : n.toNat ≠ 0)
    (hb : cfg.bulkLimit.any (· < n.toNat) = false) (Φ : St → Prop)
    (hG : ∀ st, Φ st → st.accessFree = true ∧ AccessOK (glob (stL.get st)) s n.toNat 1 .read ∧
      AccessOK (glob (stL.get st)) d n.toNat 1 .write)
    (hkeep : ∀ st m, Φ st → glob m = glob (stL.get st) → Φ (stL.set m st)) (F : OwnP)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (Intrinsic.exec .memcpy [.ptr (.val d), .ptr (.val s), .int wd (.val n),
        .int 1 (.val 0#1)] ⟨[t₁, t₂, .int wd, t₄], rt, va⟩ cfg)
      (fun _ st _ r => Φ st ∧ ((ownOut d n.toNat f ∗ ownArr s π bs) ∗ F) r)
      (fun v _ st _ r => v = .unit ∧ Φ st ∧ ((ownArr d Perm.full bs ∗ ownArr s π bs) ∗ F) r)
      QE D := by
  refine LTriple.ofWPGuard (fun Q E => Spec.exec_memcpy d s n t₁ t₂ t₄ rt va cfg
    Q E) (fun _ st _ _ h => ⟨(hG st h.1).1, hb⟩) ?_
  have h := ltripleL_memcpy_owned d s π f bs (by omega) Φ
    (fun st hs => by rw [hn]; exact (hG st hs).2) hkeep F QE D
  rw [← hn]
  exact LTriple.bind h fun _ => LTriple.ret fun _ _ _ _ hp => ⟨rfl, hp⟩

/-- **`memset` of `n ≠ 0` copies of `v` into owned cells, through the lens** (`memset_localG`): the
cells in full whatever they hold; after, they hold `setBytes v n`. `Φ`, `hkeep` and `F` as in
`ltripleL_memcpy_owned`. -/
theorem ltripleL_memset_owned (d : Ptr) (v : PVal 8) (n : Nat) (hn : n ≠ 0)
    (f : BlockId × Nat → Option Byte) (Φ : St → Prop)
    (hG : ∀ st, Φ st → AccessOK (glob (stL.get st)) d n 1 .write)
    (hkeep : ∀ st m, Φ st → glob m = glob (stL.get st) → Φ (stL.set m st)) (F : OwnP)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.memset (.val d) v n) : M Unit)
      (fun _ st _ r => Φ st ∧ (ownOut d n f ∗ F) r)
      (fun _ _ st _ r => Φ st ∧ (ownArr d Perm.full (setBytes v n) ∗ F) r) QE D := by
  rw [memWrite_memset]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False) (memset_localG d v n hn Perm.full f)
    (fun _ st _ => Φ st) (fun _ _ st _ => Φ st) (fun _ st _ h => hG st h)
    (fun _ _ st _ m' h hg => hkeep st m' h hg) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro o st hi res ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro _ o st hi res ⟨a, b, hj, ha, hg, hb⟩
    refine ⟨hg, b, a, hj.comm, ?_, ha⟩
    unfold ownArr
    rw [List.length_replicate]
    refine blockPt_congr hb fun l ⟨_, h1, h2⟩ => ?_
    simp only [arrCells, List.getElem?_replicate]
    rw [ite_eq_left (by omega)]
  · rintro e st hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-- The bytes of `bs` after a move of `n` bytes from offset `ds` to offset `dd`, both inside it: the
destination holds the source's bytes as they were before the write. -/
def moveBytes (bs : List Byte) (dd ds n : Nat) : List Byte :=
  bs.take dd ++ (bs.drop ds).take n ++ bs.drop (dd + n)

/-- A move inside `bs` keeps its length. -/
theorem length_moveBytes {bs : List Byte} {dd ds n : Nat} (hd : dd + n ≤ bs.length)
    (hs : ds + n ≤ bs.length) : (moveBytes bs dd ds n).length = bs.length := by
  simp only [moveBytes, List.length_append, List.length_take, List.length_drop]; omega

/-- **`memmove` inside one owned array** (`Op.memmove`), `n ≠ 0` bytes from `s` to `d`, two
pointers into the array `bs` owned in full at `q`, at offsets `ds` and `dd` from its start, the
two ranges free to overlap: after, the array holds `moveBytes bs dd ds n`; the global part is
unchanged; no failure. `d` and `s` may carry other roots than `q` (`ownArr` reads the block and the
offset only). The array's record and every cell either range covers are owned in full, which the
write and the read need (`memmove_localG` asks the same of an area of any shape). -/
theorem memmove_arr_localG (q d s : Ptr) (bs : List Byte) (dd ds n : Nat) (hn : n ≠ 0)
    (hdb : d.blk = q.blk) (hdo : d.off.toNat = q.off.toNat + dd)
    (hsb : s.blk = q.blk) (hso : s.off.toNat = q.off.toNat + ds)
    (hd : dd + n ≤ bs.length) (hs : ds + n ≤ bs.length) :
    LocalG Mem (Op.memmove (.val d) (.val s) n)
      (fun g => AccessOK g s n 1 .read ∧ AccessOK g d n 1 .write)
      (ownArr q Perm.full bs) (fun _ => ownArr q Perm.full (moveBytes bs dd ds n))
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec_w
  intro m b c _ hG hj hb
  have hi : infoOf m q.blk = some .alive := Res.info_of_join hj hb.2.2.1
  have hc : ∀ l, cellsIn q.blk q.off.toNat bs.length l → cellOf m l = some (arrCells q bs l) :=
    fun l hl => Res.cell_of_join hj (hb.1 l hl)
  obtain ⟨ks, -, hks, hcks⟩ := check_of_guard hG.1 (by rw [hsb]; exact hi) (by decide)
    (fun h => nomatch h)
  obtain ⟨kd, -, -, hckd⟩ := check_of_guard hG.2 (by rw [hdb]; exact hi) (by decide) (fun _ => rfl)
  have hbytes : m.bytesOf ks s n = (bs.drop ds).take n := by
    simp only [Mem.bytesOf, hsb, hks, Mem.readBytes, ite_false, reduceCtorEq, hso]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      have hin : cellsIn q.blk q.off.toNat bs.length (q.blk, q.off.toNat + ds + i) :=
        ⟨rfl, by omega, by simp at h1; show _ < _; omega⟩
      simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, contents_of_cellOf (hc _ hin),
        arrCells]
      rw [show q.off.toNat + ds + i - q.off.toNat = ds + i by omega,
        List.getElem?_eq_getElem (by simp at h1; omega)]
      rfl
  have hrun : MemModel.run (μ := Mem) (Op.memmove (.val d) (.val s) n) m =
      .ok ((), m.writeBytes q.blk (q.off.toNat + dd) ((bs.drop ds).take n)) := by
    show unitAns (m.memmove (.val d) (.val s) n) = _
    rcases memmove_congr (m₁ := m) (m₂ := m) (d := d) (s := s) rfl rfl hn rfl with
      ⟨e, h₁, -⟩ | ⟨ks', hks', h₁, -⟩
    · exfalso
      unfold Mem.memmove at h₁
      simp [hn, hcks, hckd, bind, Except.bind, pure, Except.pure] at h₁
    · rw [hks', Except.ok.injEq] at hcks
      subst hcks
      rw [h₁, hbytes, hdb, hdo]; rfl
  have hfp : MemModel.fp (μ := Mem) (Op.memmove (.val d) (.val s) n) m = _ :=
    (fp_memmove _ _ _ m).trans (fp_memcpy_val hn)
  have hlen : ((bs.drop ds).take n).length = n := by simp; omega
  have hsub : ∀ l, cellsIn q.blk (q.off.toNat + dd) n l → cellsIn q.blk q.off.toNat bs.length l :=
    fun l ⟨h1, h2, h3⟩ => ⟨h1, by omega, by omega⟩
  refine ⟨fun l hl' _ => ?_, fun k' hk' _ => ?_, ?_⟩
  · rw [hfp] at hl'
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hl'
    rw [hdb] at h1
    rw [hdo] at h2 h3
    exact ⟨_, hb.1 l (hsub l ⟨h1, h2, h3⟩)⟩
  · rw [hfp] at hk'; exact hk'.elim
  · rw [hrun]
    refine ⟨rfl, ?_⟩
    unfold ownArr
    rw [length_moveBytes hd hs]
    refine blockPt_after hb (fun l => cellOf_writeBytes_isSome _ _ _ _ l) (fun _ => rfl)
      (fun l hl' => ?_) hi
    obtain ⟨h1, h2, h3⟩ := hl'
    have hsp := getElem?_splice bs ((bs.drop ds).take n) (d := dd) (by rw [hlen]; omega)
      (l.2 - q.off.toNat)
    rw [hlen] at hsp
    simp only [arrCells, moveBytes, hsp]
    by_cases hw : cellsIn q.blk (q.off.toNat + dd) n l
    · rw [cellOf_writeBytes_in (by rw [hlen]; exact hw) (by rw [hc l ⟨h1, h2, h3⟩]; rfl),
        ite_eq_left (by obtain ⟨-, h4, h5⟩ := hw; omega)]
      congr 2; omega
    · rw [cellOf_writeBytes_of_not _ _ _ _ _ (by rw [hlen]; exact hw), hc l ⟨h1, h2, h3⟩,
        ite_eq_right (fun ⟨h4, h5⟩ => hw ⟨h1, by omega, by omega⟩)]
      rfl

/-- **`memmove` inside one owned array, through the lens** (`memmove_arr_localG`), from `s` to `d`,
two pointers into it. `Φ` gives the source's read guard and the destination's write guard. -/
theorem ltripleL_memmove_arr (q d s : Ptr) (bs : List Byte) (dd ds n : Nat) (hn : n ≠ 0)
    (hdb : d.blk = q.blk) (hdo : d.off.toNat = q.off.toNat + dd)
    (hsb : s.blk = q.blk) (hso : s.off.toNat = q.off.toNat + ds)
    (hd : dd + n ≤ bs.length) (hs : ds + n ≤ bs.length) (Φ : St → Prop)
    (hG : ∀ st, Φ st → AccessOK (glob (stL.get st)) s n 1 .read ∧
      AccessOK (glob (stL.get st)) d n 1 .write)
    (hkeep : ∀ st m, Φ st → glob m = glob (stL.get st) → Φ (stL.set m st)) (F : OwnP)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.memmove (.val d) (.val s) n) : M Unit)
      (fun _ st _ r => Φ st ∧ (ownArr q Perm.full bs ∗ F) r)
      (fun _ _ st _ r => Φ st ∧ (ownArr q Perm.full (moveBytes bs dd ds n) ∗ F) r) QE D := by
  rw [memWrite_memmove]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False)
    (memmove_arr_localG q d s bs dd ds n hn hdb hdo hsb hso hd hs)
    (fun _ st _ => Φ st) (fun _ _ st _ => Φ st) (fun _ st _ h => hG st h)
    (fun _ _ st _ m' h hg => hkeep st m' h hg) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro o st hi res ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro _ o st hi res ⟨a, b, hj, ha, hg, hb⟩
    exact ⟨hg, b, a, hj.comm, hb, ha⟩
  · rintro e st hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-- **`llvm.memmove` of `n ≠ 0` bytes from an owned array's start `q` to `q + dd`, not volatile, on
the fast path, for the walk** (`Spec.exec_memmove`, `ltripleL_memmove_arr`): the shape of
`memmove(a + k, a, n)`, which shifts the start of an array; the destination may overlap the
source. -/
@[lspec] theorem lspec_memmove_shift {wd : Nat} (q : Ptr) (dd : Nat) (n : BitVec wd)
    (t₁ t₂ t₄ rt : Ty) (va : Bool) (cfg : SemCfg) (bs : List Byte)
    (hn : n.toNat ≠ 0) (hd : dd + n.toNat ≤ bs.length)
    (hb : cfg.bulkLimit.any (· < n.toNat) = false) (Φ : St → Prop)
    (hG : ∀ st, Φ st → st.accessFree = true ∧
      (AccessOK (glob (stL.get st)) q n.toNat 1 .read ∧
        AccessOK (glob (stL.get st)) (q.add dd) n.toNat 1 .write) ∧
      q.off.toNat + bs.length < 2 ^ 64)
    (hkeep : ∀ st m, Φ st → glob m = glob (stL.get st) → Φ (stL.set m st)) (F : OwnP)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (Intrinsic.exec .memmove [.ptr (.val (q.add dd)), .ptr (.val q),
        .int wd (.val n), .int 1 (.val 0#1)] ⟨[t₁, t₂, .int wd, t₄], rt, va⟩ cfg)
      (fun _ st _ r => Φ st ∧ (ownArr q Perm.full bs ∗ F) r)
      (fun v _ st _ r => v = .unit ∧ Φ st ∧
        (ownArr q Perm.full (moveBytes bs dd 0 n.toNat) ∗ F) r) QE D := by
  by_cases hnw : q.off.toNat + bs.length < 2 ^ 64
  · have h := ltripleL_memmove_arr q (q.add dd) q bs dd 0 n.toNat hn rfl
      (Ptr.add_off_toNat q (by omega)) rfl rfl hd (by omega) Φ (fun st hs => (hG st hs).2.1)
      hkeep F QE D
    exact LTriple.ofWPGuard (fun Q E => Spec.exec_memmove (q.add dd) q n t₁ t₂ t₄
      rt va cfg Q E) (fun _ st _ _ h => ⟨(hG st h.1).1, hb⟩)
      (LTriple.bind h fun _ => LTriple.ret fun _ _ _ _ hp => ⟨rfl, hp⟩)
  · exact LTriple.of_false fun _ st _ _ h => hnw (hG st h.1).2.2

/-- **`llvm.memset` of `n ≠ 0` copies of `v`, not volatile, for the walk** (`Spec.exec_memset`,
`ltripleL_memset_owned`). -/
@[lspec] theorem lspec_memset {wd : Nat} (d : Ptr) (v : PVal 8) (n : BitVec wd)
    (t₁ t₂ t₄ rt : Ty) (va : Bool) (cfg : SemCfg)
    (f : BlockId × Nat → Option Byte) (hn : n.toNat ≠ 0)
    (hb : cfg.bulkLimit.any (· < n.toNat) = false)
    (Φ : St → Prop)
    (hG : ∀ st, Φ st → st.accessFree = true ∧ AccessOK (glob (stL.get st)) d n.toNat 1 .write)
    (hkeep : ∀ st m, Φ st → glob m = glob (stL.get st) → Φ (stL.set m st)) (F : OwnP)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (Intrinsic.exec .memset [.ptr (.val d), .int 8 v, .int wd (.val n),
        .int 1 (.val 0#1)] ⟨[t₁, t₂, .int wd, t₄], rt, va⟩ cfg)
      (fun _ st _ r => Φ st ∧ (ownOut d n.toNat f ∗ F) r)
      (fun x _ st _ r => x = .unit ∧ Φ st ∧ (ownArr d Perm.full (setBytes v n.toNat) ∗ F) r)
      QE D :=
  LTriple.ofWPGuard (fun Q E => Spec.exec_memset d v n t₁ t₂ t₄ rt va cfg Q E)
    (fun _ st _ _ h => ⟨(hG st h.1).1, hb⟩)
    (LTriple.bind (ltripleL_memset_owned d v n.toNat hn f Φ (fun st h => (hG st h).2) hkeep F QE D)
      fun _ => LTriple.ret fun _ _ _ _ hp => ⟨rfl, hp⟩)


/-! ## Under any activations: the access policy's verdicts -/

/-- **The write check of a memory intrinsic's destination, at the policy's verdict**: where the
policy lets the write of `n` bytes through `q` pass to a policy state where `Ψ` holds
(`PolPass`), the check answers some mask and leaves that state. -/
theorem checkEffect_write_run_of_polPass {Ψ : St → Prop} {s : St} {q : Ptr} {n : Nat}
    (h : PolPass Ψ s q n true) (o : Orc) :
    ∃ p' d, (checkEffect (.val q) n true : M (List Nat)).run o s =
      .ret [] (.ok d, polA.set p' s) ∧ Ψ (polA.set p' s) := by
  obtain ⟨p', d, hp, -, hΨ⟩ := h
  refine ⟨p', d, ?_, hΨ⟩
  rw [checkEffect_eq_policy, run_policyStepObs]
  dsimp only [LReq.blk, ptrBlk]
  rw [hp]

/-- **The write check of a memory intrinsic's destination, its answer discarded, at the policy's
verdict**: from `Φ`, whose states the policy lets the write pass from to a state of `Ψ`; the owned
frame `F` passes; never UB. -/
theorem ltripleL_discard_checkEffect_polPass (q : Ptr) (n : Nat) (Φ Ψ : St → Prop)
    (hR : ∀ s, Φ s → PolPass Ψ s q n true) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (discard (checkEffect (.val q) n true) : M Unit)
      (fun _ s _ r => Φ s ∧ F r) (fun _ _ s _ r => Ψ s ∧ F r) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hRr, hP, hF⟩ => ?_⟩
  obtain ⟨p', d, hx, hΨ⟩ := checkEffect_write_run_of_polPass (hR s hP) o
  rw [wp_eq, discard_eq_bind, SemM.run_bind, hx, T.ret_bind, T.prepend_nil]
  exact ⟨hwf, b, c, hj, r₁, r₂, hr, hRr, hΨ, hF⟩

/-- **`llvm.memmove` of `n ≠ 0` bytes inside one owned array, under any activations** (`specs […]`
form; `Spec.exec_memmove_checked`, `ltripleL_memmove_arr`): from `s` to `d`, two pointers into the
array at offsets `ds` and `dd` from its start, each with its own roots (a callee's parameters).
From `Φ`, the policy lets the source's read pass unchanged (`PolRead`) and the destination's write
pass to a state of `Ψ` (`PolPass`); `Ψ` gives the guards and survives the write. -/
theorem lspec_memmove_policed {wd : Nat} (q d s : Ptr) (bs : List Byte) (dd ds : Nat)
    (n : BitVec wd) (t₁ t₂ t₄ rt : Ty) (va : Bool) (cfg : SemCfg)
    (hn : n.toNat ≠ 0) (hdb : d.blk = q.blk) (hdo : d.off.toNat = q.off.toNat + dd)
    (hsb : s.blk = q.blk) (hso : s.off.toNat = q.off.toNat + ds)
    (hd : dd + n.toNat ≤ bs.length) (hs : ds + n.toNat ≤ bs.length)
    (hb : cfg.bulkLimit.any (· < n.toNat) = false) (Φ Ψ : St → Prop)
    (hR : ∀ st, Φ st → PolRead st s n.toNat ∧ PolPass Ψ st d n.toNat true)
    (hG : ∀ st, Ψ st → AccessOK (glob (stL.get st)) s n.toNat 1 .read ∧
      AccessOK (glob (stL.get st)) d n.toNat 1 .write)
    (hkeep : ∀ st m, Ψ st → glob m = glob (stL.get st) → Ψ (stL.set m st)) (F : OwnP)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (Intrinsic.exec .memmove [.ptr (.val d), .ptr (.val s), .int wd (.val n),
        .int 1 (.val 0#1)] ⟨[t₁, t₂, .int wd, t₄], rt, va⟩ cfg)
      (fun _ st _ r => Φ st ∧ (ownArr q Perm.full bs ∗ F) r)
      (fun v _ st _ r => v = .unit ∧ Ψ st ∧
        (ownArr q Perm.full (moveBytes bs dd ds n.toNat) ∗ F) r) QE D :=
  LTriple.ofWPGuard (fun Q E => Spec.exec_memmove_checked d s n t₁ t₂ t₄ rt va cfg Q E)
    (fun _ st _ _ h => ⟨hb, hn, fun o => checkRead_run_of_polRead (hR st h.1).1 o⟩)
    (LTriple.bind (ltripleL_discard_checkEffect_polPass d n.toNat Φ Ψ (fun st h => (hR st h).2)
        (ownArr q Perm.full bs ∗ F) QE D) fun _ =>
      LTriple.bind (ltripleL_memmove_arr q d s bs dd ds n.toNat hn hdb hdo hsb hso hd hs Ψ hG
        hkeep F QE D) fun _ => LTriple.ret fun _ _ _ _ hp => ⟨rfl, hp⟩)

/-- **`llvm.memcpy` of `n ≠ 0` bytes between owned areas, under any activations** (`specs […]`
form; `Spec.exec_memcpy_checked`, `ltripleL_memcpy_owned`): the verdicts as in
`lspec_memmove_policed`. -/
theorem lspec_memcpy_policed {wd : Nat} (d s : Ptr) (n : BitVec wd) (t₁ t₂ t₄ rt : Ty)
    (va : Bool) (cfg : SemCfg) (π : Perm) (f : BlockId × Nat → Option Byte)
    (bs : List Byte) (hn : bs.length = n.toNat) (hz : n.toNat ≠ 0)
    (hb : cfg.bulkLimit.any (· < n.toNat) = false) (Φ Ψ : St → Prop)
    (hR : ∀ st, Φ st → PolRead st s n.toNat ∧ PolPass Ψ st d n.toNat true)
    (hG : ∀ st, Ψ st → AccessOK (glob (stL.get st)) s n.toNat 1 .read ∧
      AccessOK (glob (stL.get st)) d n.toNat 1 .write)
    (hkeep : ∀ st m, Ψ st → glob m = glob (stL.get st) → Ψ (stL.set m st)) (F : OwnP)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (Intrinsic.exec .memcpy [.ptr (.val d), .ptr (.val s), .int wd (.val n),
        .int 1 (.val 0#1)] ⟨[t₁, t₂, .int wd, t₄], rt, va⟩ cfg)
      (fun _ st _ r => Φ st ∧ ((ownOut d n.toNat f ∗ ownArr s π bs) ∗ F) r)
      (fun v _ st _ r => v = .unit ∧ Ψ st ∧ ((ownArr d Perm.full bs ∗ ownArr s π bs) ∗ F) r)
      QE D := by
  refine LTriple.ofWPGuard (fun Q E => Spec.exec_memcpy_checked d s n t₁ t₂ t₄ rt va cfg Q E)
    (fun _ st _ _ h => ⟨hb, hz, fun o => checkRead_run_of_polRead (hR st h.1).1 o⟩) ?_
  have h := ltripleL_memcpy_owned d s π f bs (by omega) Ψ
    (fun st hs => by rw [hn]; exact hG st hs) hkeep F QE D
  rw [← hn]
  exact LTriple.bind (ltripleL_discard_checkEffect_polPass d bs.length Φ Ψ
      (fun st h => by rw [hn]; exact (hR st h).2) ((ownOut d bs.length f ∗ ownArr s π bs) ∗ F) QE D)
    fun _ => LTriple.bind h fun _ => LTriple.ret fun _ _ _ _ hp => ⟨rfl, hp⟩

/-- **`llvm.memset` of `n ≠ 0` copies of `v` into owned cells, under any activations** (`specs […]`
form; `Spec.exec_memset_checked`, `ltripleL_memset_owned`): from `Φ`, the policy lets the write
pass to a state of `Ψ`; `Ψ` gives the guard and survives the write. -/
theorem lspec_memset_policed {wd : Nat} (d : Ptr) (v : PVal 8) (n : BitVec wd)
    (t₁ t₂ t₄ rt : Ty) (va : Bool) (cfg : SemCfg)
    (f : BlockId × Nat → Option Byte) (hn : n.toNat ≠ 0)
    (hb : cfg.bulkLimit.any (· < n.toNat) = false)
    (Φ Ψ : St → Prop) (hR : ∀ st, Φ st → PolPass Ψ st d n.toNat true)
    (hG : ∀ st, Ψ st → AccessOK (glob (stL.get st)) d n.toNat 1 .write)
    (hkeep : ∀ st m, Ψ st → glob m = glob (stL.get st) → Ψ (stL.set m st)) (F : OwnP)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (Intrinsic.exec .memset [.ptr (.val d), .int 8 v, .int wd (.val n),
        .int 1 (.val 0#1)] ⟨[t₁, t₂, .int wd, t₄], rt, va⟩ cfg)
      (fun _ st _ r => Φ st ∧ (ownOut d n.toNat f ∗ F) r)
      (fun x _ st _ r => x = .unit ∧ Ψ st ∧ (ownArr d Perm.full (setBytes v n.toNat) ∗ F) r)
      QE D :=
  LTriple.ofWPGuard (fun Q E => Spec.exec_memset_checked d v n t₁ t₂ t₄ rt va cfg Q E)
    (fun _ _ _ _ _ => ⟨hb, hn⟩)
    (LTriple.bind (ltripleL_discard_checkEffect_polPass d n.toNat Φ Ψ hR (ownOut d n.toNat f ∗ F)
        QE D) fun _ =>
      LTriple.bind (ltripleL_memset_owned d v n.toNat hn f Ψ hG hkeep F QE D)
        fun _ => LTriple.ret fun _ _ _ _ hp => ⟨rfl, hp⟩)

end

end LLVM2Lean.IR.Own
