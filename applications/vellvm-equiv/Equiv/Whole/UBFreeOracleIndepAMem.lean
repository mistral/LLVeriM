import Equiv.Whole.UBFreeOracleIndepAFrame
import Equiv.Whole.UBFreeOracleIndepBMemOps

/-!
# `InvOwn4` across the memory instructions

The invariant is `InvOwn4`
(`UBFreeOracleIndepARoute.lean`); this file defines no second form of it. It covers the steps of
`fnStep` (`IR/Sem/Step.lean:1225`) that `.ops` (`UBFreeOracleIndepAOps.lean`, whose `keeps_exec`
excludes them by `hc`/`hld`/`hst`) and `.frame` (`alloca`) leave out, and that change memory:

| F4 step | `LLVM2Lean` source | memory change | lemma |
|---|---|---|---|
| `load` (`instL4`: `memTyL t`) | `Sem/Inst.lean:650`, `memAccess`'s `.load` (`maskUnread` view only) | none (result: `intV_loadViaUB`) | `invOwn4_pushReg` |
| `store` (`instL4`: `memTyL t`) | `Sem/Inst.lean:658`, `Mem.storeVia` | `writeBytes` of `encode t v` (no fragment, `notFrag_encode`) | `memCopyOk_storeVia` |
| `llvm.memcpy`/`memmove` (`callL4`) | `beginCall`'s intrinsic arm (`Sem/Step.lean:883`), `Mem.memcpy`/`memmove` (`Mem.lean:1779`/`1795`), `maskCopied` | `writeBytes` of `bytesOf`: poison or old bytes | `memCopyOk_memcpy`, `_memmove`, `_maskCopied` |
| `llvm.memset` (`callL4`) | `Mem.memset` (`Mem.lean:1807`) | `writeBytes` of one non-fragment byte | `memCopyOk_memset` |

All four memory changes are **copies** (`MemCopyOk`): they keep the frames and every block's
metadata, and every fragment byte afterwards was already a fragment byte somewhere before (a copy
moves fragments, a store or a memset writes none). That is all `InvOwn4` needs:
`invOwn4_memCopy` carries it across any `MemCopyOk` change at the same machine state, and
`invOwn4_push` across a step that also pushes an owned register (the step's result: `unit` for a
store and an intrinsic, a decoded `memTyL` value for a load, which holds no pointer: `IntV`).

The run-level form is `CopyRun` (`.ops`'s `Keeps` with memory related by `MemCopyOk` instead of
equal). The three instruction cases of `FnStepCase` at a load, a store and an inline memory
intrinsic are reduced to `CopyRun` facts about the step's run plus `invOwn4_pushReg`; those
run-level lemmas are in `UBFreeOracleIndepAMemRun.lean`.

**Status: proved**. Proved here, with no `sorry`: `MemCopyOk` and its
instances (`memcpy`, `memmove`, `memset`, the masks, a `memTyL` store), `invOwn4_memCopy`,
`invOwn4_push`/`_pushReg`, `IntV` and `intV_loadViaUB`. The `CopyRun` facts for the runs of
`fnStep`'s load/store/intrinsic arms (`copyRun_exec_vOwned`, `copyRun_beginCall_intr`,
`invOwn4_fnStep_copy`) are in `UBFreeOracleIndepAMemRun.lean`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAMem

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
  Equiv.Whole.UBFreeOracleIndepAFrame

set_option autoImplicit false

/-! ## Memory changes that only copy bytes -/

/-- **A copy**: the frames and every block's metadata are kept, and every fragment byte of `mm'`
is a fragment byte of `mm` somewhere (a store or a memset writes no fragment, a `memcpy`/`memmove`
moves old bytes, a mask writes poison). -/
structure MemCopyOk (mm mm' : Mem) : Prop where
  frames : mm'.frames = mm.frames
  metaEq : ∀ b, mm'.meta? b = mm.meta? b
  frag : ∀ b o q i as, mm'.byteAt b o = .frag q i as → ∃ b' o', mm.byteAt b' o' = .frag q i as

theorem memCopyOk_refl (mm : Mem) : MemCopyOk mm mm :=
  ⟨rfl, fun _ => rfl, fun b o _ _ _ h => ⟨b, o, h⟩⟩

theorem MemCopyOk.trans {m1 m2 m3 : Mem} (h1 : MemCopyOk m1 m2) (h2 : MemCopyOk m2 m3) :
    MemCopyOk m1 m3 :=
  ⟨h2.frames.trans h1.frames, fun b => (h2.metaEq b).trans (h1.metaEq b), fun b o q i as h => by
    obtain ⟨b', o', h'⟩ := h2.frag b o q i as h
    exact h1.frag b' o' q i as h'⟩

theorem memCopyOk_of_keeps {mm mm' : Mem} (hk : MemKeeps mm mm')
    (hm : ∀ b, mm'.meta? b = mm.meta? b) : MemCopyOk mm mm' :=
  ⟨hk.frames, hm, fun b o _ _ _ h => ⟨b, o, by rw [← hk.bytes]; exact h⟩⟩

theorem blkLive_copy {mm mm' : Mem} (hk : MemCopyOk mm mm') {b : BlockId} (h : BlkLive mm b) :
    BlkLive mm' b := by
  obtain ⟨k, hk', hl⟩ := h
  exact ⟨k, by rw [hk.metaEq]; exact hk', hl⟩

theorem transfer_copy {mm mm' : Mem} (hk : MemCopyOk mm mm') (d : Nat) : Transfer mm mm' d :=
  fun b hb ho => ⟨blkLive_copy hk hb, fun i ⟨fr, h1, h2⟩ => ho i ⟨fr, by rw [← hk.frames]; exact h1, h2⟩⟩

theorem memFragOk_copy {mm mm' : Mem} (h : MemFragOk mm) (hk : MemCopyOk mm mm') :
    MemFragOk mm' := by
  intro b o q i as hb
  obtain ⟨b', o', hb'⟩ := hk.frag b o q i as hb
  obtain ⟨⟨k, h1, h2⟩, h3⟩ := h b' o' q i as hb'
  exact ⟨⟨k, by rw [hk.metaEq]; exact h1, h2⟩, by rw [hk.frames]; exact h3⟩

/-! ## The instances -/

/-- A write of bytes that are each a non-fragment or a fragment found in `mm`. -/
theorem memCopyOk_writeBytes (mm : Mem) (b0 : BlockId) (o0 : Nat) (bs : List Byte)
    (hbs : ∀ x ∈ bs, ∀ q i as, x = .frag q i as → ∃ b' o', mm.byteAt b' o' = .frag q i as) :
    MemCopyOk mm (mm.writeBytes b0 o0 bs) := by
  refine ⟨rfl, fun _ => rfl, fun b o q i as h => ?_⟩
  rw [Mem.byteAt_writeBytes] at h
  split at h
  · exact hbs _ (List.getElem_mem _) q i as h
  · exact ⟨b, o, h⟩

/-- A write of non-fragment bytes (`NotFrag`, `UBFreeOracleIndepBMem.lean:77`). -/
theorem memCopyOk_writeBytes_notFrag (mm : Mem) (b0 : BlockId) (o0 : Nat) (bs : List Byte)
    (hbs : ∀ x ∈ bs, UBFreeOracleIndepB.NotFrag x) : MemCopyOk mm (mm.writeBytes b0 o0 bs) :=
  memCopyOk_writeBytes mm b0 o0 bs fun x hx q i as he => by
    have := hbs x hx; rw [he] at this; exact this.elim

/-- The bytes a copy reads (`Mem.bytesOf`, `Mem.lean:1038`): poison from a dead block, else the
source's bytes. -/
theorem bytesOf_frag (mm : Mem) (k : BlockMeta) (p : Ptr) (n : Nat) :
    ∀ x ∈ mm.bytesOf k p n, ∀ q i as, x = .frag q i as → ∃ b' o', mm.byteAt b' o' = .frag q i as := by
  intro x hx q i as he
  unfold Mem.bytesOf at hx
  split at hx
  · have := UBFreeOracleIndepB.notFrag_poisons n x hx; rw [he] at this; exact this.elim
  · simp only [Mem.readBytes, List.mem_map, List.mem_range] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact ⟨p.blk, p.off.toNat + j, he⟩

theorem memCopyOk_memcpy {mm mm' : Mem} {dst src : PPtr} {len : Nat}
    (h : mm.memcpy dst src len = .ok mm') : MemCopyOk mm mm' := by
  by_cases hl : len = 0
  · unfold Mem.memcpy at h; simp only [hl, ↓reduceIte] at h; cases h; exact memCopyOk_refl mm
  · obtain ⟨d, s, rfl, rfl⟩ := Mem.memcpy_ok_val h hl
    obtain ⟨ks, kd, -, -, -, -, rfl⟩ := Mem.memcpy_eq_ok h hl
    exact memCopyOk_writeBytes _ _ _ _ (bytesOf_frag mm ks s len)

theorem memCopyOk_memmove {mm mm' : Mem} {dst src : PPtr} {len : Nat}
    (h : mm.memmove dst src len = .ok mm') : MemCopyOk mm mm' := by
  by_cases hl : len = 0
  · unfold Mem.memmove at h; simp only [hl, ↓reduceIte] at h; cases h; exact memCopyOk_refl mm
  · obtain ⟨d, s, rfl, rfl⟩ := Mem.memmove_ok_val h hl
    obtain ⟨ks, kd, -, -, rfl⟩ := Mem.memmove_eq_ok h hl
    exact memCopyOk_writeBytes _ _ _ _ (bytesOf_frag mm ks s len)

theorem memCopyOk_memset {mm mm' : Mem} {dst : PPtr} {v : PVal 8} {len : Nat}
    (h : mm.memset dst v len = .ok mm') : MemCopyOk mm mm' := by
  unfold Mem.memset at h
  by_cases h0 : len = 0
  · simp only [h0, ite_true] at h; cases h; exact memCopyOk_refl mm
  · simp only [h0, ite_false, bind, Except.bind, pure, Except.pure] at h
    cases hd : Mem.deref dst len 1 with
    | error e => rw [hd] at h; cases h
    | ok d =>
      rw [hd] at h
      simp only at h
      cases hk : mm.check d len 1 .write with
      | error e => rw [hk] at h; cases h
      | ok k =>
        rw [hk] at h
        cases h
        refine memCopyOk_writeBytes_notFrag _ _ _ _ fun x hx => ?_
        rw [List.eq_of_mem_replicate hx]
        cases v <;> trivial

/-- A mask (`Mem.maskUnread`, `Sem/State.lean:1498`): poison bytes only. -/
theorem memCopyOk_maskUnread (mm : Mem) (p : PPtr) (ur : List Nat) :
    MemCopyOk mm (mm.maskUnread p ur) := by
  unfold Mem.maskUnread
  split
  · exact memCopyOk_refl mm
  · split
    · rename_i q
      have : ∀ (l : List Nat) (m0 : Mem), MemCopyOk mm m0 →
          MemCopyOk mm (l.foldl (fun m y => m.writeBytes q.blk y [Byte.poison]) m0) := by
        intro l
        induction l with
        | nil => exact fun _ h => h
        | cons y ys ih =>
          intro m0 h
          exact ih _ (h.trans (memCopyOk_writeBytes_notFrag _ _ _ _ fun x hx => by
            rw [List.mem_singleton.1 hx]; trivial))
      exact this _ _ (memCopyOk_refl mm)
    · exact memCopyOk_refl mm

/-- The poison a copy writes over the bytes its read found unwritten (`Mem.maskCopied`). -/
theorem memCopyOk_maskCopied (mm : Mem) (d s : PPtr) (ur : List Nat) :
    MemCopyOk mm (mm.maskCopied d s ur) := by
  unfold Mem.maskCopied
  split
  · exact memCopyOk_maskUnread _ _ _
  · exact memCopyOk_refl mm

/-- **A store at a memory type of F4** (`instL4`'s `memTyL t`) writes no fragment
(`notFrag_encode`). -/
theorem memCopyOk_storeVia {mm mm' : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (ht : Equiv.Corr.memTyL t = true) (h : mm.storeVia sp t p v a = .ok mm') :
    MemCopyOk mm mm' := by
  obtain ⟨b, o, rfl⟩ := UBFreeOracleIndepB.storeVia_ok_write h
  exact memCopyOk_writeBytes_notFrag _ _ _ _ (UBFreeOracleIndepB.notFrag_encode t ht v)

/-! ## Values of memory types -/

/-- A value built from integers only: what a `load` at a memory type of F4 returns. -/
inductive IntV : Val → Prop
  | int (w : Nat) (v : PVal w) : IntV (.int w v)
  | vec (vs : List Val) : (∀ v ∈ vs, IntV v) → IntV (.vec vs)
  | agg (vs : List Val) : (∀ v ∈ vs, IntV v) → IntV (.agg vs)

theorem IntV.vLive {mm : Mem} {v : Val} (h : IntV v) : VLive mm v := by
  induction h with
  | int w x => exact .int w x
  | vec vs _ ih => exact .vec vs ih
  | agg vs _ ih => exact .agg vs ih

theorem IntV.noLeaf {v : Val} (h : IntV v) : ∀ q, ¬ VPtrLeaf q v := by
  intro q hq
  induction hq with
  | ptr => cases h
  | byte => cases h
  | vec vs v hv _ ih => cases h with | vec _ hall => exact ih (hall v hv)
  | agg vs v hv _ ih => cases h with | agg _ hall => exact ih (hall v hv)

/-- An integer-only value is owned at every depth. -/
theorem IntV.vOwned {mm : Mem} {d : Nat} {v : Val} (h : IntV v) : VOwned mm d v :=
  vOwned_of_noLeaf h.vLive h.noLeaf

mutual
theorem intV_decode : ∀ (t : Ty), Equiv.Corr.memTyL t = true → ∀ bs, IntV (IR.decode t bs)
  | .int w, _, bs => by simp only [IR.decode]; exact .int _ _
  | .vec n (.int w), _, bs => by
    simp only [IR.decode]
    split
    · refine .vec _ fun v hv => ?_
      simp only [List.mem_map] at hv
      obtain ⟨c, -, rfl⟩ := hv
      exact .int _ _
    · split
      · refine .vec _ fun v hv => ?_
        obtain ⟨x, rfl⟩ := UBFreeOracleIndepB.unpackLanes_int w _ _ _ v hv
        exact .int _ _
      · refine .vec _ fun v hv => ?_
        simp only [List.mem_replicate] at hv
        rw [hv.2]; exact .int _ _
  | .arr n e, ht, bs => by
    simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at ht
    simp only [IR.decode]
    refine .agg _ fun v hv => ?_
    simp only [List.mem_map] at hv
    obtain ⟨c, -, rfl⟩ := hv
    exact intV_decode e ht.2 _
  | .struct false ts, ht, bs => by
    simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at ht
    simp only [IR.decode]
    exact .agg _ (intV_decodeFields ts ht.2 bs 0)
theorem intV_decodeFields : ∀ (ts : List Ty), Equiv.Corr.memTyLL ts = true →
    ∀ bs off, ∀ v ∈ IR.decodeFields false ts bs off, IntV v
  | [], _, _, _ => by simp [IR.decodeFields]
  | t :: ts, ht, bs, off => by
    simp only [Equiv.Corr.memTyLL, Bool.and_eq_true] at ht
    intro v hv
    simp only [IR.decodeFields, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact intV_decode t ht.1 _
    · exact intV_decodeFields ts ht.2 _ _ v hv
end

/-- **A `load` at a memory type of F4 returns an integer-only value** (`loadViaUB_ok_decode`). -/
theorem intV_loadViaUB {mm : Mem} {bar : List (Nat × Nat)} {sp : AccSpace} {t : Ty} {p : PPtr}
    {a : Nat} {v : Val} (ht : Equiv.Corr.memTyL t = true) (h : mm.loadViaUB bar sp t p a = .ok v) :
    IntV v := by
  obtain ⟨bs, rfl⟩ := UBFreeOracleIndepB.loadViaUB_ok_decode h
  exact intV_decode t ht bs

/-! ## The invariant -/

/-- **Any copy** keeps the invariant at the same machine state. -/
theorem invOwn4_memCopy {c : MState CallTarget CallFrame Ret} {s s' : St} (h : InvOwn4 (c, s))
    (hk : MemCopyOk s.mem s'.mem) : InvOwn4 (c, s') := by
  have hM : MemFragOk s'.mem := memFragOk_copy h.1 hk
  have hT := transfer_copy hk
  refine ⟨hM, ?_⟩
  have h2 := h.2
  cases c with
  | call c st =>
    obtain ⟨hl, ha, hS⟩ := h2
    exact ⟨by rw [hk.frames]; exact hl, fun v hv => vOwned_transfer (ha v hv) (hT _),
      stOwned_transfer hS fun d _ => hT d⟩
  | exec fr st =>
    obtain ⟨hl, hS⟩ := h2
    exact ⟨by rw [hk.frames]; exact hl, stOwned_transfer hS fun d _ => hT d⟩
  | ret r st =>
    obtain ⟨hl, ha, hS⟩ := h2
    exact ⟨by rw [hk.frames]; exact hl, fun v hv => vOwned_transfer (ha v hv) (hT _),
      stOwned_transfer hS fun d _ => hT d⟩

/-- **A memory step that pushes a register** (`fnStep`'s `some i` arm and the intrinsic arm of
`.call`: `{ fr with pc := fr.pc + 1, env := ρ.push w }`): memory changes by a copy, and the
pushed value is owned at the frame's depth in the memory before. -/
theorem invOwn4_push {fr fr' : FnFrame} {st : List CallFrame} {s s' : St} {w : Val}
    (h : InvOwn4 (.exec (.fn fr) st, s)) (hk : MemCopyOk s.mem s'.mem)
    (hw : VOwned s.mem (fnCount (.fn fr :: st)) w)
    (henv : ∀ v ∈ fr'.env.toList, v ∈ fr.env.toList ∨ v = w)
    (hca : fr'.callArgs = fr.callArgs) :
    InvOwn4 (.exec (.fn fr') st, s') := by
  obtain ⟨hM, hl, ⟨he, hc⟩, hS⟩ := h
  have hT := transfer_copy hk
  refine ⟨memFragOk_copy hM hk, by rw [hk.frames]; exact hl, ⟨fun v hv => ?_, fun v hv => ?_⟩, ?_⟩
  · rcases henv v hv with hv | rfl
    · exact vOwned_transfer (he v hv) (hT _)
    · exact vOwned_transfer hw (hT _)
  · rw [hca] at hv; exact vOwned_transfer (hc v hv) (hT _)
  · exact stOwned_transfer hS fun d _ => hT d

/-- `invOwn4_push` at `fnStep`'s frame update. -/
theorem invOwn4_pushReg {fr : FnFrame} {st : List CallFrame} {s s' : St} {w : Val}
    (h : InvOwn4 (.exec (.fn fr) st, s)) (hk : MemCopyOk s.mem s'.mem)
    (hw : VOwned s.mem (fnCount (.fn fr :: st)) w) :
    InvOwn4 (.exec (.fn { fr with pc := fr.pc + 1, env := fr.env.push w }) st, s') :=
  invOwn4_push h hk hw (fun v hv => by
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hv
    exact hv) rfl

/-! ## The run-level relation -/

/-- **A run that only copies**: `.ops`'s `Keeps` (`UBFreeOracleIndepAOps.lean`), with the final
memory related to `mm` by `MemCopyOk` instead of equal; the address table is kept. -/
def CopyRun (a : Addrs) (mm : Mem) {α : Type} (P : α → Prop) (x : M α) : Prop :=
  ∀ o s l r s₁, s.addrs = a → s.mem = mm → x.run o s = .ret l (r, s₁) →
    s₁.addrs = a ∧ MemCopyOk mm s₁.mem ∧ ∀ v, r = .ok v → P v

/-! ## Rule 6 -/

/-- Instance: a memset-like write of zero bytes is a copy. -/
example (mm : Mem) : MemCopyOk mm (mm.writeBytes 1 0 [Byte.ofBits 0, Byte.ofBits 0]) :=
  memCopyOk_writeBytes_notFrag _ _ _ _ fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> trivial

/-- Mutation: writing a pointer fragment that the old memory does not hold is **not** a copy
(`MemCopyOk.frag` fails): the empty memory holds only poison. -/
example : ¬ MemCopyOk Mem.empty (Mem.empty.writeBytes 1 0 [.frag Ptr.null 0 0]) := by
  intro h
  obtain ⟨b, o, hb⟩ := h.frag 1 0 Ptr.null 0 0 (by simp [Mem.byteAt_writeBytes])
  simp [Mem.empty, Mem.byteAt, Byte.poison] at hb

/-- Instance: an integer is `IntV`. -/
example : IntV (.agg [.int 32 (.val 7), .vec [.int 8 .poison]]) :=
  .agg _ fun v hv => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · exact .int _ _
    · exact .vec _ fun v hv => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        subst hv; exact .int _ _

/-- Mutation: a pointer is not `IntV` (so `intV_loadViaUB` needs `memTyL`). -/
example : ¬ IntV (.ptr (.val Ptr.null)) := fun h => by cases h

end Equiv.Whole.UBFreeOracleIndepAMem
