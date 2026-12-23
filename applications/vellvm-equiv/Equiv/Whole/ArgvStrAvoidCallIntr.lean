import Equiv.Whole.ArgvStrAvoidCallStep

/-!
# The L-side `argv` lock at a memory intrinsic

`sRun_beginCall_intr_off`, the intrinsic arm of `callCase`: `beginCall` at an F6
call of `llvm.memcpy`/`memmove`/`memset` (`callL5 false`), without the interpreter cap, from
`OpdOff` arguments, keeps the address table, `SKeep`s the memory (every record kept, every byte the
old one or off the `argv` blocks) and returns `unit`.

* The arguments evaluate off `A = argvBlks sb` (`keeps_evalCallArgs_off`, `ArgvStrAvoidCallArgs`).
* `asPtr` keeps `PPtrOff A` (`keeps_asPtr_intrOff`). `resolveP` then gives a source whose
  provenance, if any, is off `A` (`SrcOff`, `keeps_resolveP_intrOff`): a `.val` pointer is its own
  resolution; a pointer without provenance resolves (`StG.exposedRes`) only into a block whose
  record is `escaped`, and F2's `notEscaped` says neither `argv` block is (`exposedRes_off`).
* The copy reads its source's bytes (`Mem.bytesOf`): poison from a dead block, else bytes of a block
  other than the array `sb + 1`, which F2's `frag` makes `ByteOff A` (`byteOff_bytesOf_src`). The
  copy is the run's first write, so F2 at the run's start memory is enough (`sRun_accessCopy`).
* `memset` writes `Byte.ofBits`/`Byte.poison`, and the masks (`maskCopied`/`maskUnread`) write
  poison: no fragment at all.

`UBFreeOracleIndepANoFragIntr` (`nfRun_intrExec`, `nfRun_beginCall_intr`) uses `NFRun A`
(`NoFragAt A` kept), `PAvoid`, and `callL4`; the corresponding lemmas here use
`ArgvStrAvoidStore`'s `SRun` (`SKeep`), `PPtrOff`, and `callL5`.

| step | lemma |
|---|---|
| `SRun` combinators (`pure'`, `throw'`, `throw_bind`, `fix_bind`, `mono`) | `SRun.*` |
| a write of `ByteOff A` bytes | `sKeep_writeBytes` |
| `Mem.memcpy`/`memmove` from a `SrcOff` source under F2 | `sKeep_memcpy`, `sKeep_memmove` |
| `Mem.memset`, `maskUnread`/`maskCopied` | `sKeep_memset`, `sKeep_maskCopied` |
| `resolveP` of a `PPtrOff` pointer under F2 | `keeps_resolveP_intrOff` |
| `Intrinsic.exec` (memcpy/memmove/memset, `bulk = none`) | `sRun_intrExec` |
| `beginCall`'s intrinsic arm | `sRun_beginCall_intr_off`, `intrOff : IntrOffStmt` |

**Rule 6** (end of file): `intrOff` at a `memcpy` (`memcpyCallEx`) over a memory where the `argv`
array holds a pointer into the string block (`strMem_memArgv`); mutations `not_srcOff_array` (a
source in the array is not `SrcOff`) and `not_sKeep_copyArray` (copying the array's byte out breaks
`SKeep`, so the copy lemma needs `SrcOff`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM

/-! ## `SRun` combinators -/

namespace SRun
variable {sb : BlockId} {a : Addrs} {mm : Mem} {α β : Type}

/-- A `pure` run. -/
theorem pure' {P : α → Prop} {v : α} (h : P v) : SRun sb a mm P (pure v : M α) :=
  ofKeeps (Keeps.pure' h)

/-- A `throw` run. -/
theorem throw' {P : α → Prop} (e : Outcome) : SRun sb a mm P (throw e : M α) :=
  ofKeeps (Keeps.throw' e)

/-- A `throw` followed by anything. -/
theorem throw_bind {P : β → Prop} (e : Outcome) {f : α → M β} :
    SRun sb a mm P ((throw e : M α) >>= f) :=
  keeps_bind' (Q := fun _ => False) (Keeps.throw' e) fun _ h => h.elim

/-- A step that fixes the table and the memory, followed by an `SRun`. -/
theorem fix_bind {P : β → Prop} {x : M α} {f : α → M β}
    (ha : Fixes StG.addrs x) (hm : Fixes StG.mem x) (hf : ∀ v, SRun sb a mm P (f v)) :
    SRun sb a mm P (x >>= f) :=
  keeps_bind' (Keeps.ofFixes ha hm) fun v _ => hf v

/-- Weakening of the result predicate. -/
theorem mono {P Q : α → Prop} {x : M α} (h : SRun sb a mm P x) (hPQ : ∀ v, P v → Q v) :
    SRun sb a mm Q x := fun o s l r s₁ ha hm hx =>
  let ⟨h1, h2, h3⟩ := h o s l r s₁ ha hm hx
  ⟨h1, h2, fun v hv => hPQ v (h3 v hv)⟩

end SRun

/-! ## Memory facts -/

section Mem
variable {sb : BlockId}

/-- **A write of bytes off `A`** keeps every record and writes bytes off `A` only. -/
theorem sKeep_writeBytes {mm : Mem} (b0 : BlockId) (o0 : Nat) (bs : List Byte)
    (hbs : ∀ x ∈ bs, ByteOff (argvBlks sb) x) : SKeep sb mm (mm.writeBytes b0 o0 bs) := by
  refine ⟨fun _ => rfl, fun b o => ?_⟩
  rw [Mem.byteAt_writeBytes]
  split
  · exact .inr (hbs _ (List.getElem_mem _))
  · exact .inl rfl

/-- A copy's source whose provenance, if any, is off the `argv` blocks (a pointer without provenance
or poison is refused by the copy, `Mem.memcpy_ok_val`). -/
def SrcOff (sb : BlockId) (p : PPtr) : Prop := ∀ q, p = .val q → q.blk ∉ argvBlks sb

/-- **The bytes a copy reads from a source off `A`** (`Mem.bytesOf`: poison from a dead block, else
the source's bytes), under F2, are off `A`: the source is not the array `sb + 1`. -/
theorem byteOff_bytesOf_src {mm : Mem} (hm : StrMem sb mm) (k : BlockMeta) (p : Ptr)
    (hp : p.blk ∉ argvBlks sb) (n : Nat) : ∀ x ∈ mm.bytesOf k p n, ByteOff (argvBlks sb) x := by
  intro x hx
  unfold Mem.bytesOf at hx
  split at hx
  · exact byteOff_poisons n x hx
  · simp only [Mem.readBytes, List.mem_map, List.mem_range] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact hm.frag _ _ fun he => hp (by simp [argvBlks, he])

/-- **`Mem.memcpy` from a source off `A`**, under F2, `SKeep`s the memory. -/
theorem sKeep_memcpy {mm mm' : Mem} {dst src : PPtr} {len : Nat} (hm : StrMem sb mm)
    (hs : SrcOff sb src) (h : mm.memcpy dst src len = .ok mm') : SKeep sb mm mm' := by
  by_cases hl : len = 0
  · unfold Mem.memcpy at h; simp only [hl, ↓reduceIte] at h; cases h; exact sKeep_refl _ _
  · obtain ⟨d, s, rfl, rfl⟩ := Mem.memcpy_ok_val h hl
    obtain ⟨ks, kd, -, -, -, -, rfl⟩ := Mem.memcpy_eq_ok h hl
    exact sKeep_writeBytes _ _ _ (byteOff_bytesOf_src hm ks s (hs s rfl) len)

/-- **`Mem.memmove` from a source off `A`**, under F2, `SKeep`s the memory. -/
theorem sKeep_memmove {mm mm' : Mem} {dst src : PPtr} {len : Nat} (hm : StrMem sb mm)
    (hs : SrcOff sb src) (h : mm.memmove dst src len = .ok mm') : SKeep sb mm mm' := by
  by_cases hl : len = 0
  · unfold Mem.memmove at h; simp only [hl, ↓reduceIte] at h; cases h; exact sKeep_refl _ _
  · obtain ⟨d, s, rfl, rfl⟩ := Mem.memmove_ok_val h hl
    obtain ⟨ks, kd, -, -, rfl⟩ := Mem.memmove_eq_ok h hl
    exact sKeep_writeBytes _ _ _ (byteOff_bytesOf_src hm ks s (hs s rfl) len)

/-- **`Mem.memset`** writes `Byte.ofBits`/`Byte.poison` only: it `SKeep`s the memory. -/
theorem sKeep_memset {mm mm' : Mem} {dst : PPtr} {v : PVal 8} {len : Nat}
    (h : mm.memset dst v len = .ok mm') : SKeep sb mm mm' := by
  unfold Mem.memset at h
  by_cases h0 : len = 0
  · simp only [h0, ite_true] at h; cases h; exact sKeep_refl _ _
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
        refine sKeep_writeBytes _ _ _ fun x hx => ?_
        rw [List.eq_of_mem_replicate hx]
        cases v <;> simp [ByteOff, Byte.poison]

/-- **A mask** (`Mem.maskUnread`) writes poison only: it `SKeep`s the memory. -/
theorem sKeep_maskUnread (mm : Mem) (p : PPtr) (ur : List Nat) :
    SKeep sb mm (mm.maskUnread p ur) := by
  unfold Mem.maskUnread
  split
  · exact sKeep_refl _ _
  · split
    · rename_i q
      refine UBFreeOracleIndepB.foldl_inv (SKeep sb mm) _ ?_ _ _ (sKeep_refl _ _)
      intro m0 y h0
      exact h0.trans (sKeep_writeBytes _ _ _ fun x hx => by
        rw [List.mem_singleton.1 hx]; simp [ByteOff, Byte.poison])
    · exact sKeep_refl _ _

/-- **`Mem.maskCopied`** `SKeep`s the memory. -/
theorem sKeep_maskCopied (mm : Mem) (d s : PPtr) (ur : List Nat) :
    SKeep sb mm (mm.maskCopied d s ur) := by
  unfold Mem.maskCopied
  split
  · exact sKeep_maskUnread _ _ _
  · exact sKeep_refl _ _

end Mem

/-! ## The source pointer -/

section Ptr
variable {sb : BlockId}

/-- A record listed by `HeapReg.recsList` of a memory is that block's record. -/
theorem meta?_of_mem_recs {mm : Mem} {b : BlockId} {k : BlockMeta}
    (h : (b, k) ∈ mm.blocks.toList.mapIdx fun b k => (b, k)) : mm.meta? b = some k := by
  obtain ⟨i, hi, he⟩ := List.mem_mapIdx.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [Mem.meta?, ← Array.getElem?_toList]
  exact List.getElem?_eq_getElem hi

/-- `StG.holder` picks one of the listed blocks. -/
theorem holder_mem {s : St} {bs : List (BlockId × BlockMeta)} {x : BlockId × BlockMeta}
    (h : s.holder bs = some x) : x ∈ bs := by
  unfold StG.holder at h
  split at h
  · cases h
  · split at h
    · rename_i y hy
      cases h
      have : x ∈ [x] := List.mem_singleton_self x
      rw [← hy] at this
      exact (List.mem_filter.mp this).1
    · cases h

/-- **Exposure resolves off the `argv` blocks** under F2: it answers only with a block whose record
is `escaped`, and F2's `notEscaped` says neither `argv` block is. -/
theorem exposedRes_off {s : St} (hm : StrMem sb s.mem) {a : BitVec 64} {r : Option Ptr}
    {st : Option I2PStamp} {q : Ptr} (h : s.exposedRes a r st = some q) : q.blk ∉ argvBlks sb := by
  unfold StG.exposedRes at h
  split at h
  · rename_i b k hbk
    split at h
    · rename_i hc
      cases h
      have hesc : k.escaped = true := by
        simp only [Bool.and_eq_true] at hc; exact hc.1.1.1.1
      intro hb
      obtain ⟨bs, hbs, hx⟩ := Option.bind_eq_some_iff.mp hbk
      have hmem := holder_mem hx
      unfold StG.blocksAt at hbs
      simp only [HeapReg.recsList_mem, Option.map_some] at hbs
      split at hbs
      · cases hbs
        have := meta?_of_mem_recs (List.mem_filter.mp hmem).1
        simp [hm.notEscaped b hb k this] at hesc
      · cases hbs
    · cases h
  · cases h

/-- **`PPtr.resolveIn` without a call** of a `PPtrOff` pointer, under F2, is a `SrcOff` source. -/
theorem srcOff_resolveIn {s : St} (hm : StrMem sb s.mem) {p : PPtr}
    (hp : PPtrOff (argvBlks sb) p) (n al : Nat) : SrcOff sb (p.resolveIn s n al false).1 := by
  intro q hq
  cases p with
  | val r => cases hq; exact hp
  | poison => cases hq
  | noprov a r sl st =>
    simp only [PPtr.resolveIn, Bool.false_eq_true, ↓reduceIte] at hq
    split at hq
    · revert hq
      cases he : s.exposedRes a r st with
      | some q' =>
        intro hq
        simp only [ite_true, PPtr.val.injEq] at hq
        subst hq
        exact exposedRes_off hm he
      | none => intro hq; simp at hq
    · simp at hq

/-- `asPtr` of a value off `A` is a pointer off `A` (`PPtrOff`). -/
theorem keeps_asPtr_intrOff [Who] {a : Addrs} {mm : Mem} {v : Val} (hv : ValOff (argvBlks sb) v) :
    Keeps a mm (PPtrOff (argvBlks sb)) (v.asPtr : M PPtr) := by
  cases hv with
  | ptr p hp => exact Keeps.pure' hp
  | _ => exact Keeps.throw' _

/-- **`resolveP` of a `PPtrOff` pointer**, under F2 at the run's memory, keeps the state and gives a
`SrcOff` source. -/
theorem keeps_resolveP_intrOff [Who] {a : Addrs} {mm : Mem} (hm : StrMem sb mm) {p : PPtr}
    (hp : PPtrOff (argvBlks sb) p) (n : Nat) :
    Keeps a mm (SrcOff sb) (p.resolveP n : M PPtr) := by
  intro o s l r s₁ ha hsm hx
  have k := Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_resolveP p n false)
    (mkeeps_resolveP p n false) o s l r s₁ ha hsm hx
  refine ⟨k.1, k.2.1, fun v hv => ?_⟩
  subst hv
  unfold PPtr.resolveP at hx
  rw [SemM.run_bind] at hx
  cases hu : p.unexposedIn s n 1 false with
  | true =>
    rw [PPtr.resolveR_run_ub p n 1 false o s hu] at hx
    simp only [T.ret_bind] at hx
    obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret hx
    cases h₂
  | false =>
    rw [PPtr.resolveR_run p n 1 false o s hu] at hx
    simp only [T.ret_bind] at hx
    obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret hx
    rw [run_pure] at h₂
    cases h₂
    exact srcOff_resolveIn (hsm ▸ hm) hp n 1

end Ptr

/-! ## The intrinsic's run -/

section Run
variable [Who] {sb : BlockId} {a : Addrs} {mm : Mem}

attribute [local semwalk] mkeeps_ub mkeeps_checkEffect mkeeps_checkRead mkeeps_checkWrite
  mkeeps_resolveR mkeeps_poisonInits mkeeps_throwIllFormed mkeeps_unsupported mkeeps_asInt
  mkeeps_getDefined mkeeps_liftExcept mkeeps_getMem mkeeps_memRead mkeeps_fixedOf mkeeps_liveOf
  mkeeps_checkR mkeeps_checkAtomicWrite mkeeps_copyOverlapUB mkeeps_volatileBulk
  mkeeps_volatileAfter mkeeps_checkInlineRanges mkeeps_memLen mkeeps_immBool mkeeps_resolvePd
  mkeeps_fixedR mkeeps_applyLeaf mkeeps_applyPoison mkeeps_resolveP mkeeps_byvalForbidden
  mkeeps_storeBackRead mkeeps_checkDerefBytes mkeeps_checkDeref mkeeps_byvalBytes mkeeps_abiCheck
  mkeeps_checkAttrsAll mkeeps_checkAbi mkeeps_checkArg mkeeps_checkStoreBacks mkeeps_raiseRefused
  mkeeps_asPtr

/-- **The copy access** (`memcpy`/`memmove`) from a `SrcOff` source, under F2 at the run's memory,
`SKeep`s it. -/
theorem sRun_accessCopy (hm : StrMem sb mm) (move : Prop) [Decidable move] (d s : PPtr)
    (hs : SrcOff sb s) (n : Nat) {vol : Bool} :
    SRun sb a mm (fun _ => True) (LHeap.access ‹Who› (CReq.copy move d s n vol) : M Unit) := by
  rw [access_mem, memAccess_copy]
  split
  · exact SRun.memWrite' _ fun _ h => sKeep_memmove hm hs h
  · exact SRun.memWrite' _ fun _ h => sKeep_memcpy hm hs h

/-- **The mask access** (`maskCopied`) `SKeep`s the memory. -/
theorem sRun_accessMaskCopied (d s : PPtr) (ur : List Nat) :
    SRun sb a mm (fun _ => True) (LHeap.access ‹Who› (CReq.maskCopied d s ur) : M Unit) := by
  rw [access_mem, memAccess_maskCopied]
  exact SRun.memWrite' _ fun _ h => by cases h; exact sKeep_maskCopied _ _ _ _

/-- **The `memset` access** `SKeep`s the memory. -/
theorem sRun_accessMemset (d : PPtr) (v : PVal 8) (n : Nat) {vol : Bool} :
    SRun sb a mm (fun _ => True) (LHeap.access ‹Who› (CReq.memset d v n vol) : M Unit) := by
  rw [access_mem, memAccess_memset]
  exact SRun.memWrite' _ fun _ h => sKeep_memset h

/-- A step that fixes the table and the memory (`SRun.fix_bind`, discharged by `semwalk`). -/
macro "s_step" : tactic =>
  `(tactic| refine SRun.fix_bind (by semwalk (disch := rfl)) (by semwalk (disch := rfl))
    fun _ => ?_)

/-- **The run of `llvm.memcpy`/`memmove`/`memset`** without the interpreter cap (`bulk = none`), on
arguments off `A`, under F2 at the run's memory, keeps the table, `SKeep`s the memory and returns
`unit`: the copy, the run's first write, reads a `SrcOff` source. -/
theorem sRun_intrExec (hm : StrMem sb mm) (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) (hb : cfg.bulkLimit = none) (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset)
    (hargs : ∀ v ∈ args, ValOff (argvBlks sb) v) :
    SRun sb a mm (· = Val.unit) (Intrinsic.exec i args fty cfg : M Val) := by
  rcases hi with rfl | rfl | rfl
  · match args, hargs with
    | [d, s, n, vol], hargs =>
      have hs : ValOff (argvBlks sb) s := hargs s (by simp)
      simp only [Intrinsic.exec]
      s_step
      refine SRun.keeps_bind' (keeps_asPtr_intrOff hs) fun sp hsp => ?_
      split
      · simp only [pure_bind, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        s_step; s_step
        refine SRun.keeps_bind' (keeps_resolveP_intrOff hm hsp _) fun sq hsq => ?_
        s_step; s_step; s_step
        split
        · s_step; s_step
          refine SRun.bind' (sRun_accessCopy hm _ _ _ hsq _) fun _ mm₁ _ _ => ?_
          s_step
          split
          · s_step; exact SRun.pure' rfl
          · refine SRun.bind' (sRun_accessMaskCopied _ _ _) fun _ mm₂ _ _ => ?_
            s_step; exact SRun.pure' rfl
        · refine SRun.bind' (sRun_accessCopy hm _ _ _ hsq _) fun _ mm₁ _ _ => ?_
          s_step
          simp only [List.isEmpty_nil, ↓reduceIte]
          s_step; exact SRun.pure' rfl
      · exact SRun.throw_bind _
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ =>
      simp only [Intrinsic.exec]; exact SRun.throw' _
  · match args, hargs with
    | [d, s, n, vol], hargs =>
      have hs : ValOff (argvBlks sb) s := hargs s (by simp)
      simp only [Intrinsic.exec]
      s_step
      refine SRun.keeps_bind' (keeps_asPtr_intrOff hs) fun sp hsp => ?_
      split
      · simp only [pure_bind, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        s_step; s_step
        refine SRun.keeps_bind' (keeps_resolveP_intrOff hm hsp _) fun sq hsq => ?_
        s_step; s_step; s_step
        split
        · s_step; s_step
          refine SRun.bind' (sRun_accessCopy hm _ _ _ hsq _) fun _ mm₁ _ _ => ?_
          s_step
          split
          · s_step; exact SRun.pure' rfl
          · refine SRun.bind' (sRun_accessMaskCopied _ _ _) fun _ mm₂ _ _ => ?_
            s_step; exact SRun.pure' rfl
        · refine SRun.bind' (sRun_accessCopy hm _ _ _ hsq _) fun _ mm₁ _ _ => ?_
          s_step
          simp only [List.isEmpty_nil, ↓reduceIte]
          s_step; exact SRun.pure' rfl
      · exact SRun.throw_bind _
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ =>
      simp only [Intrinsic.exec]; exact SRun.throw' _
  · match args with
    | [d, v, n, vol] =>
      simp only [Intrinsic.exec]
      s_step; s_step
      split
      · simp only [pure_bind, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        s_step; s_step; s_step; s_step
        split
        · s_step; s_step
          refine SRun.bind' (sRun_accessMemset _ _ _) fun _ mm₁ _ _ => ?_
          exact SRun.pure' rfl
        · s_step
          refine SRun.bind' (sRun_accessMemset _ _ _) fun _ mm₁ _ _ => ?_
          exact SRun.pure' rfl
      · exact SRun.throw_bind _
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [Intrinsic.exec]; exact SRun.throw' _

/-- **`beginCall` at an F6 memory-intrinsic call** (`callL5 false`: `llvm.memcpy`/`memmove`/`
`memset`, no attributes, not `tail`) without the interpreter cap, from `OpdOff` arguments, under F2
at the run's memory, keeps the table, `SKeep`s the memory and returns `unit` (`IntrOffStmt`). -/
theorem sRun_beginCall_intr_off {sb : BlockId} {a : Addrs} {mm : Mem} (cfg : SemCfg)
    (hb : cfg.bulkLimit = none) (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (hc : Equiv.Corr.callL5 false c = true) (hci : ∃ i, c.callee = .intrinsic i)
    (h1 : 1 ≤ sb) (ha : StrAddrs sb a) (hm : StrMem sb mm)
    (hok : ∀ x ∈ c.args, OpdOff sb ρ x.val) :
    SRun sb a mm (· = .inr Val.unit) (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨i, hci⟩ := hci
  subst hci
  simp only [Equiv.Corr.callL5, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal, hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hc
  subst hat hra hmd hcc
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (hargs a ha).2
  have hi : i = .memcpy ∨ i = .memmove ∨ i = .memset := by
    cases i <;> simp at hcal ⊢
  have htb : (tk == TailKind.tail || tk == TailKind.musttail) = false := by
    rcases htk with rfl | ⟨rfl, _⟩ | rfl
    · decide
    · simp at hin
    · decide
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hmis : abiMismatch (args.map (·.attrs)) {} [] {} fty.params.length = none := by
    simp only [abiMismatch]
    rw [Equiv.Sim.MemIntrSite.abiMismatchArgs_plain 0 _ (by
      simp only [List.all_eq_true] at hsite ⊢
      exact fun x hx => hsite x (List.mem_of_mem_take hx))]
    rfl
  have hrd := abiMismatchReads_none hmis
  have href := Equiv.Sim.MemIntrSite.argsRefusal_plain [] (fun _ => rfl) 0 args hat
  have hbv : args.any (·.attrs.byval.isSome) = false := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    exact List.any_eq_false.mpr fun a ha => by simp [hat a ha]
  have hR : (⟨.intrinsic i, fty, args, {}, {}, tk, {}, none⟩ : Call).intrinsicRefusal? = none := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    have h1 : args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    have h2 : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    simp only [Call.intrinsicRefusal?, Call.intrinsicWriteRefusal?, Call.refusal?, h1, h2]
    rfl
  simp only [beginCall, hrd, hmis, href, hbv, htb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hR, vaTailTag, pure_bind, hb]
  refine SRun.keeps_bind' (keeps_evalCallArgs_off cfg h1 ha (ps := []) (fun _ => rfl) args
    (fun x hx => ⟨hok x hx, (hargs x hx).2⟩) none) fun vs hvs => ?_
  refine SRun.bind' (sRun_intrExec hm i vs fty cfg hb hi hvs) fun v mm₁ _ hv => ?_
  subst hv
  rw [Equiv.Sim.MemIntrSite.callResult_unit hat, pure_bind]
  exact SRun.pure' rfl

end Run

/-! ## The seam -/

/-- **`IntrOffStmt`** (seam in `ArgvStrAvoidCallStep`): `sRun_beginCall_intr_off`. -/
theorem intrOff : IntrOffStmt :=
  fun cfg hb m fn ρ c hc hci h1 ha hm hok =>
    sRun_beginCall_intr_off cfg hb m fn ρ c hc hci h1 ha hm hok

/-! ## Rule 6

At `sb = 1` (`argvBlks 1 = [1, 2]`), `memArgv` is F2's shape: the array block `2` holds a fragment
of a pointer into the string block `1`, and nothing else is written. -/

/-- The memory of the examples: the `argv` array `2` holds a pointer into the string block `1`. -/
def memArgv : Mem := Mem.empty.writeBytes 2 0 [.frag ⟨1, 0, []⟩ 0 0]

/-- F2 holds at `memArgv`: the only fragment is in the array block `sb + 1 = 2`, and no block has
a record. -/
theorem strMem_memArgv : StrMem 1 memArgv := by
  refine ⟨fun b o hb => ?_, fun b hb k hk => ?_⟩
  · simp only [memArgv, Mem.byteAt_writeBytes]
    split
    · rename_i h; exact absurd h.1.symm hb
    · simp [Mem.empty, Mem.byteAt, ByteOff, Byte.poison]
  · simp only [argvBlks, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl <;> simp [memArgv, Mem.empty, Mem.meta?] at hk

/-- The empty table avoids the `argv` blocks. -/
theorem strAddrs_empty : StrAddrs 1 {} := by simp [StrAddrs]

/-- A `memcpy` of `i64 %2` bytes from `%1` to `%0` (not volatile), as an F6 call. -/
def memcpyCallEx : Call :=
  { callee := .intrinsic .memcpy,
    fty := { params := [.ptr 0, .ptr 0, .int 64, .int 1], ret := .void },
    args := [⟨.ptr 0, .loc 0, {}⟩, ⟨.ptr 0, .loc 1, {}⟩, ⟨.int 64, .loc 2, {}⟩,
      ⟨.int 1, .const (.int 1 0), {}⟩] }

/-- Registers of the instance: destination block `5`, source block `6` (both off `[1, 2]`), and a
length of `1`. -/
def envCpy : Env := #[.ptr (.val ⟨5, 0, []⟩), .ptr (.val ⟨6, 0, []⟩), .int 64 (.val 1)]

/-- Every argument of `memcpyCallEx` is `OpdOff` at `envCpy`. -/
theorem opdOff_memcpyCallEx : ∀ x ∈ memcpyCallEx.args, OpdOff 1 envCpy x.val := by
  intro x hx
  simp only [memcpyCallEx, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · intro v hv; simp [envCpy] at hv; subst hv; exact .ptr _ (by simp [PPtrOff, argvBlks])
  · intro v hv; simp [envCpy] at hv; subst hv; exact .ptr _ (by simp [PPtrOff, argvBlks])
  · intro v hv; simp [envCpy] at hv; subst hv; exact .int _ _
  · exact ⟨default, _, _, Equiv.Corr.ConstRel.bool (b := false)⟩

/-- A function that is not `@main`. -/
def fnCpy : Func := { (default : Func) with name := "f" }

/-- **Instance**: `intrOff` at `memcpyCallEx` from `envCpy`, at F2's `memArgv` with `sb = 1`, the
empty table and `cfg = {}`; every premise is closed. -/
example (m : Module) :
    letI : Who := Who.main
    SRun 1 {} memArgv (· = .inr Val.unit)
      (beginCall {} m fnCpy envCpy memcpyCallEx : M (CallTarget ⊕ Val)) :=
  letI : Who := Who.main
  intrOff {} rfl m fnCpy envCpy memcpyCallEx (by decide) ⟨_, rfl⟩ (Nat.le_refl 1) strAddrs_empty
    strMem_memArgv opdOff_memcpyCallEx

/-- **Mutation**: a source in the array block `sb + 1 = 2` is not `SrcOff`. -/
theorem not_srcOff_array : ¬ SrcOff 1 (.val ⟨2, 0, []⟩) :=
  fun h => h ⟨2, 0, []⟩ rfl (by decide)

/-- **Mutation**: copying one byte of the array block `2` (F2 holds at `memArgv`,
`strMem_memArgv`) into block `3` writes a fragment of a pointer into the string block `1` outside
the array: the result is not `SKeep`, so `sKeep_memcpy` needs `SrcOff`. -/
theorem not_sKeep_copyArray :
    ¬ SKeep 1 memArgv (memArgv.writeBytes 3 0 (memArgv.readBytes 2 0 1)) := by
  intro h
  rcases h.2 3 0 with e | n
  · simp only [Mem.byteAt_writeBytes, Mem.readBytes, memArgv] at e
    simp [Mem.empty, Mem.byteAt, Byte.poison] at e
  · simp only [Mem.byteAt_writeBytes, Mem.readBytes, memArgv] at n
    simp [ByteOff, argvBlks] at n

end Equiv.Whole.ArgvStrEq
