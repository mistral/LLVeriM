import LLVM2Lean.IR.Own.Sys.Close
import LLVM2Lean.IR.Own.Sys.Read

/-!
# `lseek`

Contracts of the POSIX entry `lseek` on a descriptor that names a description
(`IR/Sem/Sys/Posix.lean`), as local triples through the pair of the memory and the OS state
(`stOsL`). FVM's `Offset.lseek` reads the origin first, then the description's offset:

* **A description with a position lock and an offset**, a regular file or a directory, shared or
  not (`ltripleO_call_lseek_offset`), in three sections: the lookup (`ltripleO_lseek_first`), the
  position test, which reads the reference count and takes the position lock for a directory or a
  count other than `1` (`ltripleO_lseek_position`, `seekLocked`), then the operation
  (`ltripleO_lseek_operate`). From `SEEK_SET`, `SEEK_CUR` or `SEEK_END`, the target is the offset
  from the start, the current offset or the size the environment answers (`seekTarget`); one in
  range becomes the description's offset and is returned, one out of range fails with `EINVAL`,
  and from the end the environment may fail (`SeekOut`). The operation writes the description's
  cell, so the contract owns it in full and gives it back with the new offset (`seekCell`). Under
  the position lock, the lock's release writes its word, whose key is the description's, so the
  word's version in the cell grows by one on every path, a failure included (FVM's `Spec.writes`;
  `unlockCell`). A regular file that counts one reference takes no lock, and its cell holds exactly
  the new offset (`ltripleO_call_lseek_file`).
* **A description without an offset**, an outside stream or a pipe's end
  (`ltripleO_call_lseek_stream`), in two sections: the operation fails with `EINVAL` for an
  origin past `SEEK_HOLE`, with `ESPIPE` otherwise (`seekErr`); the cell is only read.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
open scoped FVM.Memory.Product

/-! ## The arguments, the results and the resources -/

/-- The arguments of a `lseek` of descriptor `fd` by `off` from origin `wh`: `i32`, `i64`,
`i32`. -/
abbrev seekArgs (fd : BitVec 32) (off : BitVec 64) (wh : BitVec 32) : List Val :=
  [.int 32 (.val fd), .int 64 (.val off), .int 32 (.val wh)]

/-- **The operation a `lseek` asks the table for**: the offset's bits as a signed 64-bit value,
the origin's as an unsigned one. -/
abbrev seekOp (off : BitVec 64) (wh : BitVec 32) : OS.Linux.DescriptorCall Val :=
  .lseek (OS.Linux.signed64 off.toNat) wh.toNat

/-- **The table reads the offset's bits in two's complement**: its signed value. -/
theorem signed64_toNat (off : BitVec 64) : OS.Linux.signed64 off.toNat = off.toInt := by
  have h := off.isLt
  unfold OS.Linux.signed64
  rw [Nat.mod_eq_of_lt h, BitVec.toInt_eq_toNat_cond]
  simp only [Nat.reducePow] at h ⊢
  split <;> split <;> omega

/-- **The target of a `lseek` by `off` from `wh`**, from offset `o` and size `sz`: `off` from
the start (`SEEK_SET`), from `o` (`SEEK_CUR`), or from `sz` (`SEEK_END`). -/
def seekTarget (o sz : Nat) (off : Int) (wh : Nat) : Int :=
  if wh = OS.Linux.X86_64.Seek.SEEK_SET then off
  else if wh = OS.Linux.X86_64.Seek.SEEK_CUR then o + off else sz + off

/-- **What a `lseek` from offset `o` returns, its move and `errno` after it**: the new offset `k`
(`some k`), the target for some size (`seekTarget`), at most `largestSigned`, returned with
`errno` unchanged; or no move (`none`) and `-1` returned, `errno` holding `EINVAL` for a target
out of range, or, from the end, an error of the environment. -/
def SeekOut (o : Nat) (off : Int) (wh : Nat) (w₀ : BitVec 32) (n : Option Nat) (v : Val)
    (w : BitVec 32) : Prop :=
  (∃ k sz, n = some k ∧ seekTarget o sz off wh = k ∧ k ≤ OS.Linux.largestSigned ∧
    v = .int 64 (.val (BitVec.ofNat 64 k)) ∧ w = w₀) ∨
  (n = none ∧ v = .int 64 (.val (BitVec.ofInt 64 (-1))) ∧
    ((∃ sz, (seekTarget o sz off wh < 0 ∨ (OS.Linux.largestSigned : Int) < seekTarget o sz off wh)
        ∧ w = BitVec.ofNat 32 OS.Linux.X86_64.ErrorNumber.EINVAL) ∨
      (wh = OS.Linux.X86_64.Seek.SEEK_END ∧ ∃ c : Nat, w = BitVec.ofNat 32 c)))

/-- **Description `dd`'s cell after a `lseek`**: its offset `k` when it moved (`some k`), the
versions and counters kept; the cell `cd` as it was otherwise. -/
def seekCell (cd : OS.Contents PosixExt) (e : OS.Description) :
    Option Nat → OS.Contents PosixExt
  | some k => { cd with object := .description { e with offset := some k } }
  | none => cd

/-- **The resources of a `lseek` that moves**: the descriptor table at a fraction, the
description's cell `cd` in full, `errno ↦ w` in the memory, a frame `F`. -/
abbrev seekRes (p : Perm) (slots : List OS.Slot) (dd : Nat) (cd : OS.Contents PosixExt)
    (b : BlockId) (w : BitVec 32) (F : OProp) : OProp :=
  fdTable p slots ∗ osPt (.description dd) Perm.full cd ∗ (ownErrno b w).inl ∗ F

/-- **A `lseek`'s resources, `errno` on the right.** -/
theorem seekRes_split (p : Perm) (slots : List OS.Slot) (dd : Nat) (cd : OS.Contents PosixExt)
    (b : BlockId) (w : BitVec 32) (F : OProp) :
    seekRes p slots dd cd b w F =
      ((fdTable p slots ∗ osPt (.description dd) Perm.full cd ∗ F) ∗ (ownErrno b w).inl) := by
  unfold seekRes; ac_rfl

/-- **A `lseek`'s resources, the description's cell on the left.** -/
theorem seekRes_swap (p : Perm) (slots : List OS.Slot) (dd : Nat) (cd : OS.Contents PosixExt)
    (b : BlockId) (w : BitVec 32) (F : OProp) :
    seekRes p slots dd cd b w F =
      (osPt (.description dd) Perm.full cd ∗ (fdTable p slots ∗ (ownErrno b w).inl ∗ F)) := by
  unfold seekRes; ac_rfl

/-- **The error a `lseek` on a description without an offset gives**: `EINVAL` for an origin
past `SEEK_HOLE`, `ESPIPE` otherwise. -/
def seekErr (wh : Nat) : Nat :=
  if OS.Linux.X86_64.Seek.SEEK_HOLE < wh then OS.Linux.X86_64.ErrorNumber.EINVAL
  else OS.Linux.X86_64.ErrorNumber.ESPIPE

/-! ## The position lock -/

/-- **Whether the position test takes the position lock** of description `e` whose reference
count reads `c` (`Descriptor.position`): always for a directory; otherwise for a count other than
`1`, a description that several descriptors or threads share. -/
def seekLocked (e : OS.Description) (c : Int) : Bool :=
  match e.target with
  | .directory _ => true
  | _ => decide (c ≠ 1)

/-- **The locks the operation releases** on description `dd`: its position lock when the position
test took it (`lk`), none otherwise; `lseek` with a position lock takes no flags lock. -/
def seekLocks (lk : Bool) (dd : Nat) : List OS.Word := if lk then [.offsetLock dd] else []

/-- **Description `dd`'s cell after the operation's end**, under the position lock or not (`lk`):
the lock's release writes its word, so the word's version grows by one (FVM's `Spec.writes`),
whether the call succeeds or fails; without the lock, the cell as it was. -/
def unlockCell (dd : Nat) : Bool → OS.Contents PosixExt → OS.Contents PosixExt
  | false, c => c
  | true, c =>
    { c with versions := fun w => if w = .offsetLock dd then c.versions w + 1 else c.versions w }

/-- The position test compares the one count it reads with `1`. -/
theorem bne_one (c : Int) : ([c] != [(1 : Int)]) = decide (c ≠ 1) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff]
  simp

/-! ## Description `d` given a new offset -/

/-- **Setting the entries of key `d` to `e'`** makes `e'` the entry of `d` when it has one. -/
theorem lookup_map_set {l : List (Nat × OS.Description)} {d : Nat} {e e' : OS.Description}
    (h : l.lookup d = some e) :
    (l.map fun y => if y.1 = d then (d, e') else y).lookup d = some e' := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons a l ih =>
    obtain ⟨a₁, a₂⟩ := a
    by_cases ha : a₁ = d
    · subst ha; simp []
    · have h' : l.lookup d = some e := by
        simpa [List.lookup, beq_false_of_ne (Ne.symm ha)] using h
      simp [List.lookup, ha, ih h', beq_false_of_ne (Ne.symm ha)]

/-- **Description `d` set to `e'`** is `e'` after. -/
theorem descriptionAt_setDescription {o : OS.State PosixExt} {d : Nat} {e e' : OS.Description}
    (h : o.descriptionAt d = some e) : (o.setDescription d e').descriptionAt d = some e' :=
  lookup_map_set h

/-- **Description `d` set to `e'` changes only its cell**: its object, its versions and counters
kept. -/
theorem contents_setDescription {o : OS.State PosixExt} {d : Nat} {e e' : OS.Description}
    {cd : OS.Contents PosixExt} (h : o.descriptionAt d = some e)
    (hc : o.contents? (.description d) = some cd) :
    (o.setDescription d e').contents? (.description d) =
      some { cd with object := .description e' } := by
  simp only [OS.State.contents?, OS.State.objectAt, descriptionAt_setDescription h, h,
    Option.map_some, Option.some.injEq] at hc ⊢
  subst hc
  rfl

/-- **A step setting description `d`, which exists, keeps all but its cell.** -/
theorem osKeeps_setDescription {o : OS.State PosixExt} {d : Nat} {e e' : OS.Description}
    (h : o.descriptionAt d = some e) :
    OsKeeps (· = .description d) (fun _ => False) o (o.setDescription d e') := by
  have hd' := descriptionAt_setDescription (e' := e') h
  have hc : ∀ k, k ≠ .description d → (o.setDescription d e').contents? k = o.contents? k := by
    intro k hk
    cases k
    case description d' =>
      have hne : d' ≠ d := fun h' => hk (by rw [h'])
      simp only [OS.State.contents?, OS.State.objectAt, OS.State.descriptionAt,
        OS.State.setDescription, lookup_map_ne hne]
      rfl
    all_goals rfl
  have hs : ∀ k, ((o.setDescription d e').contents? k).isSome = (o.contents? k).isSome := by
    intro k
    by_cases hk : k = .description d
    · subst hk
      simp [OS.State.contents?, OS.State.objectAt, hd', h]
    · rw [hc k hk]
  have hl : ∀ k, (o.setDescription d e').lifeAt k = o.lifeAt k := by
    intro k
    by_cases hk : k = .description d
    · subst hk
      simp only [OS.State.lifeAt, OS.State.contents?, OS.State.objectAt, hd', h,
        Option.map_some]
      rfl
    · simp only [OS.State.lifeAt, hc k hk]
      rfl
  refine ⟨hc, fun k _ => hl k, fun k hk => ?_, fun k hk => by rw [hl k]; exact hk,
    fun hw k i hi hsk => hw k i hi (by rwa [hs k] at hsk)⟩
  by_cases hkd : k = .description d
  · subst hkd
    simp [OS.State.contents?, OS.State.objectAt, h] at hk
  · rw [hc k hkd]; exact hk

/-- **Two steps that keep all but the same objects** keep them together. -/
theorem OsKeeps.trans {Wc Wr : OS.Key → Prop} {o₁ o₂ o₃ : OS.State PosixExt}
    (h₁ : OsKeeps Wc Wr o₁ o₂) (h₂ : OsKeeps Wc Wr o₂ o₃) : OsKeeps Wc Wr o₁ o₃ :=
  ⟨fun k hk => (h₂.cells k hk).trans (h₁.cells k hk),
    fun k hk => (h₂.lives k hk).trans (h₁.lives k hk), fun k h => h₂.noCell k (h₁.noCell k h),
    fun k h => h₂.noLife k (h₁.noLife k h), fun h => h₂.wf (h₁.wf h)⟩

/-- **The position lock's release keeps all but description `dd`'s cell**: it writes only the
lock word, whose key is the description's. -/
theorem osKeeps_bumpLocks (o : OS.State PosixExt) (lk : Bool) (dd : Nat) :
    OsKeeps (· = .description dd) (fun _ => False) o (o.bumpAll (seekLocks lk dd)) := by
  have hver : ∀ w : OS.Word, w.key ≠ .description dd →
      (o.bumpAll (seekLocks lk dd)).version w = o.version w := by
    intro w hw
    have hne : w ≠ .offsetLock dd := by rintro rfl; exact hw rfl
    rw [OS.State.version_bumpAll]
    cases lk <;> simp [seekLocks, Ne.symm hne]
  obtain ⟨vs, hvs⟩ := OS.State.bumpAll_eq o (seekLocks lk dd)
  rw [hvs] at hver ⊢
  have hobj : ∀ j, ({ o with versions := vs } : OS.State PosixExt).objectAt j = o.objectAt j :=
    fun j => by cases j <;> rfl
  have hc : ∀ j, j ≠ .description dd →
      ({ o with versions := vs } : OS.State PosixExt).contents? j = o.contents? j := by
    intro j hj
    simp only [OS.State.contents?, hobj]
    congr 1; funext x; congr 1; funext w
    by_cases hw : w.key = j
    · simp only [hw, ite_true, hver w (hw ▸ hj)]
    · simp only [hw, ite_false]
  have hl : ∀ j, ({ o with versions := vs } : OS.State PosixExt).lifeAt j = o.lifeAt j := by
    intro j
    simp only [OS.State.lifeAt, OS.State.contents?, hobj]
    cases o.objectAt j <;> rfl
  refine ⟨hc, fun j _ => hl j, fun j h => ?_, fun j h => by rw [hl j]; exact h, fun hw => ?_⟩
  · simp [OS.State.contents?, hobj] at h ⊢
    exact h
  · intro j i hi hs
    exact hw j i hi (by simpa [OS.State.contents?, hobj] using hs)

/-- **Description `dd`'s cell after its locks' release** is `unlockCell`. -/
theorem contents_bumpLocks {o : OS.State PosixExt} {dd : Nat} {c : OS.Contents PosixExt}
    (lk : Bool) (hc : o.contents? (.description dd) = some c) :
    (o.bumpAll (seekLocks lk dd)).contents? (.description dd) = some (unlockCell dd lk c) := by
  cases lk
  · exact hc
  · show (o.bump (.offsetLock dd)).contents? (.description dd) = _
    have ho : (o.bump (.offsetLock dd)).objectAt (.description dd) =
        o.objectAt (.description dd) := rfl
    simp only [OS.State.contents?, ho] at hc ⊢
    cases hx : o.objectAt (.description dd) with
    | none => rw [hx] at hc; cases hc
    | some x =>
      rw [hx] at hc
      simp only [Option.map_some, Option.some.injEq] at hc ⊢
      subst hc
      simp only [unlockCell]
      congr 1
      funext w
      by_cases hw : w = .offsetLock dd
      · subst hw
        simp [OS.Word.key]
      · simp only [hw, ite_false, OS.State.version_bump_of_ne _ hw]

/-! ## The runs of the sections -/

section Runs
variable [Who]

omit [Who] in
/-- One step over a one-element list. -/
theorem forM_one_M {γ : Type} (a : γ) (f : γ → M PUnit) :
    [a].forM f = (f a >>= fun _ => pure () : M PUnit) :=
  rfl

/-- **`lseek`'s first step**: R2 (nothing to check), the table's call and the lookup section,
from a state whose table maps slot `fd` to description `dd`, unshared, with the OS started: the
call goes on with the section after the lookup (`Descriptor.found`); the state unchanged, no
event. -/
theorem run_lseek_first {cfg : SemCfg} {o : Orc} {t : St} {e : EnvFrame} {dc : Decl}
    {fd : BitVec 32} {off : BitVec 64} {wh : BitVec 32} {dd : Nat} {fl : Bool}
    (hsys : e.sys = none) (hmain : Sys.mainOnly ‹Who› = true)
    (hsrc : cfg.osSource = .oracle) (hst : t.os.started = true)
    (hsl : t.os.slots.getD fd.toNat .free = .open dd fl)
    (hsh : t.os.counterAt .tableSharers ≤ 1) :
    (Sys.execPosix cfg .lseek e dc (seekArgs fd off wh) : M Libc.Res).run o t =
      .ret [] (.ok (.next (.descriptor (OS.Linux.Descriptor.found
        OS.Linux.DescriptorCall.operation t.os dd false (seekOp off wh)))), t) := by
  have hu : OS.Linux.unsigned32 fd.toNat = fd.toNat := Nat.mod_eq_of_lt fd.isLt
  have hu' : OS.Linux.unsigned32 wh.toNat = wh.toNat := Nat.mod_eq_of_lt wh.isLt
  have hes : (Sys.ensureStarted cfg : M Unit).run o t = .ret [] (.ok (), t) := by
    unfold Sys.ensureStarted
    simp only [osReq_mem, osReqPlain, bind_assoc, pure_bind, M.run_get_bind, hst]
    rfl
  have hws : (Sys.posixWords .lseek (seekArgs fd off wh) : M (List Nat)).run o t =
      .ret [] (.ok [fd.toNat, off.toNat, wh.toNat], t) := rfl
  have hck : (Sys.checkBuffer .lseek dc (seekArgs fd off wh) : M Unit).run o t =
      .ret [] (.ok (), t) := rfl
  unfold Sys.execPosix
  simp only [hsys, bind_assoc]
  rw [run_bind_ok hck, T.prepend_nil, run_bind_ok hws, T.prepend_nil]
  rw [Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hmain, bind_assoc, run_bind_ok hes,
    T.prepend_nil]
  show (Sys.runSection cfg (.descriptor (.lookup (OS.Linux.unsigned32 fd.toNat)
    (.lseek (OS.Linux.signed64 off.toNat) (OS.Linux.unsigned32 wh.toNat)))) >>= _).run o t = _
  rw [hu, hu', run_bind_ok (run_lookup_found hsl hsh), T.prepend_nil]
  rfl

/-- **The position test** on description `dd`: it reads the reference count, so the operation
goes on under the position lock for a directory or a shared description (`seekLocked`), without
it for a description that counts one reference; the state unchanged, no event. -/
theorem run_resume_position {cfg : SemCfg} {o : Orc} {t : St} {dd : Nat}
    {e : OS.Description} {op : OS.Linux.DescriptorCall Val} (hmain : Sys.mainOnly ‹Who› = true)
    (hsrc : cfg.osSource = .oracle) (hdesc : t.os.descriptionAt dd = some e) :
    (Sys.resume cfg (.descriptor (.position dd false op)) : M Sys.Ret).run o t =
      .ret [] (.ok (.next (.descriptor (.operate dd false
        (seekLocked e (t.os.counterAt (.referenceCount dd))) op))), t) := by
  have hset : t.setOs t.os = t := by cases t; rfl
  obtain ⟨tg, md, ap, nb, fl, of⟩ := e
  rw [Sys.resume_oracle hsrc]
  unfold Sys.runSection OS.OSOps.run
  rw [Sys.onMain_of_mainOnly hmain]
  cases tg <;>
  simp (config := { decide := true }) only [Sys.osOps, osReq_mem, osReqPlain,
    OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf, OS.Spec.mapResult,
    OS.Linux.Descriptor.sectionOf, OS.Linux.Descriptor.position, OS.OSOps.lockAll,
    OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M,
    List.mapM_cons, List.mapM_nil, M.run_modify_bind, bind_assoc, pure_bind, M.run_get_bind,
    ite_true, Sys.answer, OS.give, OS.Spec.writes, OS.State.bumpAll, List.map_nil,
    List.reverse_nil, List.foldl_nil, OS.Outcome.mapResult, OS.Linux.Next.map, List.append_nil,
    OS.State.wordValue, bne_one, seekLocked, Bool.or_true, Bool.or_false, hdesc, hset,
    SemM.run_pure] <;>
  rfl

/-- **The new offset `n` set, or `EINVAL`, then the locks released** (`Offset.moveTo`, then
`seekLocks`): a target below `0` or past `largestSigned` fails and leaves the offset; otherwise
description `dd`'s offset becomes `n`, which the call returns. Either way the release writes the
position lock's word when the operation holds the lock (`lk`). -/
def seekMove (lk : Bool) (dd : Nat) (e : OS.Description) (n : Int) : M Sys.Ret :=
  if n < 0 ∨ (OS.Linux.largestSigned : Int) < n then
    modify (fun s => s.setOs (s.os.bumpAll (seekLocks lk dd))) >>= fun _ =>
      pure (.done (.error ⟨OS.Linux.X86_64.ErrorNumber.EINVAL⟩))
  else
    modify (fun s => s.setOs ((s.os.setDescription dd { e with offset := some n.toNat }).bumpAll
      (seekLocks lk dd))) >>= fun _ => pure (.done (.value n.toNat))

/-- **The operate section of `lseek` from `SEEK_SET` or `SEEK_CUR`** on description `dd`, which
has a position lock and offset `o₀`, under that lock or not (`lk`): no question to the
environment, the new offset set (`seekMove`). -/
theorem run_resume_lseek_now {cfg : SemCfg} {o : Orc} {t : St} {dd : Nat} {lk : Bool}
    {op : OS.Linux.DescriptorCall Val} {e : OS.Description} {x : Int} {wh o₀ : Nat}
    (hop : op = .lseek x wh) (hmain : Sys.mainOnly ‹Who› = true) (hsrc : cfg.osSource = .oracle)
    (hdesc : t.os.descriptionAt dd = some e)
    (hatom : OS.Linux.Descriptor.atomicPosition e.target = true) (hoff : e.offset = some o₀)
    (hwh : wh = OS.Linux.X86_64.Seek.SEEK_SET ∨ wh = OS.Linux.X86_64.Seek.SEEK_CUR) :
    (Sys.resume cfg (.descriptor (.operate dd false lk op)) : M Sys.Ret).run o t =
      (seekMove lk dd e (if wh = OS.Linux.X86_64.Seek.SEEK_SET then x else o₀ + x)).run o t := by
  subst hop
  have hset : t.setOs t.os = t := by cases t; rfl
  have hfl : ∀ w, OS.Linux.Offset.takesFlagsLock x w e = false := fun w => by
    simp [OS.Linux.Offset.takesFlagsLock, hatom]
  rw [Sys.resume_oracle hsrc]
  unfold Sys.runSection OS.OSOps.run seekMove
  rw [Sys.onMain_of_mainOnly hmain]
  rcases hwh with rfl | rfl
  · cases lk <;> by_cases hr : x < 0 ∨ (OS.Linux.largestSigned : Int) < x <;>
    simp (config := { decide := true }) only [Sys.osOps, Sys.answer, osReq_mem, osReqPlain,
      OS.Linux.Table.spec, OS.Spec.select,
      OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
      OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.body, OS.Linux.Offset.lseek, OS.Linux.Offset.moveTo,
      OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll,
      OS.OSOps.emitAll, forM_nil_M, forM_one_M, List.mapM_nil, M.run_modify_bind,
      bind_assoc, pure_bind, M.run_get_bind, hdesc, hfl, hoff, Option.isSome_some,
      OS.Linux.X86_64.Seek.SEEK_SET, OS.Linux.X86_64.Seek.SEEK_CUR,
      OS.Linux.X86_64.Seek.SEEK_END, OS.Linux.X86_64.Seek.SEEK_HOLE, Sys.draw,
      Bool.false_eq_true, and_true, List.append_nil, List.nil_append,
      List.reverse_nil, List.reverse_cons, ↓reduceIte, hr, OS.Spec.writes, OS.State.bumpAll,
      seekLocks, OS.give, OS.Outcome.mapResult, OS.Linux.Descriptor.afterOperation,
      OS.Linux.Next.map, List.map_nil, List.foldl_nil, List.foldl_cons,
      OS.Linux.ReadWrite.fails, hset, SemM.run_pure]
  · cases lk <;> by_cases hr : (o₀ : Int) + x < 0 ∨ (OS.Linux.largestSigned : Int) < o₀ + x <;>
    simp (config := { decide := true }) only [Sys.osOps, Sys.answer, osReq_mem, osReqPlain,
      OS.Linux.Table.spec, OS.Spec.select,
      OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
      OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.body, OS.Linux.Offset.lseek, OS.Linux.Offset.moveTo,
      OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll,
      OS.OSOps.emitAll, forM_nil_M, forM_one_M, List.mapM_nil, M.run_modify_bind,
      bind_assoc, pure_bind, M.run_get_bind, hdesc, hfl, hoff, Option.isSome_some,
      OS.Linux.X86_64.Seek.SEEK_SET, OS.Linux.X86_64.Seek.SEEK_CUR,
      OS.Linux.X86_64.Seek.SEEK_END, OS.Linux.X86_64.Seek.SEEK_HOLE, Sys.draw,
      Bool.false_eq_true, and_true, List.append_nil, List.nil_append,
      List.reverse_nil, List.reverse_cons, ↓reduceIte, hr, OS.Spec.writes, OS.State.bumpAll,
      seekLocks, OS.give, OS.Outcome.mapResult, OS.Linux.Descriptor.afterOperation,
      OS.Linux.Next.map, List.map_nil, List.foldl_nil, List.foldl_cons,
      OS.Linux.ReadWrite.fails, hset, SemM.run_pure]

/-- **The steps of `lseek` from `SEEK_END`**, under the position lock or not (`lk`): the
environment's first answer `c`; an odd one fails with the error it names, the locks released;
otherwise the 13 answers after it are the file's metadata, and the new offset is its size plus
`x` (`seekMove`). -/
def seekEndSteps (lk : Bool) (dd : Nat) (e : OS.Description) (x : Int) : M Sys.Ret :=
  chooseEnv >>= fun c =>
    if c % 2 = 1 then
      modify (fun s => s.setOs (s.os.bumpAll (seekLocks lk dd))) >>= fun _ =>
        pure (.done (.error (Sys.errnoOf (c / 2))))
    else chooseEnvs 13 >>= fun ns => seekMove lk dd e ((Sys.statOf ns).size + x)

/-- **The operate section of `lseek` from `SEEK_END`** on description `dd`, which has a position
lock and an offset, under that lock or not (`lk`), runs as its steps (`seekEndSteps`). -/
theorem run_resume_lseek_end {cfg : SemCfg} {o : Orc} {t : St} {dd : Nat} {lk : Bool}
    {op : OS.Linux.DescriptorCall Val} {e : OS.Description} {x : Int} {wh o₀ : Nat}
    (hop : op = .lseek x wh) (hend : wh = OS.Linux.X86_64.Seek.SEEK_END)
    (hmain : Sys.mainOnly ‹Who› = true) (hsrc : cfg.osSource = .oracle)
    (hdesc : t.os.descriptionAt dd = some e)
    (hatom : OS.Linux.Descriptor.atomicPosition e.target = true) (hoff : e.offset = some o₀) :
    (Sys.resume cfg (.descriptor (.operate dd false lk op)) : M Sys.Ret).run o t =
      (seekEndSteps lk dd e x).run o t := by
  subst hop hend
  have hfl : ∀ w, OS.Linux.Offset.takesFlagsLock x w e = false := fun w => by
    simp [OS.Linux.Offset.takesFlagsLock, hatom]
  obtain ⟨c, tk, hce⟩ := OnlyTicks.chooseEnv o t
  have h0 : (chooseEnvs 0 : M (List Nat)) = pure [] := rfl
  have hto : (t.setTicks tk).os = t.os := rfl
  have hset : (t.setTicks tk).setOs t.os = t.setTicks tk := by cases t; rfl
  rw [Sys.resume_oracle hsrc]
  unfold Sys.runSection OS.OSOps.run seekEndSteps seekMove
  rw [Sys.onMain_of_mainOnly hmain]
  by_cases hc : c % 2 = 1
  · cases lk <;>
    simp (config := { decide := true }) only [Sys.osOps, osReq_mem, osReqPlain,
      OS.Linux.Table.spec, OS.Spec.select,
      OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
      OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.body, OS.Linux.Offset.lseek, OS.OSOps.lockAll,
      OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M,
      forM_one_M, List.mapM_nil, M.run_modify_bind, bind_assoc, pure_bind, M.run_get_bind,
      hdesc, hfl, hoff, Option.isSome_some, OS.Linux.X86_64.Seek.SEEK_SET,
      OS.Linux.X86_64.Seek.SEEK_CUR, OS.Linux.X86_64.Seek.SEEK_END,
      OS.Linux.X86_64.Seek.SEEK_HOLE, Sys.draw, Sys.answer, Sys.src, hsrc, Bool.false_eq_true,
      true_and, List.append_nil, List.nil_append, List.reverse_nil, List.reverse_cons, ↓reduceIte,
      run_bind_ok hce, T.prepend_nil, h0, Sys.need, Sys.answerOf, hc, hto, hset,
      OS.Spec.writes, OS.State.bumpAll, seekLocks, OS.give, OS.Outcome.mapResult,
      OS.Linux.Descriptor.afterOperation, OS.Linux.Next.map, List.map_nil, List.foldl_nil,
      List.foldl_cons, SemM.run_pure]
  · obtain ⟨ns, tk', hcs⟩ := OnlyTicks.chooseEnvs 13 o (t.setTicks tk)
    have hto' : ((t.setTicks tk).setTicks tk').os = t.os := rfl
    have hset₂ : ((t.setTicks tk).setTicks tk').setOs t.os = (t.setTicks tk).setTicks tk' := by
      cases t; rfl
    cases lk <;> by_cases hr : ((Sys.statOf ns).size + x : Int) < 0 ∨
        (OS.Linux.largestSigned : Int) < (Sys.statOf ns).size + x <;>
    simp (config := { decide := true }) only [Sys.osOps, osReq_mem, osReqPlain,
      OS.Linux.Table.spec, OS.Spec.select,
      OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
      OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.body, OS.Linux.Offset.lseek, OS.Linux.Offset.moveTo,
      OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll,
      OS.OSOps.emitAll, forM_nil_M, forM_one_M, List.mapM_nil, M.run_modify_bind,
      bind_assoc, pure_bind, M.run_get_bind, hdesc, hfl, hoff, Option.isSome_some,
      OS.Linux.X86_64.Seek.SEEK_SET, OS.Linux.X86_64.Seek.SEEK_CUR,
      OS.Linux.X86_64.Seek.SEEK_END, OS.Linux.X86_64.Seek.SEEK_HOLE, Sys.draw, Sys.answer,
      Sys.src, hsrc, Bool.false_eq_true, true_and, List.append_nil, List.nil_append,
      List.reverse_nil, List.reverse_cons, ↓reduceIte, run_bind_ok hce, run_bind_ok hcs,
      T.prepend_nil, Sys.need, Sys.answerOf, hc, hto', hset₂, hr, OS.Spec.writes,
      OS.State.bumpAll, seekLocks, OS.give, OS.Outcome.mapResult,
      OS.Linux.Descriptor.afterOperation, OS.Linux.Next.map, List.map_nil, List.foldl_nil,
      List.foldl_cons, OS.Linux.ReadWrite.fails, SemM.run_pure]

/-- **The operate section of `lseek` on a description without an offset**: it fails at once with
`EINVAL` or `ESPIPE` (`seekErr`); the state unchanged, no event. -/
theorem run_resume_lseek_stream {cfg : SemCfg} {o : Orc} {t : St} {dd : Nat}
    {op : OS.Linux.DescriptorCall Val} {e : OS.Description} {x : Int} {wh : Nat}
    (hop : op = .lseek x wh) (hmain : Sys.mainOnly ‹Who› = true) (hsrc : cfg.osSource = .oracle)
    (hdesc : t.os.descriptionAt dd = some e) (hoff : e.offset = none) :
    (Sys.resume cfg (.descriptor (.operate dd false false op)) : M Sys.Ret).run o t =
      .ret [] (.ok (.done (.error ⟨seekErr wh⟩)), t) := by
  subst hop
  have hset : t.setOs t.os = t := by cases t; rfl
  have hfl : OS.Linux.Offset.takesFlagsLock x wh e = false := by
    simp [OS.Linux.Offset.takesFlagsLock, hoff]
  rw [Sys.resume_oracle hsrc]
  unfold Sys.runSection OS.OSOps.run seekErr
  rw [Sys.onMain_of_mainOnly hmain]
  by_cases hh : OS.Linux.X86_64.Seek.SEEK_HOLE < wh <;>
  simp (config := { decide := true }) only [Sys.osOps, osReq_mem, osReqPlain, OS.Linux.Table.spec,
    OS.Spec.select,
    OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
    OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
    OS.Linux.DescriptorCall.body, OS.Linux.Offset.lseek, OS.OSOps.lockAll,
    OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M,
    List.mapM_nil, M.run_modify_bind, bind_assoc, pure_bind, M.run_get_bind, hdesc, hfl,
    hoff, Option.isSome_none, hh, Sys.answer, Bool.false_eq_true, and_false, List.append_nil,
    List.reverse_nil, ↓reduceIte, OS.Spec.writes, OS.State.bumpAll, OS.give,
    OS.Outcome.mapResult, OS.Linux.Descriptor.afterOperation, OS.Linux.Next.map, List.map_nil,
    List.foldl_nil, OS.Linux.ReadWrite.fails, hset, SemM.run_pure]

end Runs

/-! ## The sections as triples -/

section Steps
variable [Who]

/-- The frame of a `lseek` call that keeps phase `ph` for its next step. -/
abbrev seekNext (d : DeclId) (dc : Decl) (fd : BitVec 32) (off : BitVec 64) (wh : BitVec 32)
    (tys : List Ty) (site : FnAttrs)
    (ph : OS.Linux.Descriptor.Phase (OS.Linux.DescriptorCall Val)) : EnvFrame :=
  { envOf d dc (seekArgs fd off wh) tys site with sys := some (.descriptor ph) }

/-- **`lseek`'s first step**, the lookup: from the caller's state `s₀` under the built-in's
limits, the call goes on with the phase `ph` after the lookup of description `dd` (`hph`); the
state and the resources unchanged. -/
theorem ltripleO_lseek_first {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {off : BitVec 64} {wh : BitVec 32} {tys : List Ty} {site : FnAttrs}
    {s₀ : St} (hC : PosixCall m d dc .lseek (seekArgs fd off wh) tys site s₀)
    (hsrc : cfg.osSource = .oracle)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description}
    (hslot : slots.getD fd.toNat .free = .open dd fl)
    {cd : OS.Contents PosixExt} (hce : cd.object = .description e)
    {ph : OS.Linux.Descriptor.Phase (OS.Linux.DescriptorCall Val)}
    (hph : ∀ o : OS.State PosixExt, o.descriptionAt dd = some e →
      OS.Linux.Descriptor.found OS.Linux.DescriptorCall.operation o dd false (seekOp off wh) = ph)
    {b : BlockId} {w₀ : BitVec 32} {F : OProp} :
    LTriple stOsL (Libc.exec cfg m (.posix .lseek) (envOf d dc (seekArgs fd off wh) tys site) dc
        (seekArgs fd off wh))
      (fun _ s _ r => s = pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀ ∧
        (fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F) r)
      (fun v _ s _ r => (v = .next (.descriptor ph) ∧
        s = pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀) ∧
        (fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_of_runOwn _ _ _ (fun o s R hs hown => ?_) _ _
  subst hs
  obtain ⟨hsl, hsh, hdesc, -⟩ := write_facts hce hown
  refine ⟨_, [], _, ?_, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  show (Sys.execPosix cfg .lseek (envOf d dc (seekArgs fd off wh) tys site) dc
    (seekArgs fd off wh) : M Libc.Res).run o _ = _
  rw [run_lseek_first (t := pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀) rfl hC.main
    hsrc hC.started (by rw [hsl]; exact hslot) hsh, hph _ hdesc]

/-- **`lseek`'s position test**, from the frame that keeps it, on description `dd` whose cell is
`cd`: the call goes on with the operation, under the position lock for a directory or a cell whose
reference count is not `1` (`seekLocked`); the state and the resources unchanged. -/
theorem ltripleO_lseek_position {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {off : BitVec 64} {wh : BitVec 32} {tys : List Ty} {site : FnAttrs}
    {s₀ : St} (hC : PosixCall m d dc .lseek (seekArgs fd off wh) tys site s₀)
    (hsrc : cfg.osSource = .oracle)
    {p : Perm} {slots : List OS.Slot} {dd : Nat} {e : OS.Description}
    {cd : OS.Contents PosixExt} (hce : cd.object = .description e) {b : BlockId} {w₀ : BitVec 32}
    {F : OProp} :
    LTriple stOsL (Libc.exec cfg m (.posix .lseek)
        (seekNext d dc fd off wh tys site (.position dd false (seekOp off wh))) dc
        (seekArgs fd off wh))
      (fun _ s _ r => s = pushEnv (seekNext d dc fd off wh tys site
        (.position dd false (seekOp off wh))) s₀ ∧ seekRes p slots dd cd b w₀ F r)
      (fun v _ s _ r => (v = .next (.descriptor (.operate dd false
          (seekLocked e (cd.counters (.referenceCount dd))) (seekOp off wh))) ∧
        s = pushEnv (seekNext d dc fd off wh tys site (.position dd false (seekOp off wh))) s₀) ∧
        seekRes p slots dd cd b w₀ F r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_of_runOwn _ _ _ (fun o s R hs hown => ?_) _ _
  subst hs
  obtain ⟨-, -, hdesc, -⟩ := write_facts hce hown
  have hown' : own (R ∗ (osPt (.description dd) Perm.full cd ∗
      (fdTable p slots ∗ (ownErrno b w₀).inl ∗ F))) (stOsL.get (pushEnv (seekNext d dc fd off wh
        tys site (.position dd false (seekOp off wh))) s₀)) := by
    rw [← seekRes_swap]; exact hown
  have hc := osPt_contents hown'
  have hcnt : cd.counters (.referenceCount dd) = (pushEnv (seekNext d dc fd off wh tys site
      (.position dd false (seekOp off wh))) s₀).os.counterAt (.referenceCount dd) := by
    simp only [OS.State.contents?, OS.State.objectAt, hdesc, Option.map_some,
      Option.some.injEq] at hc
    subst hc
    simp [OS.Word.key]
  rw [hcnt]
  refine ⟨_, [], _, ?_, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  show (Sys.resume cfg (.descriptor (.position dd false (seekOp off wh))) >>= fun r =>
    Sys.posixFinish .lseek (seekNext d dc fd off wh tys site
      (.position dd false (seekOp off wh))) dc r).run o _ = _
  rw [run_bind_ok (run_resume_position hC.main hsrc hdesc), T.prepend_nil]
  rfl

omit [Who] in
/-- **Description `dd`'s cell written by a change of the OS state** `t.os` to `f t.os` that keeps
all but that cell (`OsKeeps`) and gives the cell `cd` the contents `c'`: owned in full, it holds
`c'` after; any owned `G` passes. -/
theorem ltripleO_modifyDesc (t : St) (f : OS.State PosixExt → OS.State PosixExt) {dd : Nat}
    {cd c' : OS.Contents PosixExt}
    (hk : OsKeeps (· = .description dd) (fun _ => False) t.os (f t.os))
    (hc : t.os.contents? (.description dd) = some cd →
      (f t.os).contents? (.description dd) = some c')
    (G : OProp) :
    LTriple stOsL (modify (fun s : St => s.setOs (f s.os)) : M PUnit)
      (fun _ s _ r => s = t ∧ (osPt (.description dd) Perm.full cd ∗ G) r)
      (fun _ _ s _ r => s = t.setOs (f t.os) ∧ (osPt (.description dd) Perm.full c' ∗ G) r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleO_of_run_os (fun s => s = t) (fun _ s => s = t.setOs (f t.os))
    (osPt (.description dd) Perm.full cd) (osPt (.description dd) Perm.full c')
    (· = .description dd) (fun _ => False) (fun o s r hs _ hv hA => by
      subst hs
      refine ⟨(), _, run_modify _ o _, rfl, rfl, hk, fun k hk' => ?_, fun _ h => h.elim,
        osPt_after hk hA (hc (osPt_view hv hA))⟩
      subst hk'
      exact ⟨_, hA.1⟩) G _ _

/-- **The operation's end on a failure**: the locks released (`seekLocks`), then `-1` returned with
`errno` holding `er`; the cell `cd` given back with the lock word's version advanced
(`unlockCell`); the activations, addresses and global part kept (`PosixKept`). -/
theorem ltripleO_seekFail (E : EnvFrame) (dc : Decl) (t : St) {b : BlockId} (hE : ErrnoAt t b)
    (hw : (E.attrs.mem.errnomem.excludes .write ||
      t.acts.any (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased t b = true) (hst : t.os.started = true)
    {p : Perm} {slots : List OS.Slot} {dd : Nat} {cd : OS.Contents PosixExt} (lk : Bool)
    (er : OS.Errno) (w₀ : BitVec 32) (F : OProp) :
    LTriple stOsL (modify (fun s : St => s.setOs (s.os.bumpAll (seekLocks lk dd))) >>= fun _ =>
        Sys.posixFinish .lseek E dc (.done (.error er)))
      (fun _ s _ r => s = t ∧ seekRes p slots dd cd b w₀ F r)
      (fun v _ s _ r => PosixKept t s ∧ v = .ret (Sys.posixVal .lseek (-1)) ∧
        seekRes p slots dd (unlockCell dd lk cd) b (BitVec.ofNat 32 er.code) F r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.bind ((ltripleO_modifyDesc t (fun o => o.bumpAll (seekLocks lk dd))
    (osKeeps_bumpLocks t.os lk dd) (contents_bumpLocks lk)
    (fdTable p slots ∗ (ownErrno b w₀).inl ∗ F)).pre
      fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [seekRes_swap] at hr; exact hr⟩) fun _ => ?_
  refine ((ltripleO_finish_error .lseek E dc er (t.setOs (t.os.bumpAll (seekLocks lk dd)))
    (hE.congr rfl rfl) hw hN w₀
    (fdTable p slots ∗ osPt (.description dd) Perm.full (unlockCell dd lk cd) ∗ F)).pre
      fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, ?_⟩).post fun _ _ s _ rr ⟨⟨hv, hM, hg⟩, hr⟩ => ?_
  · obtain ⟨hMa, hMd, hMo⟩ := hM.kept
    refine ⟨⟨hMa, hMd, hg, by rw [hMo]; cases lk <;> exact hst⟩, hv, ?_⟩
    rw [seekRes_split]
    exact hr
  · rw [← seekRes_swap, seekRes_split] at hr
    exact hr

/-- **The new offset set, or `EINVAL`, and the call's end** (`seekMove`, then `posixFinish`), from
the state `t` whose description `dd` is `e`, held by the owned cell `cd`, under the position lock
or not (`lk`), for a target `n` that is `seekTarget o₀ sz x wh` (`hn`): `n` in range becomes the
offset in the cell (`seekCell`) and is returned with `errno` unchanged; out of range, `-1` with
`errno` holding `EINVAL`, the offset unchanged (`SeekOut`); the lock's release advances its word's
version in the cell either way (`unlockCell`); the activations, addresses and global part kept
(`PosixKept`). -/
theorem ltripleO_seekMove (E : EnvFrame) (dc : Decl) (t : St) {b : BlockId} (hE : ErrnoAt t b)
    (hw : (E.attrs.mem.errnomem.excludes .write ||
      t.acts.any (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased t b = true) (hst : t.os.started = true)
    {p : Perm} {slots : List OS.Slot} {dd : Nat} {e : OS.Description}
    (hdesc : t.os.descriptionAt dd = some e) {cd : OS.Contents PosixExt}
    {o₀ sz : Nat} {x : Int} {wh : Nat} {n : Int} (hn : seekTarget o₀ sz x wh = n) (lk : Bool)
    (w₀ : BitVec 32) (F : OProp) :
    LTriple stOsL (seekMove lk dd e n >>= fun r => Sys.posixFinish .lseek E dc r)
      (fun _ s _ r => s = t ∧ seekRes p slots dd cd b w₀ F r)
      (fun v _ s _ r => PosixKept t s ∧ ∃ val k w, v = .ret val ∧
        SeekOut o₀ x wh w₀ k val w ∧
        seekRes p slots dd (unlockCell dd lk (seekCell cd e k)) b w F r)
      (fun _ _ _ _ => False) DivPost.total := by
  unfold seekMove
  by_cases hbad : n < 0 ∨ (OS.Linux.largestSigned : Int) < n
  · simp only [hbad, ↓reduceIte, bind_assoc, pure_bind]
    exact (ltripleO_seekFail E dc t hE hw hN hst lk ⟨OS.Linux.X86_64.ErrorNumber.EINVAL⟩ w₀
      F).post fun _ _ _ _ _ ⟨hK, hv, hr⟩ => ⟨hK, _, none, _, hv, Or.inr ⟨rfl,
        by simp [Sys.posixVal, Libc.PosixFn.ty], Or.inl ⟨sz, by rw [hn]; exact hbad, rfl⟩⟩, hr⟩
  simp only [hbad, ↓reduceIte, bind_assoc, pure_bind]
  refine LTriple.bind ((ltripleO_modifyDesc t
    (fun o => (o.setDescription dd { e with offset := some n.toNat }).bumpAll (seekLocks lk dd))
    ((osKeeps_setDescription hdesc).trans (osKeeps_bumpLocks _ lk dd))
    (fun hc => contents_bumpLocks lk (contents_setDescription hdesc hc))
    (fdTable p slots ∗ (ownErrno b w₀).inl ∗ F)).pre
      fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [seekRes_swap] at hr; exact hr⟩) fun _ => ?_
  refine LTriple.ret fun o s h rr ⟨hs, hr⟩ => ?_
  subst hs
  refine ⟨⟨rfl, rfl, rfl, by cases lk <;> exact hst⟩, _, some n.toNat, w₀, rfl,
    Or.inl ⟨n.toNat, sz, rfl, by rw [hn]; omega, by omega, by
      rw [show Sys.posixVal .lseek (n.toNat : Int) =
          .int 64 (.val (BitVec.ofInt 64 (n.toNat : Int)))
        from rfl, BitVec.ofInt_natCast], rfl⟩, ?_⟩
  rw [seekRes_swap]
  exact hr

/-- **`lseek`'s operation on a description with a position lock and offset `o₀`**, from the frame
that keeps it, under the position lock or not (`lk`), for `SEEK_SET`, `SEEK_CUR` or `SEEK_END`:
the new offset set and returned, or `-1` with `errno` set (`SeekOut`), the description's cell
after it (`seekCell`), its lock word's version advanced under the lock (`unlockCell`); only the
description's cell, the oracle counters and `errno` change. -/
theorem ltripleO_lseek_operate {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {off : BitVec 64} {wh : BitVec 32} {tys : List Ty} {site : FnAttrs}
    {s₀ : St} (hC : PosixCall m d dc .lseek (seekArgs fd off wh) tys site s₀)
    (hsrc : cfg.osSource = .oracle) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (seekArgs fd off wh) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀) b = true)
    (hwh : wh.toNat ≤ OS.Linux.X86_64.Seek.SEEK_END)
    {p : Perm} {slots : List OS.Slot} {dd : Nat} {e : OS.Description} {o₀ : Nat}
    (hatom : OS.Linux.Descriptor.atomicPosition e.target = true) (hoff : e.offset = some o₀)
    {cd : OS.Contents PosixExt} (hce : cd.object = .description e) (lk : Bool)
    {w₀ : BitVec 32} {F : OProp} :
    LTriple stOsL (Libc.exec cfg m (.posix .lseek)
        (seekNext d dc fd off wh tys site (.operate dd false lk (seekOp off wh))) dc
        (seekArgs fd off wh))
      (fun _ s _ r => s = pushEnv (seekNext d dc fd off wh tys site
        (.operate dd false lk (seekOp off wh))) s₀ ∧ seekRes p slots dd cd b w₀ F r)
      (fun v _ s _ r => ((∃ val, v = .ret val) ∧ PosixKept (pushEnv (seekNext d dc fd off wh tys
          site (.operate dd false lk (seekOp off wh))) s₀) s) ∧
        ∃ val n w, v = .ret val ∧ SeekOut o₀ (OS.Linux.signed64 off.toNat) wh.toNat w₀ n val w ∧
          seekRes p slots dd (unlockCell dd lk (seekCell cd e n)) b w F r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.of_own (φ := fun s => s.os.descriptionAt dd = some e)
    (fun _ _ _ _ h => (write_facts hce (own_mono (sep_mono fun _ hr => hr.2) h)).2.2.1) ?_
  refine (LTriple.pure_pre (φ := (pushEnv (seekNext d dc fd off wh tys site
      (.operate dd false lk (seekOp off wh))) s₀).os.descriptionAt dd = some e)
    (P := fun _ s _ r => s = pushEnv (seekNext d dc fd off wh tys site
      (.operate dd false lk (seekOp off wh))) s₀ ∧ seekRes p slots dd cd b w₀ F r)
    fun hdesc => ?_).pre fun _ _ _ _ h => ⟨h.2.1 ▸ h.1, h.2⟩
  show LTriple stOsL (Sys.resume cfg (.descriptor (.operate dd false lk (seekOp off wh))) >>=
    fun r => Sys.posixFinish .lseek (seekNext d dc fd off wh tys site
      (.operate dd false lk (seekOp off wh))) dc r) _ _ _ _
  have hst : (pushEnv (seekNext d dc fd off wh tys site (.operate dd false lk (seekOp off wh)))
      s₀).os.started = true := hC.started
  by_cases hend : wh.toNat = OS.Linux.X86_64.Seek.SEEK_END
  · refine LTriple.of_run_eq (y := seekEndSteps lk dd e (OS.Linux.signed64 off.toNat) >>= fun r =>
        Sys.posixFinish .lseek (seekNext d dc fd off wh tys site
          (.operate dd false lk (seekOp off wh))) dc r)
      (fun o s hs => by
        subst hs
        rw [SemM.run_bind, SemM.run_bind,
          run_resume_lseek_end rfl hend hC.main hsrc hdesc hatom hoff]) ?_
    unfold seekEndSteps
    simp only [bind_assoc]
    refine LTriple.bind (ltripleO_of_run
      (fun s => s = pushEnv (seekNext d dc fd off wh tys site
        (.operate dd false lk (seekOp off wh))) s₀)
      (fun _ s => ∃ tk, s = (pushEnv (seekNext d dc fd off wh tys site
        (.operate dd false lk (seekOp off wh))) s₀).setTicks tk)
      (fun o s hs => ?_) _ _ _) fun c => ?_
    · obtain ⟨c, tk, hce⟩ := OnlyTicks.chooseEnv o s
      subst hs
      exact ⟨c, _, hce, rfl, rfl, tk, rfl⟩
    by_cases hc : c % 2 = 1
    · -- the environment's error
      simp only [hc, ↓reduceIte, bind_assoc, pure_bind]
      refine (LTriple.exists (A := Ticks) (P := fun tk _ s _ rr =>
          s = (pushEnv (seekNext d dc fd off wh tys site
            (.operate dd false lk (seekOp off wh))) s₀).setTicks tk ∧
          seekRes p slots dd cd b w₀ F rr) fun tk => ?_).pre
        fun _ _ _ _ ⟨⟨tk, hs⟩, hr⟩ => ⟨tk, hs, hr⟩
      exact (ltripleO_seekFail _ dc ((pushEnv (seekNext d dc fd off wh tys site
          (.operate dd false lk (seekOp off wh))) s₀).setTicks tk) (hE.congr rfl rfl) hw hN
        hC.started lk (Sys.errnoOf (c / 2)) w₀ F).post
        fun _ _ _ _ _ ⟨⟨hMa, hMd, hg, hs⟩, hv, hr⟩ => ⟨⟨⟨_, hv⟩, hMa, hMd, hg, hs⟩, _, none, _,
          hv, Or.inr ⟨rfl, by simp [Sys.posixVal, Libc.PosixFn.ty], Or.inr ⟨hend, _, rfl⟩⟩, hr⟩
    simp only [hc, ↓reduceIte, bind_assoc]
    refine LTriple.bind (ltripleO_of_run
      (fun s => ∃ tk, s = (pushEnv (seekNext d dc fd off wh tys site
        (.operate dd false lk (seekOp off wh))) s₀).setTicks tk)
      (fun _ s => ∃ tk, s = (pushEnv (seekNext d dc fd off wh tys site
        (.operate dd false lk (seekOp off wh))) s₀).setTicks tk)
      (fun o s ⟨tk, hs⟩ => ?_) _ _ _) fun ns => ?_
    · obtain ⟨ns, tk', hcs⟩ := OnlyTicks.chooseEnvs 13 o s
      subst hs
      exact ⟨ns, _, hcs, rfl, rfl, tk', rfl⟩
    refine (LTriple.exists (A := Ticks) (P := fun tk _ s _ rr =>
        s = (pushEnv (seekNext d dc fd off wh tys site
          (.operate dd false lk (seekOp off wh))) s₀).setTicks tk ∧
        seekRes p slots dd cd b w₀ F rr) fun tk => ?_).pre
      fun _ _ _ _ ⟨⟨tk, hs⟩, hr⟩ => ⟨tk, hs, hr⟩
    exact (ltripleO_seekMove
      (seekNext d dc fd off wh tys site (.operate dd false lk (seekOp off wh)))
      dc ((pushEnv (seekNext d dc fd off wh tys site (.operate dd false lk (seekOp off wh)))
        s₀).setTicks tk) (hE.congr rfl rfl) hw hN hC.started hdesc (o₀ := o₀)
      (sz := (Sys.statOf ns).size) (x := OS.Linux.signed64 off.toNat) (wh := wh.toNat)
      (n := (Sys.statOf ns).size + OS.Linux.signed64 off.toNat)
      (by simp [seekTarget, hend, OS.Linux.X86_64.Seek.SEEK_SET, OS.Linux.X86_64.Seek.SEEK_CUR,
        OS.Linux.X86_64.Seek.SEEK_END]) lk w₀ F).post
      fun _ _ _ _ _ ⟨hK, val, n, w, hv, hO, hr⟩ => ⟨⟨⟨_, hv⟩, hK⟩, val, n, w, hv, hO, hr⟩
  · have hwh' : wh.toNat = OS.Linux.X86_64.Seek.SEEK_SET ∨
        wh.toNat = OS.Linux.X86_64.Seek.SEEK_CUR := by
      simp only [OS.Linux.X86_64.Seek.SEEK_SET, OS.Linux.X86_64.Seek.SEEK_CUR,
        OS.Linux.X86_64.Seek.SEEK_END] at hwh hend ⊢
      omega
    refine LTriple.of_run_eq (y := seekMove lk dd e (if wh.toNat = OS.Linux.X86_64.Seek.SEEK_SET
        then OS.Linux.signed64 off.toNat else o₀ + OS.Linux.signed64 off.toNat) >>= fun r =>
        Sys.posixFinish .lseek (seekNext d dc fd off wh tys site
          (.operate dd false lk (seekOp off wh))) dc r)
      (fun o s hs => by
        subst hs
        rw [SemM.run_bind, SemM.run_bind,
          run_resume_lseek_now rfl hC.main hsrc hdesc hatom hoff hwh']) ?_
    exact (ltripleO_seekMove
      (seekNext d dc fd off wh tys site (.operate dd false lk (seekOp off wh)))
      dc (pushEnv (seekNext d dc fd off wh tys site (.operate dd false lk (seekOp off wh))) s₀)
      (hE.congr rfl rfl) hw hN hst hdesc (o₀ := o₀) (sz := 0) (x := OS.Linux.signed64 off.toNat)
      (wh := wh.toNat) (n := if wh.toNat = OS.Linux.X86_64.Seek.SEEK_SET
        then OS.Linux.signed64 off.toNat else o₀ + OS.Linux.signed64 off.toNat)
      (by rcases hwh' with h | h <;> simp [seekTarget, h, OS.Linux.X86_64.Seek.SEEK_SET,
        OS.Linux.X86_64.Seek.SEEK_CUR]) lk w₀ F).post
      fun _ _ _ _ _ ⟨hK, val, n, w, hv, hO, hr⟩ => ⟨⟨⟨_, hv⟩, hK⟩, val, n, w, hv, hO, hr⟩

end Steps

/-! ## The contracts -/

section Contract
variable [Who]

/-- **`lseek` on a description with a position lock and an offset, called** (`Sys.execPosix`,
three steps of the call's frame): for a declaration that is the POSIX entry `lseek`
(`PosixCall`), on descriptor `fd` whose slot in the table names description `dd`, a regular file
or a directory (`atomicPosition`) at offset `o₀`, its cell `cd` owned in full, shared or not, from
origin `wh`, one of `SEEK_SET`, `SEEK_CUR` and `SEEK_END`, and `errno ↦ w₀` with the right to store
it (`ErrnoAt`, `hw`, `hN`): the call returns the new offset `k`, the target `off` from the start,
from `o₀` or from the size the environment answers (`seekTarget`), in range, with `errno` unchanged
and `k` the cell's offset; or `-1` with the offset unchanged and `errno` holding `EINVAL` for a
target out of range or, from the end, the environment's error (`SeekOut`, `seekCell`). A directory,
or a cell whose reference count is not `1`, takes the position lock (`seekLocked`), whose release
advances the lock word's version in the cell on every path (`unlockCell`); the release writes the
cell, so the contract owns it in full. The table unchanged, the caller's activations, addresses
and global part kept (`PosixKept`); any frame `F` passes; no error. The first step looks the
descriptor up, the second tests the reference count for the position lock, the third moves the
offset; only the third writes, the description's cell. -/
theorem ltripleO_call_lseek_offset {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {off : BitVec 64} {wh : BitVec 32} {tys : List Ty} {site : FnAttrs}
    {s₀ : St} (hC : PosixCall m d dc .lseek (seekArgs fd off wh) tys site s₀)
    (hsrc : cfg.osSource = .oracle) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (seekArgs fd off wh) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀) b = true)
    (hwh : wh.toNat ≤ OS.Linux.X86_64.Seek.SEEK_END)
    {p : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description} {o₀ : Nat}
    (hslot : slots.getD fd.toNat .free = .open dd fl)
    (hatom : OS.Linux.Descriptor.atomicPosition e.target = true) (hoff : e.offset = some o₀)
    {cd : OS.Contents PosixExt} (hce : cd.object = .description e) (F : OProp)
    (w₀ : BitVec 32) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, seekArgs fd off wh, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (fdTable p slots ∗ osPt (.description dd) Perm.full cd ∗
        (ownErrno b w₀).inl ∗ F) r)
      (fun v _ s _ r => PosixKept s₀ s ∧ ∃ (val : Val) (n : Option Nat) (w : BitVec 32),
        v = .ret val ∧ SeekOut o₀ off.toInt wh.toNat w₀ n val w ∧
        (fdTable p slots ∗ osPt (.description dd) Perm.full
          (unlockCell dd (seekLocked e (cd.counters (.referenceCount dd))) (seekCell cd e n)) ∗
          (ownErrno b w).inl ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hph : ∀ o : OS.State PosixExt, o.descriptionAt dd = some e →
      OS.Linux.Descriptor.found OS.Linux.DescriptorCall.operation o dd false (seekOp off wh) =
        .position dd false (seekOp off wh) := fun o h => by
    simp [OS.Linux.Descriptor.found, h, hatom, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.positioned]
  rw [← signed64_toNat]
  refine ltripleO_call_posix hC.decl hC.builtin hC.replaces
    (A := fun as _ s _ r => (as = seekArgs fd off wh ∧ s = s₀) ∧ seekRes p slots dd cd b w₀ F r)
    (B := fun _ _ _ _ _ _ => False)
    (N := fun c _ s _ r => (c = .descriptor (.position dd false (seekOp off wh)) ∧ s = s₀) ∧
      seekRes p slots dd cd b w₀ F r)
    ?_ ?_ ?_ (fun _ _ => LTriple.of_false fun _ _ _ _ h => h) ?_
  · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = seekArgs fd off wh ∧ s = s₀)
      (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
        hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
  · intro as o s h r ⟨⟨_, hs⟩, _⟩
    rw [hs]; exact hC.pending
  · intro as
    by_cases has : ¬(as = seekArgs fd off wh)
    · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
    obtain rfl : as = seekArgs fd off wh := Classical.byContradiction has
    exact (ltripleO_withLimits_of (fun a b => b = a) _ _ Libc.Res.endsRun s₀
      (fun s hs => by subst hs; cases s₀; rfl)
      (F := seekRes p slots dd cd b w₀ F)
      (B := fun v => v = .next (.descriptor (.position dd false (seekOp off wh))))
      (F' := fun _ => seekRes p slots dd cd b w₀ F)
      (ltripleO_lseek_first hC hsrc hslot hce hph) (fun v hv => by subst hv; rfl)).conseq
      (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
      (fun _ _ _ _ _ h => Or.inr (Or.inl ⟨_, h.1.1, ⟨rfl, h.1.2⟩, h.2⟩)) (fun _ _ _ _ h => h)
  intro c
  by_cases hc : ¬(c = .descriptor (.position dd false (seekOp off wh)))
  · exact LTriple.of_false fun _ _ _ _ h => hc h.1.1
  obtain rfl : c = .descriptor (.position dd false (seekOp off wh)) :=
    Classical.byContradiction hc
  refine (ltripleO_frame_posix
    (e := seekNext d dc fd off wh tys site (.position dd false (seekOp off wh))) rfl rfl hC.decl
    hC.builtin hC.replaces
    (P := fun _ s _ r => s = s₀ ∧ seekRes p slots dd cd b w₀ F r)
    (A := fun as _ s _ r => (as = seekArgs fd off wh ∧ s = s₀) ∧ seekRes p slots dd cd b w₀ F r)
    (B := fun _ _ _ _ _ _ => False)
    (N := fun c _ s _ r => (c = .descriptor (.operate dd false
      (seekLocked e (cd.counters (.referenceCount dd))) (seekOp off wh)) ∧ s = s₀) ∧
      seekRes p slots dd cd b w₀ F r)
    ?_ ?_ ?_ (fun _ _ => LTriple.of_false fun _ _ _ _ h => h) ?_).pre
    (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
  · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = seekArgs fd off wh ∧ s = s₀)
      (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
        hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
  · intro as o s h r ⟨⟨_, hs⟩, _⟩
    rw [hs]; exact hC.pending
  · intro as
    by_cases has : ¬(as = seekArgs fd off wh)
    · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
    obtain rfl : as = seekArgs fd off wh := Classical.byContradiction has
    exact (ltripleO_withLimits_of (fun a b => b = a) _ _ Libc.Res.endsRun s₀
      (fun s hs => by subst hs; cases s₀; rfl)
      (F := seekRes p slots dd cd b w₀ F)
      (B := fun v => v = .next (.descriptor (.operate dd false
      (seekLocked e (cd.counters (.referenceCount dd))) (seekOp off wh))))
      (F' := fun _ => seekRes p slots dd cd b w₀ F)
      (ltripleO_lseek_position hC hsrc hce) (fun v hv => by subst hv; rfl)).conseq
      (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
      (fun _ _ _ _ _ h => Or.inr (Or.inl ⟨_, h.1.1, ⟨rfl, h.1.2⟩, h.2⟩))
      (fun _ _ _ _ h => h)
  intro c
  by_cases hc : ¬(c = .descriptor (.operate dd false
      (seekLocked e (cd.counters (.referenceCount dd))) (seekOp off wh)))
  · exact LTriple.of_false fun _ _ _ _ h => hc h.1.1
  obtain rfl : c = .descriptor (.operate dd false
      (seekLocked e (cd.counters (.referenceCount dd))) (seekOp off wh)) :=
    Classical.byContradiction hc
  refine (ltripleO_frame_posix
    (e := seekNext d dc fd off wh tys site (.operate dd false
      (seekLocked e (cd.counters (.referenceCount dd))) (seekOp off wh))) rfl rfl
    hC.decl hC.builtin hC.replaces
    (P := fun _ s _ r => s = s₀ ∧ seekRes p slots dd cd b w₀ F r)
    (A := fun as _ s _ r => (as = seekArgs fd off wh ∧ s = s₀) ∧ seekRes p slots dd cd b w₀ F r)
    (B := fun _ val _ s _ r => PosixKept s₀ s ∧ ∃ n w,
      SeekOut o₀ (OS.Linux.signed64 off.toNat) wh.toNat w₀ n val w ∧
        seekRes p slots dd (unlockCell dd (seekLocked e (cd.counters (.referenceCount dd)))
          (seekCell cd e n)) b w F r)
    (N := fun _ _ _ _ _ => False) ?_ ?_ ?_ ?_
    (fun _ => LTriple.of_false fun _ _ _ _ h => h)).pre (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
  · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = seekArgs fd off wh ∧ s = s₀)
      (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
        hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
  · intro as o s h r ⟨⟨_, hs⟩, _⟩
    rw [hs]; exact hC.pending
  · intro as
    by_cases has : ¬(as = seekArgs fd off wh)
    · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
    obtain rfl : as = seekArgs fd off wh := Classical.byContradiction has
    exact (ltripleO_withLimits_of PosixKept _ _ Libc.Res.endsRun s₀
      (fun s ⟨ha, had, hg, hs⟩ => ⟨by show s.acts.tail = s₀.acts; rw [ha]; rfl, had, hg, hs⟩)
      (F := seekRes p slots dd cd b w₀ F)
      (B := fun v => ∃ val, v = .ret val)
      (F' := fun v r => ∃ val n w, v = .ret val ∧
        SeekOut o₀ (OS.Linux.signed64 off.toNat) wh.toNat w₀ n val w ∧
          seekRes p slots dd (unlockCell dd (seekLocked e (cd.counters (.referenceCount dd)))
          (seekCell cd e n)) b w F r)
      (ltripleO_lseek_operate hC hsrc hE hw hN hwh hatom hoff hce _)
      (fun v ⟨val, hv⟩ => by subst hv; rfl)).conseq
      (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
      (fun _ _ _ _ _ ⟨⟨_, hK⟩, val, n, w, hv, hO, hr⟩ => Or.inl ⟨val, hv, hK, n, w, hO, hr⟩)
      (fun _ _ _ _ h => h)
  · intro as val
    refine (LTriple.exists (A := Option Nat × BitVec 32) (P := fun nw _ s _ r =>
        (PosixKept s₀ s ∧ SeekOut o₀ (OS.Linux.signed64 off.toNat) wh.toNat w₀ nw.1 val nw.2) ∧
        seekRes p slots dd (unlockCell dd (seekLocked e (cd.counters (.referenceCount dd)))
          (seekCell cd e nw.1)) b nw.2 F r) fun nw => ?_).pre
      (fun _ _ _ _ ⟨hK, n, w, hO, hr⟩ => ⟨(n, w), ⟨hK, hO⟩, hr⟩)
    exact (ltripleO_of_run
      (fun s => PosixKept s₀ s ∧ SeekOut o₀ (OS.Linux.signed64 off.toNat) wh.toNat w₀ nw.1 val nw.2)
      (fun v s => v = val ∧ PosixKept s₀ s ∧
        SeekOut o₀ (OS.Linux.signed64 off.toNat) wh.toNat w₀ nw.1 val nw.2)
      (fun o s hs => ⟨val, s, run_builtinResult hC.result, rfl, rfl, rfl, hs⟩) _ _ _).post
      (fun v _ _ _ _ ⟨⟨hv, hK, hO⟩, hr⟩ => ⟨hK, val, nw.1, nw.2, by rw [hv], hO, hr⟩)


/-- **`lseek` on a regular file with one reference, called** (`ltripleO_call_lseek_offset`): the
position test takes no lock, so the cell holds exactly the new offset after (`seekCell`). -/
theorem ltripleO_call_lseek_file {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {off : BitVec 64} {wh : BitVec 32} {tys : List Ty} {site : FnAttrs}
    {s₀ : St} (hC : PosixCall m d dc .lseek (seekArgs fd off wh) tys site s₀)
    (hsrc : cfg.osSource = .oracle) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (seekArgs fd off wh) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀) b = true)
    (hwh : wh.toNat ≤ OS.Linux.X86_64.Seek.SEEK_END)
    {p : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description} {o₀ y : Nat}
    (hslot : slots.getD fd.toNat .free = .open dd fl)
    (htgt : e.target = .file y) (hoff : e.offset = some o₀) {cd : OS.Contents PosixExt}
    (hce : cd.object = .description e) (hrc : cd.counters (.referenceCount dd) = 1) (F : OProp)
    (w₀ : BitVec 32) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, seekArgs fd off wh, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (fdTable p slots ∗ osPt (.description dd) Perm.full cd ∗
        (ownErrno b w₀).inl ∗ F) r)
      (fun v _ s _ r => PosixKept s₀ s ∧ ∃ (val : Val) (n : Option Nat) (w : BitVec 32),
        v = .ret val ∧ SeekOut o₀ off.toInt wh.toNat w₀ n val w ∧
        (fdTable p slots ∗ osPt (.description dd) Perm.full (seekCell cd e n) ∗
          (ownErrno b w).inl ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hlk : seekLocked e (cd.counters (.referenceCount dd)) = false := by
    simp [seekLocked, htgt, hrc]
  exact (ltripleO_call_lseek_offset hC hsrc hE hw hN hwh hslot (by rw [htgt]; rfl) hoff hce F
    w₀).post fun _ _ _ _ _ ⟨hK, val, n, w, hv, hO, hr⟩ =>
      ⟨hK, val, n, w, hv, hO, by rwa [hlk] at hr⟩

/-- **`lseek`'s operation on a description without an offset**, from the frame that keeps it:
`-1` returned and `errno` set to `EINVAL` or `ESPIPE` (`seekErr`); only `errno` changes. -/
theorem ltripleO_lseek_stream_second {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {off : BitVec 64} {wh : BitVec 32} {tys : List Ty} {site : FnAttrs}
    {s₀ : St} (hC : PosixCall m d dc .lseek (seekArgs fd off wh) tys site s₀)
    (hsrc : cfg.osSource = .oracle) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (seekArgs fd off wh) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀) b = true)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {e : OS.Description}
    (hoff : e.offset = none) {cd : OS.Contents PosixExt} (hce : cd.object = .description e)
    {w₀ : BitVec 32} {F : OProp} :
    LTriple stOsL (Libc.exec cfg m (.posix .lseek)
        (seekNext d dc fd off wh tys site (.operate dd false false (seekOp off wh))) dc
        (seekArgs fd off wh))
      (fun _ s _ r => s = pushEnv (seekNext d dc fd off wh tys site
          (.operate dd false false (seekOp off wh))) s₀ ∧
        (fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F) r)
      (fun v _ s _ r => ((∃ val, v = .ret val) ∧ PosixKept (pushEnv (seekNext d dc fd off wh tys
          site (.operate dd false false (seekOp off wh))) s₀) s) ∧
        v = .ret (.int 64 (.val (BitVec.ofInt 64 (-1)))) ∧
        (fdTable p slots ∗ osPt (.description dd) qd cd ∗
          (ownErrno b (BitVec.ofNat 32 (seekErr wh.toNat))).inl ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hac : ∀ X Y Z W : OProp, (X ∗ Y ∗ Z ∗ W) = ((X ∗ Y ∗ W) ∗ Z) :=
    fun _ _ _ _ => by ac_rfl
  refine LTriple.of_own (φ := fun s => s.os.descriptionAt dd = some e)
    (fun _ _ _ _ h => (write_facts hce (own_mono (sep_mono fun _ hr => hr.2) h)).2.2.1) ?_
  refine (LTriple.pure_pre (φ := (pushEnv (seekNext d dc fd off wh tys site
      (.operate dd false false (seekOp off wh))) s₀).os.descriptionAt dd = some e)
    (P := fun _ s _ r => s = pushEnv (seekNext d dc fd off wh tys site
      (.operate dd false false (seekOp off wh))) s₀ ∧
      (fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F) r)
    fun hdesc => ?_).pre fun _ _ _ _ h => ⟨h.2.1 ▸ h.1, h.2⟩
  show LTriple stOsL (Sys.resume cfg (.descriptor (.operate dd false false (seekOp off wh))) >>=
    fun r => Sys.posixFinish .lseek (seekNext d dc fd off wh tys site
      (.operate dd false false (seekOp off wh))) dc r) _ _ _ _
  refine LTriple.of_run_eq (y := pure (.done (.error ⟨seekErr wh.toNat⟩)) >>= fun r =>
      Sys.posixFinish .lseek (seekNext d dc fd off wh tys site
        (.operate dd false false (seekOp off wh))) dc r)
    (fun o s hs => by
      subst hs
      rw [SemM.run_bind, SemM.run_bind, run_resume_lseek_stream rfl hC.main hsrc hdesc hoff]
      try rfl) ?_
  simp only [pure_bind]
  refine ((ltripleO_finish_error .lseek _ dc ⟨seekErr wh.toNat⟩
    (pushEnv (seekNext d dc fd off wh tys site (.operate dd false false (seekOp off wh))) s₀)
    (hE.congr rfl rfl) hw hN w₀ (fdTable p slots ∗ osPt (.description dd) qd cd ∗ F)).pre
      fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, ?_⟩).post fun _ _ s _ rr ⟨⟨hv, hM, hg⟩, hr⟩ => ?_
  · obtain ⟨hMa, hMd, hMo⟩ := hM.kept
    refine ⟨⟨⟨_, hv⟩, hMa, hMd, hg, by rw [hMo]; exact hC.started⟩, by rw [hv]; rfl, ?_⟩
    rw [hac]
    exact hr
  · rw [hac] at hr
    exact hr

/-- **`lseek` on a description without an offset, called** (`Sys.execPosix`, two steps of the
call's frame): for a declaration that is the POSIX entry `lseek` (`PosixCall`), on descriptor `fd`
whose slot in the table names description `dd`, without a position lock and without an offset (an
outside stream or a pipe's end), held by its cell `cd` at any fraction, from any origin `wh`, and
`errno ↦ w₀` with the right to store it (`ErrnoAt`, `hw`, `hN`): the call returns `-1` and `errno`
holds `EINVAL` for an origin past `SEEK_HOLE`, `ESPIPE` otherwise (`seekErr`); the table and the
cell unchanged, the caller's activations, addresses and global part kept (`PosixKept`); any frame
`F` passes; no error. -/
theorem ltripleO_call_lseek_stream {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {off : BitVec 64} {wh : BitVec 32} {tys : List Ty} {site : FnAttrs}
    {s₀ : St} (hC : PosixCall m d dc .lseek (seekArgs fd off wh) tys site s₀)
    (hsrc : cfg.osSource = .oracle) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (seekArgs fd off wh) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (seekArgs fd off wh) tys site) s₀) b = true)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description}
    (hslot : slots.getD fd.toNat .free = .open dd fl)
    (hatom : OS.Linux.Descriptor.atomicPosition e.target = false) (hoff : e.offset = none)
    {cd : OS.Contents PosixExt} (hce : cd.object = .description e) (F : OProp)
    (w₀ : BitVec 32) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, seekArgs fd off wh, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (fdTable p slots ∗ osPt (.description dd) qd cd ∗
        (ownErrno b w₀).inl ∗ F) r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofInt 64 (-1)))) ∧ PosixKept s₀ s) ∧
        (fdTable p slots ∗ osPt (.description dd) qd cd ∗
          (ownErrno b (BitVec.ofNat 32 (seekErr wh.toNat))).inl ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hph : ∀ o : OS.State PosixExt, o.descriptionAt dd = some e →
      OS.Linux.Descriptor.found OS.Linux.DescriptorCall.operation o dd false (seekOp off wh) =
        .operate dd false false (seekOp off wh) := fun o h => by
    simp [OS.Linux.Descriptor.found, h, hatom]
  refine ltripleO_call_posix hC.decl hC.builtin hC.replaces
    (A := fun as _ s _ r => (as = seekArgs fd off wh ∧ s = s₀) ∧
      (fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F) r)
    (B := fun _ _ _ _ _ _ => False)
    (N := fun c _ s _ r => (c = .descriptor (.operate dd false false (seekOp off wh)) ∧
      s = s₀) ∧ (fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F) r)
    ?_ ?_ ?_ (fun _ _ => LTriple.of_false fun _ _ _ _ h => h) ?_
  · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = seekArgs fd off wh ∧ s = s₀)
      (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
        hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
  · intro as o s h r ⟨⟨_, hs⟩, _⟩
    rw [hs]; exact hC.pending
  · intro as
    by_cases has : ¬(as = seekArgs fd off wh)
    · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
    obtain rfl : as = seekArgs fd off wh := Classical.byContradiction has
    exact (ltripleO_withLimits_of (fun a b => b = a) _ _ Libc.Res.endsRun s₀
      (fun s hs => by subst hs; cases s₀; rfl)
      (F := fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F)
      (B := fun v => v = .next (.descriptor (.operate dd false false (seekOp off wh))))
      (F' := fun _ => fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F)
      (ltripleO_lseek_first hC hsrc hslot hce hph) (fun v hv => by subst hv; rfl)).conseq
      (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
      (fun _ _ _ _ _ h => Or.inr (Or.inl ⟨_, h.1.1, ⟨rfl, h.1.2⟩, h.2⟩)) (fun _ _ _ _ h => h)
  intro c
  by_cases hc : ¬(c = .descriptor (.operate dd false false (seekOp off wh)))
  · exact LTriple.of_false fun _ _ _ _ h => hc h.1.1
  obtain rfl : c = .descriptor (.operate dd false false (seekOp off wh)) :=
    Classical.byContradiction hc
  refine (ltripleO_frame_posix
    (e := seekNext d dc fd off wh tys site (.operate dd false false (seekOp off wh))) rfl rfl
    hC.decl hC.builtin hC.replaces
    (P := fun _ s _ r => s = s₀ ∧
      (fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F) r)
    (A := fun as _ s _ r => (as = seekArgs fd off wh ∧ s = s₀) ∧
      (fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F) r)
    (B := fun _ val _ s _ r => (val = .int 64 (.val (BitVec.ofInt 64 (-1))) ∧ PosixKept s₀ s) ∧
      (fdTable p slots ∗ osPt (.description dd) qd cd ∗
        (ownErrno b (BitVec.ofNat 32 (seekErr wh.toNat))).inl ∗ F) r)
    (N := fun _ _ _ _ _ => False) ?_ ?_ ?_ ?_
    (fun _ => LTriple.of_false fun _ _ _ _ h => h)).pre (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
  · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = seekArgs fd off wh ∧ s = s₀)
      (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
        hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
  · intro as o s h r ⟨⟨_, hs⟩, _⟩
    rw [hs]; exact hC.pending
  · intro as
    by_cases has : ¬(as = seekArgs fd off wh)
    · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
    obtain rfl : as = seekArgs fd off wh := Classical.byContradiction has
    exact (ltripleO_withLimits_of PosixKept _ _ Libc.Res.endsRun s₀
      (fun s ⟨ha, had, hg, hs⟩ => ⟨by show s.acts.tail = s₀.acts; rw [ha]; rfl, had, hg, hs⟩)
      (F := fdTable p slots ∗ osPt (.description dd) qd cd ∗ (ownErrno b w₀).inl ∗ F)
      (B := fun v => ∃ val, v = .ret val)
      (F' := fun v r => v = .ret (.int 64 (.val (BitVec.ofInt 64 (-1)))) ∧
        (fdTable p slots ∗ osPt (.description dd) qd cd ∗
          (ownErrno b (BitVec.ofNat 32 (seekErr wh.toNat))).inl ∗ F) r)
      (ltripleO_lseek_stream_second hC hsrc hE hw hN hoff hce)
      (fun v ⟨val, hv⟩ => by subst hv; rfl)).conseq
      (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
      (fun _ _ _ _ _ ⟨⟨_, hK⟩, hv, hr⟩ => Or.inl ⟨_, hv, ⟨rfl, hK⟩, hr⟩)
      (fun _ _ _ _ h => h)
  · intro as val
    exact (ltripleO_of_run
      (fun s => val = .int 64 (.val (BitVec.ofInt 64 (-1))) ∧ PosixKept s₀ s)
      (fun v s => v = val ∧ val = .int 64 (.val (BitVec.ofInt 64 (-1))) ∧ PosixKept s₀ s)
      (fun o s hs => ⟨val, s, run_builtinResult hC.result, rfl, rfl, rfl, hs⟩) _ _ _).post
      (fun v _ _ _ _ ⟨⟨hv, hval, hK⟩, hr⟩ => ⟨⟨by rw [hv, hval], hK⟩, hr⟩)

end Contract

end LLVM2Lean.IR.Own
