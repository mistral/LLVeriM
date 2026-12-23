import Equiv.Whole.ArgvStrAvoidInst
import Equiv.Whole.ArgvStrAvoidResume
import Equiv.Whole.MemF6InitF6NullCEval
import Equiv.Whole.UBFreeOracleIndepABeginCall
import Equiv.Sim.InstrF6Mem

/-!
# The L-side half of the `argv` lock: the load

`loadCase : LoadCase` (as stated in `ArgvStrAvoid`, no restatement): `fnStep` at a `load`
(`IR/Sem/Step.lean`, the generic arm; `Inst.exec`'s `load`).

* `CorrP`'s `InstRel.load` makes the load plain (not volatile, no metadata, not atomic,
  address space `{}`). Its address operand is `OpdOff` (`opdOff_head`,
  `ArgvStrAvoidInst`).
* **The address (F3).** A register address is `AccOffP` by `StrAcc.inst` (AvCtx's reached
  `StrLockV`), that is, a pointer with provenance off the `argv` blocks or poison (`PtrOff`). A
  constant is `ValOff` with no `noprov` leaf (`constEval_noprov`), so it is `PtrOff` too
  (`keeps_opdEval_ptrOff`). A `noprov` address is therefore never read, so the block table, which
  holds `sb`'s size, is not consulted by `resolveR` (`keeps_resolveR_off`).
* **The bytes read (F2).** The address's block is not `sb + 1`, and F2 puts every byte outside
  `sb + 1` off the `argv` blocks (`BytesOffBut`). `maskUnread` keeps that
  (`bytesOffBut_maskUnread`), and `IR.decode` of bytes off `A` is off `A` (`valOff_decode`), so
  the loaded value is (`valOff_loadUB`, `valOff_loadViaUB`). The value metadata is `{}`, so
  `apply` is `applyPoison` (`apply_empty_eq`, `rets_applyPoison_off`).
* The run keeps the address table and the memory (`keeps_load_off`), so F2 and `notEscaped` carry
  over, and the new register is the loaded value (F1). F6, F7 and the bound come from
  `ArgvStrAvoidKeep`.

**Rule 6.** `loadCase` is a `StepAt` instance whose reached instance is
`strAvAt_reach`. The examples at the end check the
load's two facts on concrete bytes: the eight fragments of a pointer into `sb` decode to a value
that is not `ValOff` (the mutation `F2` excludes, `decode_argv_not_off`), and those of a pointer
off the `argv` blocks to one that is (`decode_off_example`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-! ## The bytes a load reads -/

theorem byteOff_resolveByte {A : List BlockId} (fx : BlockId → Option Fixed) {b : Byte}
    (h : ByteOff A b) : ByteOff A (Fixed.resolveByte fx b) := by
  cases b with
  | frag p i as =>
    simp only [Fixed.resolveByte]
    split
    · simp [ByteOff, Byte.poison]
    · split <;> simp [ByteOff, Byte.poison]
  | _ => exact h

theorem byteOff_resolveMask {A : List BlockId} {r : Byte → Byte}
    (hr : ∀ b, ByteOff A b → ByteOff A (r b)) :
    ∀ (ks : List Bool) (bs : List Byte), (∀ b ∈ bs, ByteOff A b) →
      ∀ b ∈ resolveMask r ks bs, ByteOff A b
  | k :: ks, b :: bs, h => by
    intro x hx
    simp only [resolveMask, List.mem_cons] at hx
    rcases hx with rfl | hx
    · split
      · exact hr b (h b (List.mem_cons_self ..))
      · exact h b (List.mem_cons_self ..)
    · exact byteOff_resolveMask hr ks bs (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx
  | [], bs, h => by simpa using h
  | _ :: _, [], h => by simp [resolveMask]

theorem byteOff_loadBytes {A : List BlockId} (mm : Mem) (t : Ty) {bs : List Byte}
    (h : ∀ b ∈ bs, ByteOff A b) : ∀ b ∈ mm.loadBytes t bs, ByteOff A b := by
  have hr : ∀ b, ByteOff A b → ByteOff A (mm.resolveByte b) := fun b hb =>
    byteOff_resolveByte _ hb
  unfold Mem.loadBytes loadBytesBy
  split
  · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb; exact hr c (h c hc)
  · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb; exact hr c (h c hc)
  all_goals first
    | exact byteOff_resolveMask hr _ _ h
    | exact h
    | split
      · exact h
      · intro b hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        split
        · simp [ByteOff, Byte.poison]
        · exact hr c (h c hc)

theorem byteOff_take_drop {A : List BlockId} {bs : List Byte} (h : ∀ b ∈ bs, ByteOff A b)
    (j k : Nat) : ∀ b ∈ (bs.drop j).take k, ByteOff A b :=
  fun b hb => h b (List.mem_of_mem_drop (List.mem_of_mem_take hb))

theorem pptrOff_decode {A : List BlockId} {bs : List Byte} (h : ∀ b ∈ bs, ByteOff A b)
    (as : AddrSpace) : PPtrOff A (PPtr.decode bs as) := by
  unfold PPtr.decode
  split
  · rename_i p i as' rest
    split
    · exact h (.frag p i as') (List.mem_cons_self ..)
    · trivial
  · split
    · intro q hq; cases hq
    · trivial

mutual
/-- **A value decoded from bytes off `A` is off `A`**. -/
theorem valOff_decode {A : List BlockId} : ∀ (t : Ty) (bs : List Byte), (∀ b ∈ bs, ByteOff A b) →
    ValOff A (IR.decode t bs)
  | .void, _, _ => by simp only [IR.decode]; exact .unit
  | .int w, _, _ => by simp only [IR.decode]; exact .int _ _
  | .fp f, _, _ => by simp only [IR.decode]; exact .int _ _
  | .ptr as, bs, h => by simp only [IR.decode]; exact .ptr _ (pptrOff_decode h as)
  | .byte w, bs, h => by
    simp only [IR.decode]
    refine .byte _ ?_
    simp only [Bytes.fit]
    exact byteOff_append (fun b hb => h b (List.mem_of_mem_take hb)) (byteOff_poisons _)
  | .vec n t, bs, h => by
    have hc : ∀ v ∈ (Bytes.chunks t.storeSize n bs).map (IR.decode t), ValOff A v := by
      intro v hv
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
      obtain ⟨j, -, rfl⟩ := Equiv.Sim.InstrF6LoadNoprov.mem_chunks _ _ _ _ hc
      exact valOff_decode t _ (byteOff_take_drop h _ _)
    simp only [IR.decode]
    split
    · exact .vec _ hc
    · split
      · split
        · refine .vec _ fun v hv => ?_
          obtain ⟨x, rfl⟩ := UBFreeOracleIndepB.unpackLanes_int _ _ _ _ v hv
          exact .int _ _
        · refine .vec _ fun v hv => ?_
          rw [(List.mem_replicate.1 hv).2]; exact .int _ _
      · exact .vec _ hc
  | .arr n t, bs, h => by
    simp only [IR.decode]
    refine .agg _ fun v hv => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
    obtain ⟨j, -, rfl⟩ := Equiv.Sim.InstrF6LoadNoprov.mem_chunks _ _ _ _ hc
    exact valOff_decode t _ fun b hb =>
      byteOff_take_drop h _ _ b (List.mem_of_mem_take hb)
  | .struct pk fs, bs, h => by
    simp only [IR.decode]
    exact .agg _ (valOff_decodeFields pk fs bs 0 h)
theorem valOff_decodeFields {A : List BlockId} (pk : Bool) : ∀ (ts : List Ty) (bs : List Byte)
    (off : Nat), (∀ b ∈ bs, ByteOff A b) → ∀ v ∈ IR.decodeFields pk ts bs off, ValOff A v
  | [], _, _, _ => by simp [IR.decodeFields]
  | t :: ts, bs, off, h => by
    intro v hv
    simp only [IR.decodeFields, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact valOff_decode t _ (byteOff_take_drop h _ _)
    · exact valOff_decodeFields pk ts _ _
        (fun b hb => h b (List.mem_of_mem_drop (List.mem_of_mem_drop hb))) v hv
end


/-- Bytes off `A` outside one block `b0`. -/
def BytesOffBut (A : List BlockId) (b0 : BlockId) (mm : Mem) : Prop :=
  ∀ b o, b ≠ b0 → ByteOff A (mm.byteAt b o)

theorem bytesOffBut_maskUnread {A : List BlockId} {b0 : BlockId} {mm : Mem}
    (h : BytesOffBut A b0 mm) (p : PPtr) (ur : List Nat) :
    BytesOffBut A b0 (mm.maskUnread p ur) := by
  unfold Mem.maskUnread
  split
  · exact h
  · split
    · refine UBFreeOracleIndepB.foldl_inv (BytesOffBut A b0) _ ?_ _ _ h
      intro m y hm b o hb
      rw [Mem.byteAt_writeBytes]
      split
      · simp [ByteOff, Byte.poison]
      · exact hm b o hb
    · exact h

theorem byteOff_bytesOf {A : List BlockId} {b0 : BlockId} {mm : Mem} (h : BytesOffBut A b0 mm)
    (k : BlockMeta) {q : Ptr} (hq : q.blk ≠ b0) (n : Nat) :
    ∀ b ∈ mm.bytesOf k q n, ByteOff A b := by
  unfold Mem.bytesOf
  split
  · exact byteOff_poisons _
  · intro b hb
    simp only [Mem.readBytes, List.mem_map] at hb
    obtain ⟨i, -, rfl⟩ := hb
    exact h _ _ hq

/-- **A load from a block other than `b0`, of a memory whose bytes are off `A` outside `b0`**,
returns a value off `A`. -/
theorem valOff_loadUB {A : List BlockId} {b0 : BlockId} {mm : Mem} (h : BytesOffBut A b0 mm)
    {q : Ptr} (hq : q.blk ≠ b0) {bar : List (Nat × Nat)} {t : Ty} {a : Nat} {v : Val}
    (hl : mm.loadUB bar t (.val q) a = .ok v) : ValOff A v := by
  simp only [Mem.loadUB, Mem.deref, bind, Except.bind, pure, Except.pure] at hl
  repeat' (split at hl <;> try (first | cases hl | skip))
  all_goals first
    | exact valOff_decode t _ (byteOff_loadBytes _ t (byteOff_bytesOf h _ hq _))
    | (cases hl; exact valOff_decode t _ (byteOff_loadBytes _ t (byteOff_bytesOf h _ hq _)))
    | (simp only [throw, throwThe, MonadExceptOf.throw] at *; done)


/-! ## The load's run -/

/-- **An address value the load may use**: a pointer is one with provenance off the `argv`
blocks, or poison (F3's `AccOffP` at a pointer). -/
def PtrOff (sb : BlockId) (v : Val) : Prop :=
  ∀ p, v = .ptr p → (∃ r : Ptr, p = .val r ∧ r.blk ∉ argvBlks sb) ∨ p = .poison

theorem ptrOff_of_accOffP {sb : BlockId} {v : Val} (h : AccOffP sb v) : PtrOff sb v := by
  intro p hp
  subst hp
  rcases h with ⟨r, hr, hb⟩ | h
  · cases hr; exact .inl ⟨r, rfl, hb⟩
  · cases h; exact .inr rfl

theorem ptrOff_of_valOff {sb : BlockId} {v : Val} (h : ValOff (argvBlks sb) v)
    (hn : RelF3.valNoprov v = false) : PtrOff sb v := by
  intro p hp
  subst hp
  cases h with
  | ptr p hp =>
    cases p with
    | val r => exact .inl ⟨r, rfl, hp⟩
    | noprov a r s st => simp [RelF3.valNoprov] at hn
    | poison => exact .inr rfl

theorem apply_empty_eq [Who] (v : Val) : (ValMd.apply {} v : M Val) = ValMd.applyPoison {} v := by
  unfold ValMd.apply ValMd.applyPoison
  simp only [Val.noFPClass_none]
  cases v <;> simp

section
variable [Who] {sb : BlockId}
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM

omit [Who] in
theorem keeps_asPtr_ptrOff {a : Addrs} {mm : Mem} {v : Val} (h : PtrOff sb v) :
    Keeps a mm (fun p => (∃ r : Ptr, p = .val r ∧ r.blk ∉ argvBlks sb) ∨ p = .poison)
      (v.asPtr : M PPtr) := by
  cases v with
  | ptr p => exact Keeps.pure' (h p rfl)
  | _ => exact Keeps.throw' _

omit [Who] in
theorem keeps_resolveR_off {a : Addrs} {mm : Mem} {p : PPtr}
    (h : (∃ r : Ptr, p = .val r ∧ r.blk ∉ argvBlks sb) ∨ p = .poison) (n al : Nat) :
    Keeps a mm (fun r => r.1 = p) (p.resolveR n al : M (PPtr × Nat)) := by
  rcases h with ⟨r, rfl, -⟩ | rfl
  · exact Keeps.pure' rfl
  · exact Keeps.pure' rfl

omit [Who] in
/-- **The load's memory read** at an address off the `argv` blocks, or poison, of a memory whose
bytes are off them outside `sb + 1`, gives a value off them. -/
theorem valOff_loadViaUB {mm : Mem} (hm : BytesOffBut (argvBlks sb) (sb + 1) mm) {p : PPtr}
    (hp : (∃ r : Ptr, p = .val r ∧ r.blk ∉ argvBlks sb) ∨ p = .poison) (ur : List Nat)
    (bar : List (Nat × Nat)) (t : Ty) (al : Nat) {v : Val}
    (hl : (mm.maskUnread p ur).loadViaUB bar {} t p al = .ok v) : ValOff (argvBlks sb) v := by
  rw [Mem.loadViaUB_zero] at hl
  rcases hp with ⟨r, rfl, hr⟩ | rfl
  · refine valOff_loadUB (bytesOffBut_maskUnread hm _ ur) (fun he => hr ?_) hl
    simp [argvBlks, he]
  · simp [Mem.loadUB, Mem.deref, bind, Except.bind] at hl

/-- **The load arm's run** with an address operand whose values are `PtrOff`: the table and the
memory are kept, and the loaded value is off the `argv` blocks. -/
theorem keeps_load_off (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) {a : Addrs} {mm : Mem}
    (hm : BytesOffBut (argvBlks sb) (sb + 1) mm) (ρ : Env) (t : Ty) (p : Opd) (al : Nat)
    (hp : Keeps a mm (PtrOff sb) (p.eval ρ : M Val)) :
    Keeps a mm (ValOff (argvBlks sb)) (do
        let (ur, pz) ← checkInstEffect ρ (.load t p al false {} none {})
        let v ← (Inst.load t p al false {} none {}).exec ρ ur cfg.fp
          ((Inst.load t p al false {} none {}).i2pSlice fn l) m.target
        checkCasWrite ρ (.load t p al false {} none {}) v
        poisonInits pz
        nosyncLate m (.load t p al false {} none {})
        pure v : M Val) := by
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
      bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
  have hR : ∀ q n al, Keeps a mm (fun _ => True) (PPtr.resolveR q n al : M (PPtr × Nat)) :=
    fun q n al => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_resolveR q n al false)
      (mkeeps_resolveR q n al false)
  refine Keeps.get_bind' fun s _ _ => ?_
  refine Keeps.bind' (Q := fun _ => True) ?_ fun x _ => ?_
  · split
    · exact Keeps.pure' trivial
    · exact Keeps.bind' hp fun v hv => Keeps.bind' (keeps_asPtr_ptrOff hv) fun q _ =>
        Keeps.bind' (hR _ _ _) fun r _ =>
          Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_checkRead _ _) (mkeeps_checkRead _ _)
  · refine Keeps.bind' hp fun v hv => Keeps.bind' (keeps_asPtr_ptrOff hv) fun q hq =>
        Keeps.bind' (keeps_resolveR_off hq _ _) fun r hr => ?_
    have hL : ∀ bar, Keeps a mm (ValOff (argvBlks sb)) (do
        let v ← memRead fun mm => (mm.maskUnread r.fst x.fst).loadViaUB bar { } t r.fst r.snd
        ({ } : ValMd).apply v : M Val) := fun bar =>
      Keeps.bind' (Keeps.memRead' _ fun v hv => by
          rw [hr] at hv; exact valOff_loadViaUB hm hq _ _ _ _ hv) fun v hv => by
        rw [apply_empty_eq]
        exact Keeps.mono (UBFreeOracleIndepABeginCall.keeps_and_rets
          (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_mdApplyPoison _ _)
            (UBFreeOracleIndepAReachResume.mfix_applyPoison v))
          (rets_applyPoison_off _ v)) fun w hw => hw.2 hv
    refine Keeps.bind' (Q := ValOff (argvBlks sb)) ?_ fun v hv => ?_
    · split
      · exact Keeps.get_bind' fun _ _ _ => hL _
      · exact hL _
    · exact Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_poisonInits _)
        (mkeeps_poisonInits _)) fun _ _ => Keeps.pure' hv

/-- **The load's address operand** keeps the state, and its values are `PtrOff`: a constant is off
the `argv` blocks with no `noprov` leaf (`constEval_noprov`), and a register's value is `PtrOff` by
`hl` (F3 at the load, `ptrOff_of_accOffP`). -/
theorem keeps_opdEval_ptrOff {a : Addrs} {mm : Mem} (h1 : 1 ≤ sb) (ha : StrAddrs sb a) {ρ : Env}
    {op : Opd} (h : OpdOff sb ρ op)
    (hl : ∀ lvl v, op = .loc lvl → ρ[lvl]? = some v → PtrOff sb v) :
    Keeps a mm (PtrOff sb) (Opd.eval ρ op : M Val) := by
  cases op with
  | loc lvl =>
    cases hv : ρ[lvl]? with
    | none => simp only [Opd.eval, hv]; exact Keeps.throw' _
    | some v => rw [Opd.eval_loc hv]; exact Keeps.pure' (hl lvl v rfl hv)
  | const c =>
    obtain ⟨m, dt, e, hc⟩ := h
    have k := UBFreeOracleIndepABeginCall.keeps_and_rets
      (keeps_opdEval_off (mm := mm) h1 ha (ρ := ρ) (op := .const c) ⟨m, dt, e, hc⟩)
      (by rw [Opd.eval_const]; exact MemF6InitF6NullCEval.constEval_noprov hc)
    exact Keeps.mono k fun v hv => ptrOff_of_valOff hv.1 hv.2

end

/-! ## The case -/

open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM

/-- **`LoadCase`** (proved). -/
theorem loadCase : LoadCase := by
  intro m f o sb hc x hx hI ⟨fr, st, hx1, t0, p0, al0, vol0, md0, atm0, sp0, hhd⟩ l x' hm
  letI : Who := Who.main
  have hadd := strAddrs_step hc hm hI.addrs
  have hstk := strStack_step hm hI.bound hI.stack
  have hsz := size_step hm
  have h1sb := sb_pos_av hc
  have hacc := ((hc.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2 x hx).1).acc
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h hsz hadd hstk hacc ⊢
  subst hx1
  obtain ⟨y, h1, h2⟩ := run_map_ok h
  simp only [sem] at h1
  unfold fnStep at h1
  obtain ⟨_, fn, s1', _, h1a, hr1⟩ := run_bind_ok_inv h1
  obtain ⟨hfe, e1⟩ := UBFreeOracleIndepAFnStep.func?_run h1a
  obtain ⟨_, b, s2, l2, h2a, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, e2⟩ := UBFreeOracleIndepAFnStep.block?_run h2a
  rw [e2, e1] at hr2
  have hi : b.insts[fr.pc]? = some (.load t0 p0 al0 vol0 md0 atm0 sp0) := by
    simpa [headInst, hfe, hb] using hhd
  have hfrm : CallFrame.fn fr ∈ cfgFrames (MState.exec (CallFrame.fn fr) st) :=
    List.mem_cons_self ..
  obtain ⟨⟨sc, id, ins, md, hIR⟩, -, -⟩ := instRel_of hc hfe hb hi
  cases hIR with
  | op h => nomatch h
  | load _ _ _ _ _ =>
  have hpo : OpdOff sb fr.env p0 :=
    opdOff_head hc hI.regs hfrm hfe hb hi (fun _ h => nomatch h)
      (fun _ _ _ _ _ h => nomatch h) (p0, .ptr ({} : AccSpace).via) (by simp [Inst.opdTys])
  rw [hi] at hr2
  simp only at hr2
  have hpk : Keeps s.addrs s.mem (PtrOff sb) (p0.eval fr.env : M Val) :=
    keeps_opdEval_ptrOff h1sb hI.addrs hpo fun lvl v hl hv => by
      subst hl
      exact ptrOff_of_accOffP (hacc.inst fr st _ rfl hhd (.loc lvl) (by simp [accOpds]) v
        ⟨[], s, by rw [Opd.eval_loc hv]; rfl⟩)
  have hmo : BytesOffBut (argvBlks sb) (sb + 1) s.mem := hI.mem.frag
  have hr3 : ((do
      let (ur, pz) ← checkInstEffect fr.env (.load t0 p0 al0 false {} none {})
      let w ← (Inst.load t0 p0 al0 false {} none {}).exec fr.env ur ({} : SemCfg).fp
        ((Inst.load t0 p0 al0 false {} none {}).i2pSlice fn fr.blk) m.target
      checkCasWrite fr.env (.load t0 p0 al0 false {} none {}) w
      poisonInits pz
      nosyncLate m (.load t0 p0 al0 false {} none {})
      pure w : M Val) >>= fun w =>
        (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push w })) : M StepRes)).run o s
      = .ret l2 (.ok y, s') := by
    simpa only [bind_assoc, pure_bind] using hr2
  obtain ⟨_, w, s3, _, h3, h4⟩ := run_bind_ok_inv hr3
  rw [SemM.run_pure] at h4
  cases h4
  simp only [FVM.execK_inl, Sum.inl.injEq] at h2
  subst h2
  obtain ⟨-, hk3, hw⟩ := keeps_load_off {} m fn fr.blk hmo fr.env t0 p0 al0 hpk
    o s _ _ _ rfl rfl h3
  have hwo := hw w rfl
  have hB : sb + 1 < s.mem.blocks.size := hI.bound
  refine ⟨Nat.lt_of_lt_of_le hB hsz, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hadd, hstk⟩
  · intro fr0 hfr0 k u hu'
    simp only [cfgFrames, List.mem_cons] at hfr0
    rcases hfr0 with h0 | h0
    · cases h0
      simp only at hu'
      rw [Array.getElem?_push] at hu'
      split at hu'
      · cases hu'; exact .inl hwo
      · exact hI.regs.env fr hfrm k u hu'
    · exact hI.regs.env fr0 (List.mem_cons_of_mem _ h0) k u hu'
  · intro fr0 hfr0 u hu'
    simp only [cfgFrames, List.mem_cons] at hfr0
    rcases hfr0 with h0 | h0
    · cases h0; exact hI.regs.callArgs fr hfrm u hu'
    · exact hI.regs.callArgs fr0 (List.mem_cons_of_mem _ h0) u hu'
  · intro e he
    simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at he
    exact hI.regs.envArgs e (List.mem_cons_of_mem _ he)
  · intro c0 st0 h0; cases h0
  · intro r0 st0 h0; cases h0
  · intro b0 o0 hb0
    rw [hk3]; exact hI.mem.frag b0 o0 hb0
  · intro b0 hb0 k hk
    rw [hk3] at hk
    exact hI.mem.notEscaped b0 hb0 k hk


/-! ## Rule 6: the load's facts on concrete bytes -/

/-- A pointer off the `argv` blocks, read back from its eight fragments, is off them. -/
theorem decode_off_example :
    ValOff (argvBlks 5) (IR.decode (.ptr 0) ((⟨3, 0, []⟩ : Ptr).frags 0)) :=
  valOff_decode _ _ fun b hb => by
    simp only [Ptr.frags, List.mem_map] at hb
    obtain ⟨i, -, rfl⟩ := hb
    simp [ByteOff, argvBlks]

/-- **Mutation**: the eight fragments of a pointer into `sb` (the bytes F2 keeps out of every block
but `sb + 1`) decode to a pointer into `sb`, which is not `ValOff`: without F2, `loadCase`'s new
register would break F1. -/
theorem decode_argv_not_off :
    ¬ ValOff (argvBlks 5) (IR.decode (.ptr 0) ((⟨5, 0, []⟩ : Ptr).frags 0)) := by
  have e : IR.decode (.ptr 0) ((⟨5, 0, []⟩ : Ptr).frags 0) = .ptr (.val ⟨5, 0, []⟩) := by decide
  rw [e]
  intro h
  cases h with
  | ptr _ hp => exact hp (by simp [argvBlks])

end Equiv.Whole.ArgvStrEq
