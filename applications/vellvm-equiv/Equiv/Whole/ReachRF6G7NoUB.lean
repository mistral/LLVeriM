import Equiv.Whole.ReachRF6G7
import Equiv.Differences.E3AllOracleRest

/-!
# g7_roundtrip: LLVM2Lean's entry block is not UB

`ReachRF6G7.g7_rf6_reached` concludes the reached `R_F6R … true` at
the `%q = load ptr, ptr %s` position, or LLVM2Lean's run of `main`'s entry block ending in UB. This
file removes that UB disjunct at the level of the entry block. On g7_roundtrip's module (`g7M`),
started from any state that `initModule` reaches, LLVM2Lean's entry block (`fnBody … (0, #[])`)
does not end in UB (`g7_entry_noub`). Its eight instructions are `alloca i32`, `alloca ptr`,
`ptrtoint %a`, `inttoptr %x`, `store ptr %p, ptr %s`, `load ptr %s`, `ptrtoint %q`, `icmp eq`, and
then `br`.

- `g7_prefix`, the first five:
  - the `alloca` errors are not UB (`UBFreeF4AlignLUBFree.alloca_err_ne_ub`);
  - `ptrtoint` of a provenance pointer returns the address, or refuses with a non-UB error
    (`exec_ptrtoint`);
  - `inttoptr` always succeeds, with a pointer that has no provenance (`exec_inttoptr`);
  - the `store` succeeds: `%s`'s block is live, writable, 8 bytes and 8-aligned
    (`Mem.check_eq_ok_iff`), and it writes `%x`'s 8 data bytes.
- `g7_tail`, the rest:
  - the `load` decodes those bytes as `noprov %x` (`decode_noprov`, `loadU_g7`). The stored
    pointer's `inrange` root is not in its bytes, so this is read from the concrete bytes rather
    than from `Mem.load_store_same`, whose `resFree` side does not hold here;
  - `ptrtoint` gives `%x` back, `icmp eq` gives `1`, and the `br` jumps to block 2 (`%yes`).

- `g7_rf6_reached_noub`, the corollary: `g7_rf6_reached` without its UB disjunct. That disjunct is
  about `entryL4 … .run X`, which is `GlueF1.blockL`, the entry block's `blockStep` from
  `enterSt … s1` under `declFix g7M X`, and `g7_entry_noub` holds at every call oracle `X`. So it
  is a reached `R_F6R … true` at the `%q` load whose only premise is `hI` (`G7Facts`).

-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Whole.LdstReachedF6 (g7M g7P corrP_g7 inF6_g7 modF4_g7)
open Equiv.Whole.UBFreeF4AlignLUBFree (alloca_err_ne_ub blockStep_alloca1_err)

namespace Equiv.Whole.ReachRF6G7NoUB

section
variable [Who]
/-- **A cast that succeeds** steps the block to its rest, with the result pushed. -/
theorem cast_ok (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (c : CastOp) (fl : CastFlags) (t t' : Ty) (a : Opd)
    (o : Orc) (s s' : St) (v : Val)
    (h : (Inst.exec ρ (.cast c fl t t' a) [] cfg.fp ((Inst.cast c fl t t' a).i2pSlice fn lb) : M Val).run o s =
      .ret [] (.ok v, s')) :
    (blockStep (instsB cfg m call f fn lb tm ρ (.cast c fl t t' a :: rest))).run o s =
      (blockStep (instsB cfg m call f fn lb tm (ρ.push v) rest)).run o s' := by
  simp only [instsB, stepI, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
  exact LLVM2Lean.IR.run_bind_ret h
/-- **A cast that fails** (at every `i2p` slice) ends the block with that error. -/
theorem cast_ok_err (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (c : CastOp) (fl : CastFlags) (t t' : Ty) (a : Opd)
    (o : Orc) (s : St) (e : Outcome)
    (h : ∀ sl, (Inst.exec ρ (.cast c fl t t' a) [] cfg.fp sl : M Val).run o s = .ret [] (.error e, s)) :
    (blockStep (instsB cfg m call f fn lb tm ρ (.cast c fl t t' a :: rest))).run o s =
      .ret [] (.error e, s) := by
  simp only [instsB, stepI, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
  exact FVM.SemM.run_bind_error (h _)

open Equiv.Sim.InstrF4Mem (EvalsTo) in
/-- **`ptrtoint ptr to i64` of a provenance pointer**: the address (and `expose`), or a refusal
that is not UB (`castVal_ptrtoint_val_run`: unnamed, label, address capture barred). -/
theorem exec_ptrtoint (ρ : Env) (a : Opd) (fp : FpCfg) (o : Orc) (s : St) (q : Ptr)
    (he : EvalsTo ρ a o s (.ptr (.val q))) :
    (∀ sl, (Inst.exec ρ (.cast .ptrtoint {} .ptr (.int 64) a) [] fp sl : M Val).run o s =
      .ret [] (.ok (.int 64 ((PPtr.val q).toInt s.mem 64)), s.expose q)) ∨
    ∃ e, (∀ w, e ≠ .ub w) ∧ ∀ sl, (Inst.exec ρ (.cast .ptrtoint {} .ptr (.int 64) a) [] fp sl :
      M Val).run o s = .ret [] (.error e, s) := by
  simp only [LLVM2Lean.IR.Inst.exec]
  have := Equiv.Ops.PtrIntAgree.castVal_ptrtoint_val_run {} 64 q o s
  split at this
  · right; refine ⟨_, ?_, fun sl => by rw [he]; exact FVM.SemM.run_bind_error this⟩; intro w h; cases h
  split at this
  · right; refine ⟨_, ?_, fun sl => by rw [he]; exact FVM.SemM.run_bind_error this⟩; intro w h; cases h
  split at this
  · right; refine ⟨_, ?_, fun sl => by rw [he]; exact FVM.SemM.run_bind_error this⟩; intro w h; cases h
  left; intro sl; rw [he, FVM.SemM.run_bind_ok this, Equiv.Ops.provRes_int]; rfl

open Equiv.Sim.InstrF4Mem (EvalsTo) in
/-- **`inttoptr i64 to ptr`**: always `ok`, at the same state; on a defined integer, a pointer
without provenance at that address (`castVal_inttoptr_run`, `provRes_noprov_run`). -/
theorem exec_inttoptr (ρ : Env) (a : Opd) (fp : FpCfg) (sl : I2PSlice) (o : Orc) (s : St)
    (x : BitVec 64) (he : EvalsTo ρ a o s (.int 64 (.val x))) :
    ∃ res sole, (Inst.exec ρ (.cast .inttoptr {} (.int 64) .ptr a) [] fp sl : M Val).run o s =
      .ret [] (.ok (.ptr (.noprov x res sole (s.i2pStamp x))), s) := by
  simp only [LLVM2Lean.IR.Inst.exec]
  rw [he, FVM.SemM.run_bind_ok (Equiv.Whole.PtrOpI2PSimF6.castVal_inttoptr_run {} 64 (.val x) o s)]
  have := Equiv.Whole.PtrOpI2PSimF6.provRes_noprov_run ρ sl x (s.i2pStamp x) o s
  simpa [PVal.toPtr, PPtr.stampIn] using this
end

/-- **g7_roundtrip's entry block through its `store`**: LLVM2Lean's run either does not end in UB,
or it equals the run of the three instructions after the `store` (`load`, `ptrtoint`, `icmp`), from
a state with no pending access and locals whose slot 1 is `%s`'s pointer. -/
theorem g7_prefix (o : Orc) (s1 : St) (X : CallTarget → M Ret)
    (hrun : (letI : Who := Who.main; (initModule g7M : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), s1)) (msg : String) (s' : St) :
    (letI : Who := Who.main; (blockStep (fnBody {} g7M X 0 g7M.funcs[0] (0, #[]))).run o
      (enterSt {} 0 (g7M.funcs[0].attrs.meet {}) s1)) ≠ .ret [] (.error (.ub msg), s') ∨
    ∃ (q2 : Ptr) (x : BitVec 64) (k : BlockMeta) (ρ : Env) (s5 : St), ρ.size = 5 ∧
      ρ[1]? = some (.ptr (.val q2)) ∧ ρ[2]? = some (.int 64 (.val x)) ∧ s5.accessFree = true ∧
      s5.mem.check q2 Ty.ptr.storeSize (alignOr Ty.ptr 8) .read = .ok k ∧ k.live = .alive ∧
      s5.mem.readBytes q2.blk q2.off.toNat 8 = Bytes.ofRaw 8 x.toNat 0 ∧
      (letI : Who := Who.main; (blockStep (fnBody {} g7M X 0 g7M.funcs[0] (0, #[]))).run o
        (enterSt {} 0 (g7M.funcs[0].attrs.meet {}) s1)) =
      (letI : Who := Who.main; (blockStep (instsB {} g7M X 0 g7M.funcs[0] 0 g7M.funcs[0].blocks[0].term ρ
        [.load (.ptr 0) (.loc 1) 8 false {} none {},
         .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 5),
         .icmp .eq false (.int 64) (.loc 6) (.loc 2)])).run o s5) := by
  letI : Who := Who.main
  have hA := Equiv.Whole.EntryF6LSet.initModule_accessFree6 inF6_g7 corrP_g7 hrun
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 g7M.funcs[0] s1 (by decide +kernel) hA
  generalize hs : enterSt {} 0 (g7M.funcs[0].attrs.meet {}) s1 = s at hAs
  rw [fnBody_insts (b := g7M.funcs[0].blocks[0]) rfl]
  have hb : g7M.funcs[0].blocks[0] = g7M.funcs[0].blocks[0] := rfl
  show (blockStep (instsB {} g7M X 0 g7M.funcs[0] 0 g7M.funcs[0].blocks[0].term #[]
      [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false,
       .alloca (.ptr 0) 32 (.const (.int 32 1)) 8 false,
       .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 0),
       .cast .inttoptr {} (.int 64) (.ptr 0) (.loc 2),
       .store (.ptr 0) (.loc 3) (.loc 1) 8 false none {},
       .load (.ptr 0) (.loc 1) 8 false {} none {},
       .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 5),
       .icmp .eq false (.int 64) (.loc 6) (.loc 2)])).run o s ≠ _ ∨
      ∃ (q2 : Ptr) (x : BitVec 64) (k : BlockMeta) (ρ : Env) (s5 : St), _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      (blockStep (instsB {} g7M X 0 g7M.funcs[0] 0 g7M.funcs[0].blocks[0].term #[]
      [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false,
       .alloca (.ptr 0) 32 (.const (.int 32 1)) 8 false,
       .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 0),
       .cast .inttoptr {} (.int 64) (.ptr 0) (.loc 2),
       .store (.ptr 0) (.loc 3) (.loc 1) 8 false none {},
       .load (.ptr 0) (.loc 1) 8 false {} none {},
       .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 5),
       .icmp .eq false (.int 64) (.loc 6) (.loc 2)])).run o s = _
  have hhalt : ∀ (e : Outcome) (s'' : St), (∀ w, e ≠ .ub w) → (.ret [] (.error e, s'') : FVM.T Event _) ≠
      (.ret [] (.error (.ub msg), s') : FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)) := by
    intro e s'' he h; simp at h; exact he msg h.1
  cases hal : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).alloca (Ty.int 32).allocSize
      (alignOr (.int 32) 4) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} g7M X 0 g7M.funcs[0] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) e hal
    rw [h]; left; exact hhalt _ _ (alloca_err_ne_ub hal (by decide +kernel))
  | ok r =>
  obtain ⟨q, m2⟩ := r
  rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} g7M X 0 g7M.funcs[0] 0 _ #[] _ o s _ 4
    rfl (by decide +kernel) q m2 hal]
  generalize hs2 : ((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
      (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.int 32).allocSize))).setMem m2 = s2
  have hA2 : s2.accessFree = true := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hAs
  cases hal2 : (MemInst.charged s2.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.ptr 0).allocSize)).alloca (Ty.ptr 0).allocSize
      (alignOr (.ptr 0) 8) false (o.int (FVM.HasTicks.tick s2 FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} g7M X 0 g7M.funcs[0] 0 _ _ _ o s2 _ 8
      rfl (by decide +kernel) e hal2
    rw [h]; left; exact hhalt _ _ (alloca_err_ne_ub hal2 (by decide +kernel))
  | ok r =>
  obtain ⟨q2, m3⟩ := r
  rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} g7M X 0 g7M.funcs[0] 0 _ _ _ o s2 _ 8
    rfl (by decide +kernel) q2 m3 hal2]
  generalize hs3 : ((FVM.HasTicks.bump s2 FVM.ChoiceKind.int).setMem
      (MemInst.charged s2.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.ptr 0).allocSize))).setMem m3 = s3
  have hA3 : s3.accessFree = true := by rw [← hs3]; simpa [FVM.HasTicks.bump] using hA2
  -- `%x = ptrtoint ptr %a to i64`
  rcases exec_ptrtoint (((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q2))) (.loc 0) ({} : SemCfg).fp
      o s3 q (Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp)) with h | ⟨e, he, h⟩
  case inr =>
    rw [cast_ok_err (o := o) (s := s3) (e := e) (h := h)]
    left; exact hhalt _ _ he
  rw [cast_ok (o := o) (s := s3) (h := h _)]
  have hA4 : (s3.expose q).accessFree = true := by
    simpa [StG.expose, StG.noteHeld, StG.accessFree] using hA3
  -- `%a`'s block has an address, and a fresh `alloca` pointer has no `inrange` root
  have hm2s : m2.blocks.size = s.mem.blocks.size + 1 := by
    obtain ⟨_, _, _, _, _, _, _, hm⟩ := Mem.alloca_eq_ok hal
    rw [hm]; simp
  have hqb : q.blk ≠ q2.blk := by
    obtain ⟨_, _, _, _, _, _, hq, _⟩ := Mem.alloca_eq_ok hal
    obtain ⟨_, _, _, _, _, _, hq2, _⟩ := Mem.alloca_eq_ok hal2
    rw [hq, hq2]
    have : s2.mem = m2 := by rw [← hs2]; rfl
    show s.mem.blocks.size ≠ s2.mem.blocks.size
    rw [this, hm2s]; omega
  obtain ⟨x, hx⟩ : ∃ x : BitVec 64, (PPtr.val q).toInt s3.mem 64 = .val x := by
    have hs3m : s3.mem = m3 := by rw [← hs3]; rfl
    have hs2m : s2.mem = m2 := by rw [← hs2]; rfl
    obtain ⟨_, _, _, _, _, _, hq, hm⟩ := Mem.alloca_eq_ok hal
    have hk : m3.meta? q.blk ≠ none := by
      rw [Mem.meta?_alloca hal2 hqb]
      show s2.mem.meta? q.blk ≠ none
      rw [hs2m, hm, hq]; simp [Mem.meta?]
    obtain ⟨k, hk'⟩ := Option.ne_none_iff_exists'.mp hk
    have hqt : q.inrFree = true := by rw [hq]; rfl
    refine ⟨(k.addr + q.off).setWidth 64, ?_⟩
    simp only [PPtr.toInt, PPtr.addr?, Mem.addrOf, hs3m, hk', Option.map_some, PPtr.inrFree, hqt,
      ite_true]
  -- `%p = inttoptr i64 %x to ptr`
  obtain ⟨res, sole, hi2p⟩ := exec_inttoptr ((((#[] : Env).push (.ptr (.val q))).push (.ptr (.val q2))).push
      (.int 64 ((PPtr.val q).toInt s3.mem 64))) (.loc 2) ({} : SemCfg).fp
      ((Inst.cast .inttoptr {} (.int 64) .ptr (.loc 2)).i2pSlice g7M.funcs[0] 0) o (s3.expose q) x
      (Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp [hx]))
  rw [cast_ok (o := o) (s := s3.expose q) (h := hi2p)]
  generalize hs4 : s3.expose q = s4 at hA4
  -- `store ptr %p, ptr %s`: `%s`'s block is live, writable, 8 bytes, 8-aligned
  have hs3m : s3.mem = m3 := by rw [← hs3]; rfl
  obtain ⟨k, hk, hks, hka, hkl, hkh, hkk⟩ : ∃ k, s4.mem.meta? q2.blk = some k ∧ k.size = 8 ∧
      k.align = 8 ∧ k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false := by
    obtain ⟨_, _, _, _, _, _, hq2, hm⟩ := Mem.alloca_eq_ok hal2
    rw [← hs4, St.mem_expose, Equiv.Sim.MemEscapeF6.meta?_escape, hs3m, hm, hq2]
    simp [Mem.meta?]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hq2z : q2.blk ≠ 0 ∧ q2.off = 0 := by
    obtain ⟨_, _, _, _, _, _, hq2, _⟩ := Mem.alloca_eq_ok hal2
    have : s2.mem = m2 := by rw [← hs2]; rfl
    rw [hq2]; refine ⟨?_, rfl⟩; show s2.mem.blocks.size ≠ 0
    rw [this, hm2s]; omega
  have hchk : s4.mem.check q2 Ty.ptr.storeSize (alignOr Ty.ptr 8) .write = .ok k := by
    rw [Mem.check_eq_ok_iff]
    refine ⟨hq2z.1, hk, by simp [hkl], hkh, fun _ => ⟨hkl, hkk⟩, ?_, ?_, ?_, by simp⟩
    · rw [hq2z.2, hks]; decide
    · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
    · rw [hq2z.2]; exact .inl (by decide)
  have hst : s4.mem.store Ty.ptr (.val q2) (.ptr (.noprov x res sole (s4.i2pStamp x)))
      (alignOr Ty.ptr 8) = .ok (s4.mem.writeBytes q2.blk q2.off.toNat (Bytes.ofRaw 8 x.toNat 0)) := by
    simp only [Mem.store, Mem.deref]
    rw [show Ty.ptr.storable = true from rfl,
      show Ty.ptr.admits (Val.ptr (PPtr.noprov x res sole (s4.i2pStamp x))) = true from rfl]
    simp only [bind, Except.bind, hchk, ite_true]; rfl
  rw [Equiv.Sim.InstrF6Mem.blockStep_store6 (pp := .val q2) (hA := hA4)
    (hv := Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp)) (hp := Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp))
    (hpp := .inr (.inl ⟨q2, rfl⟩)) (hst := hst)]
  -- the `load`'s facts: `%s`'s block still passes a read check, and holds the stored address bytes
  have hrd : s4.mem.check q2 Ty.ptr.storeSize (alignOr Ty.ptr 8) .read = .ok k := by
    rw [Mem.check_eq_ok_iff] at hchk ⊢
    obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, -⟩ := hchk
    exact ⟨h1, h2, h3, h4, fun h => absurd h (by decide), h6, h7, h8,
      fun _ => by simp [Mem.reused, hkl]⟩
  refine .inr ⟨q2, x, k, _, _, by simp, by simp, by simp [hx], by simpa using hA4, ?_, hkl, ?_, rfl⟩
  · simpa using hrd
  · have := Mem.readBytes_writeBytes_same s4.mem q2.blk q2.off.toNat (Bytes.ofRaw 8 x.toNat 0)
    simpa using this

/-- **`decode` reads back the bytes of a `noprov` pointer**: the address, with the defaults for the
other fields (no `inrange` root, not sole, no stamp). The stored pointer's own `res`/`sole`/`st` are
not in its bytes (`PPtr.encode`), so this is not `Mem.load_store_same`'s value. -/
theorem decode_noprov (x : BitVec 64) :
    decode Ty.ptr (encode Ty.ptr (.ptr (.noprov x))) = .ptr (.noprov x) := by
  have h8 : x.toNat < 256 ^ 8 := by have := x.isLt; simpa using this
  have hraw := Bytes.raw_ofRaw_of_lt (k := 8) h8 (by decide : (0:Nat) < 256 ^ 8)
  have he : encode Ty.ptr (.ptr (.noprov x)) = Bytes.ofRaw 8 x.toNat 0 := rfl
  rw [he]
  show Val.ptr (PPtr.decode (Bytes.ofRaw 8 x.toNat 0) 0) = _
  have hd : PPtr.decode (Bytes.ofRaw 8 x.toNat 0) 0 = .noprov x := by
    unfold PPtr.decode
    split
    · rename_i h; simp [Bytes.ofRaw] at h
    · rw [hraw]; simp
  rw [hd]

/-- **A `load ptr` of an alive block whose 8 bytes are an address's data bytes** succeeds with that
address as a `noprov` pointer: no unspecified byte and no fragment, so `Fixed.loadRefusal` is
`none`. -/
theorem loadU_g7 (m : Mem) (q2 : Ptr) (k : BlockMeta) (x : BitVec 64)
    (hc : m.check q2 Ty.ptr.storeSize (alignOr Ty.ptr 8) .read = .ok k) (hl : k.live = .alive)
    (hr : m.readBytes q2.blk q2.off.toNat 8 = Bytes.ofRaw 8 x.toNat 0) :
    m.loadU Ty.ptr (.val q2) (alignOr Ty.ptr 8) = .ok (.ptr (.noprov x)) := by
  rw [Mem.loadU_eq rfl hc]
  have hb : m.bytesOf k q2 Ty.ptr.storeSize = encode Ty.ptr (.ptr (.noprov x)) := by
    simp only [Mem.bytesOf, hl]; exact hr
  -- The 8 bytes are data bytes (`Bytes.ofRaw`, llvm2lean IR/Basic.lean:258-260), so no load
  -- refuses them at any type (`Fixed.loadRefusal_of_allBits`, IR/Memory/Laws.lean:1855).
  have hab : ∀ k v pm, Bytes.AllBits (Bytes.ofRaw k v pm) := by
    intro k
    induction k with
    | zero => intro v pm b hb; simp [Bytes.ofRaw] at hb
    | succ k ih =>
      intro v pm b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, _, rfl⟩
      · exact ih _ _ b hb
  have hn : Fixed.loadRefusal m.fixedOf Ty.ptr (encode Ty.ptr (.ptr (.noprov x))) = none :=
    Fixed.loadRefusal_of_allBits (hab 8 x.toNat 0)
  rw [hb, hn, Mem.loadBytes_encode, decode_noprov]
/-- **g7_roundtrip's entry block after its `store`**: the `load` reads `%x`'s bytes back as a
`noprov` pointer (`loadU_g7`), `ptrtoint` of it gives `%x` (`castVal_ptrtoint_np_run`), `icmp eq`
gives `1`, and the `br` jumps to block 2 (`%yes`). No step fails and the state is unchanged. -/
theorem g7_tail (o : Orc) (X : CallTarget → M Ret) (ρ : Env) (s5 : St) (q2 : Ptr) (x : BitVec 64)
    (k : BlockMeta) (hsz : ρ.size = 5) (h1 : ρ[1]? = some (.ptr (.val q2)))
    (h2 : ρ[2]? = some (.int 64 (.val x))) (hA : s5.accessFree = true)
    (hc : s5.mem.check q2 Ty.ptr.storeSize (alignOr Ty.ptr 8) .read = .ok k) (hl : k.live = .alive)
    (hr : s5.mem.readBytes q2.blk q2.off.toNat 8 = Bytes.ofRaw 8 x.toNat 0) :
    ∃ ρ' : Env, (letI : Who := Who.main; (blockStep (instsB {} g7M X 0 g7M.funcs[0] 0 g7M.funcs[0].blocks[0].term ρ
        [.load (.ptr 0) (.loc 1) 8 false {} none {},
         .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 5),
         .icmp .eq false (.int 64) (.loc 6) (.loc 2)])).run o s5) =
      .ret [] (.ok (.inl (2, ρ')), s5) := by
  letI : Who := Who.main
  have hR : IntReadOK s5 Ty.ptr (.val q2) (alignOr Ty.ptr 8) :=
    IntReadOK.of_unbarred fun r k' _ _ => by
      simp [Fixed.loadAddrBarred, Ty.leaves, Fixed.leafAddrBarred]
  rw [Equiv.Sim.InstrF6Mem.blockStep_load6 (q := q2) (hA := hA)
    (hp := Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simp [Opd.eval, h1])) (hR := hR)
    (hv := loadU_g7 s5.mem q2 k x hc hl hr)
    (hmd := Equiv.Sim.InstrF6Mem.run_apply_empty_ptr o s5 _ (.inl (by simp [PPtr.addr?])))]
  have hρ5 : (ρ.push (Val.ptr (PPtr.noprov x)))[5]? = some (.ptr (.noprov x)) := by
    rw [Array.getElem?_push]; simp [hsz]
  have hpi : ∀ sl, (Inst.exec (ρ.push (Val.ptr (PPtr.noprov x))) (.cast .ptrtoint {} Ty.ptr (.int 64) (.loc 5))
      [] ({} : SemCfg).fp sl : M Val).run o s5 = .ret [] (.ok (.int 64 (.val x)), s5) := by
    intro sl
    simp only [LLVM2Lean.IR.Inst.exec]
    rw [show (Opd.eval (ρ.push (Val.ptr (PPtr.noprov x))) (.loc 5) : M Val) = pure (.ptr (.noprov x)) by
      simp [Opd.eval, hρ5], pure_bind]
    rw [FVM.SemM.run_bind_ok (Equiv.Ops.PtrIntAgree.castVal_ptrtoint_np_run {} 64 _ o s5 (by intro q h; cases h)),
      Equiv.Ops.provRes_int]
    simp [PPtr.toInt, PPtr.addr?, PPtr.inrFree]
  rw [cast_ok (o := o) (s := s5) (s' := s5) (h := hpi _)]
  generalize hρ7 : (ρ.push (Val.ptr (PPtr.noprov x))).push (Val.int 64 (PVal.val x)) = ρ7
  have h76 : ρ7[6]? = some (.int 64 (.val x)) := by
    rw [← hρ7, Array.getElem?_push]; simp [hsz]
  have h72 : ρ7[2]? = some (.int 64 (.val x)) := by
    rw [← hρ7, Array.getElem?_push, Array.getElem?_push, Array.size_push, hsz]
    exact h2
  have hic : (Inst.exec ρ7 (.icmp .eq false (.int 64) (.loc 6) (.loc 2)) [] ({} : SemCfg).fp {} g7M.target :
      M Val) =
      pure (.int 1 (.val 1#1)) := by
    simp only [LLVM2Lean.IR.Inst.exec]
    rw [show (Opd.eval ρ7 (.loc 6) : M Val) = pure (.int 64 (.val x)) by simp [Opd.eval, h76],
      show (Opd.eval ρ7 (.loc 2) : M Val) = pure (.int 64 (.val x)) by simp [Opd.eval, h72]]
    simp only [pure_bind, Equiv.Ops.icmpVal_int, Val.icmp_int]
    simp [ICmpPred.eval, PVal.lift2, ICmpPred.evalBits, ICmpPred.bits]
  have h8 : (ρ7.push (.int 1 (.val 1#1)))[7]? = some (.int 1 (.val 1#1)) := by
    rw [Array.getElem?_push]; simp [← hρ7, hsz]
  simp only [instsB, stepI, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind, hic]
  rw [pure_bind]
  have hterm : g7M.funcs[0].blocks[0].term = .condBr (.loc 7) {target := 2, args := []} {target := 1, args := []} := by
    rfl
  have hsz3 : 2 < g7M.funcs[0].blocks.size := by decide +kernel
  have hb2 : g7M.funcs[0].blocks[2]? = some g7M.funcs[0].blocks[2] := Array.getElem?_eq_getElem hsz3
  rw [hterm]
  simp only [termB, FVM.blockStep_lift_bind]
  rw [show (Opd.eval (ρ7.push (.int 1 (.val 1#1))) (.loc 7) : M Val) = pure (.int 1 (.val 1#1)) by
    simp [Opd.eval, h8], pure_bind]
  erw [Equiv.Sim.Term.asCond_val]
  simp only [pure_bind, beq_self_eq_true, ite_true, jumpB, FVM.blockStep_lift_bind, Func.block?, hb2]
  simp only [Opd.evalList, List.mapM_nil, pure_bind, FVM.blockStep_jump]
  exact ⟨_, rfl⟩

/-- **LLVM2Lean's run of g7_roundtrip's entry block is not UB**, from any state `initModule`
reaches: `g7_prefix` through the `store`, then `g7_tail`. -/
theorem g7_entry_noub (o : Orc) (s1 : St) (X : CallTarget → M Ret)
    (hrun : (letI : Who := Who.main; (initModule g7M : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), s1)) (msg : String) (s' : St) :
    (letI : Who := Who.main; (blockStep (fnBody {} g7M X 0 g7M.funcs[0] (0, #[]))).run o
      (enterSt {} 0 (g7M.funcs[0].attrs.meet {}) s1)) ≠ .ret [] (.error (.ub msg), s') := by
  rcases g7_prefix o s1 X hrun msg s' with h | ⟨q2, x, k, ρ, s5, hsz, h1, h2, hA, hc, hl, hr, heq⟩
  · exact h
  rw [heq]
  obtain ⟨ρ', h⟩ := g7_tail o X ρ s5 q2 x k hsz h1 h2 hA hc hl hr
  rw [h]; simp

section Corollary
open ITree Vellvm.Semantics.DynamicValues Vellvm.Semantics.Interfaces.Memory Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open Equiv.Whole.GlueF1 (SegV)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (oracleOf6 Reach6)
open Equiv.Whole.GlueF6Step (R_F6R)
open Equiv.Whole.LdstReachedF6 (g7B0)
open Equiv.Whole.RunHypG7rtF6 (G7Facts)
open Equiv.Whole.ReachRF6G7 (g7_rf6_reached)
/-- g7_roundtrip's `main` is its function 0. -/
theorem mainIdx_g7 {f : FnId} (h : mainIdx g7M = some f) : f = 0 := by
  have : mainIdx g7M = some 0 := by decide +kernel
  rw [this] at h; exact (Option.some.inj h).symm

/-- **A reached `R_F6R … true` of a whole walk, conditional on `hI`**: `g7_rf6_reached` with its
LLVM2Lean-UB disjunct refuted by `g7_entry_noub`. On `g7_roundtrip.ll`, from `@main`'s entry pair,
both sides' real runs (`initModule` at `oracleOf6 g7P g7M file`, then `entryL4`, the run of
`@main`'s entry block) reach `%q = load ptr, ptr %s` in `R_F6R … true`. The only premise is `hI`
(`G7Facts` along Vellvm's reached positions). Mutation: at `wild := false` the same position is
not related (`LdstReachedF6.g7_store_reached`, cited in `ReachRF6G7`). -/
theorem g7_rf6_reached_noub (file : String) (hI : ∀ F x, Reach6 g7P F x → G7Facts x) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat)
      (cv : SegV),
      mainIdx g7M = some f ∧ g7M.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule g7M : M Unit)).run (oracleOf6 g7P g7M file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ∃ (μ : MemMap) (y : VPos), y.top.code = g7B0.blk_code.drop 5 ∧
        R_F6R g7P ws g7M F genv (oracleOf6 g7P g7M file) μ y cv
          (GlueF4.entryL4 g7M (oracleOf6 g7P g7M file) f fn [] s1 n) true := by
  obtain ⟨ws, F, genv, f, fn, s1, n, cv, hmi, hf, hrun, hR | ⟨msg, s', hub⟩⟩ :=
    g7_rf6_reached file hI
  · exact ⟨ws, F, genv, f, fn, s1, n, cv, hmi, hf, hrun, hR⟩
  · exfalso
    have hf0 := mainIdx_g7 hmi
    subst hf0
    obtain ⟨_, hfn⟩ := Array.getElem?_eq_some_iff.mp hf
    subst hfn
    exact Equiv.Whole.ReachRF6G7NoUB.g7_entry_noub _ s1 _ hrun msg s' (hub (fun _ => default))
end Corollary

end Equiv.Whole.ReachRF6G7NoUB
