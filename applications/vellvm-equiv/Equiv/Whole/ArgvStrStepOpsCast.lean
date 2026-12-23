import Equiv.Whole.ArgvStrStepOpsRec

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

set_option autoImplicit false

/-!
# The cast arm of the `.ops` step

The third record-reading arm of `OpsRecArms` (`ArgvStrStepOps`, split by `opsRecArms_of`):
`opsCastArm : OpsCastArm`, at `.cast op fl src dst a` (from `InstRel`'s `cast` and `bitcastF`).

| conversion | step (`castVal`, then `provRes`) | state read | here |
|---|---|---|---|
| `trunc`/`zext`/`sext` | `Val.cast` | none | `MemFree.valCast` |
| `bitcastF` (fp ↔ int) | `bitcastLanes` | none | `MemFree.bitcastLanes` |
| `ptrtoint` | `asPtr`, `ptrExpose` (the block's `fixedOf`, capture check, `exposeR`), `toIntR` | the source block's record, flags and address | `SS.exposeP`, `SS.toIntR`, `SS.castVal_ptrtoint` |
| `inttoptr` | `asInt`, `stampR` | the escaped flags of all blocks | `SS.stampR`, `SS.castVal_inttoptr` |
| all | `provRes` over the slice's contributors | `fixedOf` of each contributor | `SS.provRes`, `ctrIn_off` |

The source is off `sb` (`ValOffSb`, from the frame env), so `ptrtoint` touches only blocks other
than `sb`. `inttoptr`'s stamp reads every block's escaped flag, and `MemStrEq` keeps `sb`'s flag
equal (`MemStrEq.escaped_eq`). The contributors are off `sb` by the frame env and `AddrsOffSb`.
`stepStrOn_ops_of` closes `OpsStrOfStmt` with `stepStrOn_ops_of_cast`.
-/

namespace Equiv.Whole.ArgvStrEq

open Equiv.Corr (OpdRel InstRel ExpInstRel CodeRel)
open Equiv.Whole.UBFreeOracleIndepB (noteHeld_congr)

/-- The escaped-block list `i2pStamp` records depends only on the escaped flags. -/
theorem stampList_eq (l l' : List BlockMeta) (h : l'.map (·.escaped) = l.map (·.escaped)) :
    ((l'.mapIdx fun b k => (b, k)).filter (fun p : BlockId × BlockMeta => p.2.escaped)).map (·.1) =
      ((l.mapIdx fun b k => (b, k)).filter (fun p : BlockId × BlockMeta => p.2.escaped)).map (·.1) := by
  have e : ∀ l : List BlockMeta, ((l.mapIdx fun b k => (b, k)).filter (fun p : BlockId × BlockMeta => p.2.escaped)).map (·.1)
      = (((l.map (·.escaped)).zipIdx).filter (·.1)).map (·.2) := by
    intro l
    simp only [List.mapIdx_eq_zipIdx_map, List.zipIdx_map, List.filter_map, List.map_map]
    rfl
  rw [e, e, h]

section
variable {sb : BlockId} {m m' : Mem}

/-- Two memories equal off `sb` (with `sb`'s flags kept) have the same escaped flags. -/
theorem MemStrEq.escaped_eq (h : MemStrEq sb m m') :
    m'.blocks.toList.map (·.escaped) = m.blocks.toList.map (·.escaped) := by
  apply List.ext_getElem?
  intro b
  simp only [List.getElem?_map, Array.getElem?_toList]
  by_cases hb : b = sb
  · subst hb
    obtain ⟨k, k', h1, h2, h3⟩ := h.meta_sb
    simp only [Mem.meta?] at h1 h2
    rw [h1, h2, h3]; rfl
  · have := h.meta_ne b hb
    simp only [Mem.meta?] at this
    rw [this]

-- `MemStrEq.recEscaped`: `ArgvStrStepCall`'s (same statement), imported through `ArgvStrBundles`.

/-- Changing a block other than `sb`'s metadata keeps `StrBound`. -/
theorem StrBound.modifyMeta_ne (hB : StrBound sb m) {b : BlockId} (hb : b ≠ sb)
    (f : BlockMeta → BlockMeta) : StrBound sb (m.modifyMeta b f) := by
  obtain ⟨k, hk, hs⟩ := hB
  refine ⟨k, ?_, hs⟩
  simp only [Mem.meta?, Mem.modifyMeta, Array.getElem?_modify, hb, ite_false] at hk ⊢
  exact hk

/-- Exposing a block off `sb` keeps the relation. -/
theorem ArgvStrEq.expose {s s' : St} (hs : ArgvStrEq sb s s') {q : Ptr} (hq : q.blk ≠ sb) :
    ArgvStrEq sb (s.expose q) (s'.expose q) := by
  have hr := hs.rest
  have hm := hs.mem
  have key : s'.expose q = (s.expose q).setMem (s'.mem.escape q.blk) := by
    rw [hr]
    unfold StG.expose
    have e := noteHeld_congr (s.setMem s'.mem) (rd := s'.mem.meta?) (rd' := s.mem.meta?)
      (fun b => hm.recEscaped b) [q]
    erw [e]
    rfl
  refine ⟨?_, ?_⟩
  · rw [key]; rfl
  · rw [St.mem_expose, St.mem_expose]
    exact hm.modifyMeta_ne hq _ fun _ => ⟨rfl, rfl⟩

variable {o : Orc}

/-- **`stampR`**: the stamp reads only the escaped flags, which are equal on both sides. -/
theorem SS.stampR {P : St → Prop} (p : PPtr) : SS sb o P Eq (p.stampR : M PPtr) p.stampR := by
  intro s s' _ hs hB
  refine SSAt.of_run (x := p.stampR) rfl rfl ?_ hs hB
  show p.stampIn s = p.stampIn s'
  cases p with
  | noprov a r sl st =>
    simp only [PPtr.stampIn, StG.i2pStamp, HeapReg.recsList_mem, Option.map_some]
    rw [stampList_eq _ _ hs.mem.escaped_eq]
    rfl
  | _ => rfl
end

variable {sb : BlockId} {o : Orc}
section
variable [Who]
/-- `castVal`'s `expose` closure at `ptrtoint`, named so that it can be stated about. -/
def ptrExpose (p : PPtr) : M Unit := do
      if let .val q := p then
        let k ← LHeap.access ‹Who› (.fixedOf q.blk)
        if Fixed.unnamedOf k then
          unsupported "ptrtoint/ptrtoaddr of an unnamed_addr constant or function"
        if Fixed.labelOf k then
          unsupported "ptrtoint/ptrtoaddr of a label address: LangRef makes inspecting its bits \
            UB, and the semantics does not follow them"
      let s ← get
      if s.ptrAddrRefused p then capBreach (s.ptrAddrBarred p) addrCaptureMsg
      match CastOp.ptrtoint, p with
      | .ptrtoint, .val q => exposeR q
      | _, _ => pure ()

/-- `castVal .ptrtoint` to an integer, with the closure named. -/
theorem castVal_ptrtoint_int (fl : CastFlags) (src : Ty) (b : Nat) (v : Val) :
    (castVal .ptrtoint fl src (.int b) v : M Val) =
      (do let p ← v.asPtr; ptrExpose p; return .int b (← p.toIntR b)) := rfl

/-- `castVal .ptrtoint` to an integer vector, with the closure named. -/
theorem castVal_ptrtoint_vec (fl : CastFlags) (src : Ty) (n b : Nat) (v : Val) :
    (castVal .ptrtoint fl src (.vec n (.int b)) v : M Val) =
      (do
        let ps ← (← v.asVec).mapM Val.asPtr
        for p in ps do ptrExpose p
        return .vec ((← ps.mapM (PPtr.toIntR b)).map (.int b))) := rfl

/-- The run of `ptrExpose` at a pointer with provenance. -/
theorem ptrExpose_val_run (q : Ptr) (o : Orc) (s : St) :
    (ptrExpose (.val q) : M Unit).run o s =
      if s.mem.unnamedAt q.blk then
        .ret [] (.error (.unsupported "ptrtoint/ptrtoaddr of an unnamed_addr constant or function"), s)
      else if s.mem.labelAt q.blk then
        .ret [] (.error (.unsupported "ptrtoint/ptrtoaddr of a label address: LangRef makes \
          inspecting its bits UB, and the semantics does not follow them"), s)
      else if s.addrCaptureBarred q then .ret [] (.error (.unsupported addrCaptureMsg), s)
      else .ret [] (.ok (), s.expose q) := by
  have hm : ∀ s : St, (exposeR q : M Unit).run o s = .ret [] (.ok (), s.expose q) := fun _ => rfl
  have hg : ∀ s : St, (get : M St).run o s = .ret [] (.ok s, s) := fun _ => rfl
  cases hu : s.mem.unnamedAt q.blk <;> cases hl : s.mem.labelAt q.blk <;>
    cases hb : s.addrCaptureBarred q <;>
  simp only [ptrExpose, SemM.run_bind, hm, hg, hu, hl, hb, Bool.false_eq_true,
      ↓reduceIte, T.ret_bind, run_access_fixedOf,
      Mem.unnamedOf_fixedOf, Mem.labelOf_fixedOf, StG.ptrAddrRefused, StG.addrUnseen_mem,
      Bool.or_false, capBreach_eq] <;> first | rfl | skip

/-- `ptrExpose` does nothing at a pointer without provenance or at poison. -/
theorem ptrExpose_np_run (p : PPtr) (hp : ∀ q, p ≠ .val q) (o : Orc) (s : St) :
    (ptrExpose p : M Unit).run o s = .ret [] (.ok (), s) := by
  cases p with
  | val q => exact absurd rfl (hp q)
  | _ => rfl


/-- **`ptrExpose` off `sb`**: the flags it reads and the block it exposes are off `sb`. -/
theorem SS.exposeP {P : St → Prop} {p : PPtr} (hp : PPtrOffSb sb p) :
    SS sb o P Eq (ptrExpose p : M Unit) (ptrExpose p) := by
  intro s s' _ hs hB
  cases p with
  | val q =>
    have hq : q.blk ≠ sb := hp
    have hu : s'.mem.unnamedAt q.blk = s.mem.unnamedAt q.blk := by
      simp only [Mem.unnamedAt, hs.mem.meta?_ne hq]
    have hl : s'.mem.labelAt q.blk = s.mem.labelAt q.blk := by
      simp only [Mem.labelAt, hs.mem.meta?_ne hq]
    have hc : s'.addrCaptureBarred q = s.addrCaptureBarred q := by
      rw [hs.rest]; rfl
    have hx := ptrExpose_val_run q o s
    have hy := ptrExpose_val_run q o s'
    rw [hu, hl, hc] at hy
    refine ⟨fun l r t h => ?_, fun d h => ?_⟩
    · rw [hx] at h
      rw [hy]
      cases h1 : s.mem.unnamedAt q.blk
      case true =>
        simp only [h1, ↓reduceIte] at h ⊢; cases h; exact ⟨_, _, rfl, rfl, hs, hB⟩
      simp only [h1, ↓reduceIte, Bool.false_eq_true] at h ⊢
      cases h2 : s.mem.labelAt q.blk
      case true =>
        simp only [h2, ↓reduceIte] at h ⊢; cases h; exact ⟨_, _, rfl, rfl, hs, hB⟩
      simp only [h2, ↓reduceIte, Bool.false_eq_true] at h ⊢
      cases h3 : s.addrCaptureBarred q
      case true =>
        simp only [h3, ↓reduceIte] at h ⊢; cases h; exact ⟨_, _, rfl, rfl, hs, hB⟩
      simp only [h3, ↓reduceIte, Bool.false_eq_true] at h ⊢
      cases h
      refine ⟨_, _, rfl, rfl, hs.expose hq, ?_⟩
      rw [St.mem_expose]
      exact hB.modifyMeta_ne hq _
    · rw [hx] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h <;> cases h
  | noprov a r sl st =>
    exact SSAt.of_run (ptrExpose_np_run _ (fun _ h => PPtr.noConfusion h) o s)
      (ptrExpose_np_run _ (fun _ h => PPtr.noConfusion h) o s') rfl hs hB
  | poison =>
    exact SSAt.of_run (ptrExpose_np_run _ (fun _ h => PPtr.noConfusion h) o s)
      (ptrExpose_np_run _ (fun _ h => PPtr.noConfusion h) o s') rfl hs hB

omit [Who] in
/-- `toInt` of a pointer off `sb` reads the same address on both sides. -/
theorem MemStrEq.toInt {m m' : Mem} (h : MemStrEq sb m m') {p : PPtr} (hp : PPtrOffSb sb p) (b : Nat) :
    p.toInt m' b = p.toInt m b := by
  cases p with
  | val q =>
    have hq : q.blk ≠ sb := hp
    simp only [PPtr.toInt, PPtr.addr?_val, Mem.addrOf, h.meta?_ne hq]
  | _ => rfl

/-- **`toIntR`** of a pointer off `sb`. -/
theorem SS.toIntR {P : St → Prop} {p : PPtr} (hp : PPtrOffSb sb p) (b : Nat) :
    SS sb o P Eq (p.toIntR b : M (PVal b)) (p.toIntR b) := by
  intro s s' _ hs hB
  refine SSAt.of_run (PPtr.toIntR_run b p o s) (PPtr.toIntR_run b p o s') ?_ hs hB
  show p.toInt s.mem b = p.toInt s'.mem b
  rw [hs.mem.toInt hp]

omit [Who] in
/-- A contributor read at the cast is off `sb`. -/
theorem ctrIn_off {ρ : Env} (hE : ∀ v ∈ ρ.toList, ValOffSb sb v) {as : Addrs} (hA : AddrsOffSb sb as)
    (a : Opd) : ∀ q, (ctrIn as ρ a).1 = some q → q.blk ≠ sb := by
  intro q hq
  cases a with
  | loc lvl =>
    simp only [ctrIn] at hq
    cases hv : ρ[lvl]? with
    | none => rw [hv] at hq; cases hq
    | some v =>
      rw [hv] at hq
      have hv' : ValOffSb sb v := hE v (by
        rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hv)
      simp only [Option.map_some, Option.getD_some, ctrOf] at hq
      split at hq
      · cases hq; cases hv' with | ptr _ h => exact h
      · cases hv' with | ptr _ h => exact h q hq
      · cases hq
  | const c =>
    cases c <;> simp only [ctrIn] at hq <;> try cases hq
    · exact hA.1 q (by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hq)
    · exact hA.2.1 q (by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hq)
    · exact hA.2.2.1 q (by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hq)

/-- **`provRes` off `sb`**: the contributors' blocks are off `sb`, so their records are equal. -/
theorem SS.provRes {ρ : Env} (hE : ∀ v ∈ ρ.toList, ValOffSb sb v) (sl : I2PSlice) (v : Val) :
    SS sb o (fun s => AddrsOffSb sb s.addrs) Eq (IR.provRes ρ sl v : M Val) (IR.provRes ρ sl v) := by
  unfold IR.provRes
  split
  · exact SS.pure rfl
  · refine SS.bind_off (SS.of_memFree MemFree.getAddrs) RetsOff.getAddrs' fun as hA => ?_
    refine SS.bind_eq (Q := fun _ _ => True) (SS.mapM_eq _ fun q hq => ?_)
      (fun _ _ _ _ _ _ => trivial) fun _ => SS.pure rfl
    obtain ⟨c, hcm, hc⟩ := List.mem_filterMap.1 hq
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hcm
    exact SS.fixedOf (ctrIn_off hE hA a q hc)
  · exact SS.pure rfl

/-- `for p in ps do ptrExpose p` over pointers off `sb`. -/
theorem SS.forIn_exposeP {P : St → Prop} :
    ∀ (ps : List PPtr) (u : PUnit), (∀ p ∈ ps, PPtrOffSb sb p) →
      SS sb o P Eq (forIn ps u fun p _ => do ptrExpose p; Pure.pure (ForInStep.yield PUnit.unit) : M PUnit)
        (forIn ps u fun p _ => do ptrExpose p; Pure.pure (ForInStep.yield PUnit.unit))
  | [], _, _ => by rw [List.forIn_nil]; exact SS.pure rfl
  | p :: ps, _, h => by
    rw [List.forIn_cons]
    simp only [bind_assoc, pure_bind]
    exact SS.bind_eq (Q := fun _ _ => True) (SS.exposeP (h p (List.mem_cons_self ..)))
      (fun _ _ _ _ _ _ => trivial) fun _ =>
        (SS.forIn_exposeP ps _ fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- **`ptrtoint`** of a value off `sb`. -/
theorem SS.castVal_ptrtoint (fl : CastFlags) (src dst : Ty) {x : Val} (hx : ValOffSb sb x) :
    SS sb o (fun s => AddrsOffSb sb s.addrs) Eq (castVal .ptrtoint fl src dst x : M Val)
      (castVal .ptrtoint fl src dst x) := by
  have hT : ∀ (b : Nat) (p : PPtr), PPtrOffSb sb p →
      SS sb o (fun _ => True) Eq (p.toIntR b : M (PVal b)) (p.toIntR b) :=
    fun b _ hp => SS.toIntR hp b
  cases dst with
  | int b =>
    rw [castVal_ptrtoint_int]
    refine SS.bind_off (SS.asPtr x) (retsOff_asPtr hx) fun p hp => ?_
    refine SS.bind_eq (Q := fun _ _ => True) (SS.exposeP hp) (fun _ _ _ _ _ _ => trivial) fun _ => ?_
    exact SS.bind_eq (Q := fun _ _ => True) (hT b p hp) (fun _ _ _ _ _ _ => trivial)
      fun _ => SS.pure rfl
  | vec n t =>
    cases t with
    | int b =>
      rw [castVal_ptrtoint_vec]
      have hV : MemFree (x.asVec : M (List Val)) := by
        cases x <;> first | exact MemFree.pure _ | exact MemFree.throw _
      refine SS.bind_off (SS.of_memFree hV) (retsOff_asVec hx) fun vs hvs => ?_
      refine SS.bind_off (SS.of_memFree (MemFree.mapM MemFree.asPtr vs))
        (RetsOff.mapM_mem _ fun v hv => retsOff_asPtr (hvs v hv)) fun ps hps => ?_
      refine SS.bind_eq (Q := fun _ _ => True) (SS.forIn_exposeP ps _ hps)
        (fun _ _ _ _ _ _ => trivial) fun _ => ?_
      exact SS.bind_eq (Q := fun _ _ => True) (SS.mapM_eq ps fun p hp => hT b p (hps p hp))
        (fun _ _ _ _ _ _ => trivial) fun _ => SS.pure rfl
    | _ => exact SS.of_memFree (MemFree.illFormed _)
  | _ => exact SS.of_memFree (MemFree.illFormed _)

/-- **`inttoptr`**: the stamp reads only the escaped flags, equal on both sides. -/
theorem SS.castVal_inttoptr (fl : CastFlags) (src dst : Ty) (x : Val) :
    SS sb o (fun s => AddrsOffSb sb s.addrs) Eq (castVal .inttoptr fl src dst x : M Val)
      (castVal .inttoptr fl src dst x) := by
  cases src with
  | int a =>
    show SS sb o _ Eq (do return Val.ptr (← (← x.asInt a).toPtr.stampR) : M Val) (do return Val.ptr (← (← x.asInt a).toPtr.stampR) : M Val)
    refine SS.bind_eq (Q := fun _ _ => True) (SS.of_memFree (MemFree.asInt _ _))
      (fun _ _ _ _ _ _ => trivial) fun _ => ?_
    exact SS.bind_eq (Q := fun _ _ => True) (SS.stampR _) (fun _ _ _ _ _ _ => trivial)
      fun _ => SS.pure rfl
  | vec n t =>
    cases t with
    | int a =>
      show SS sb o _ Eq (do return Val.vec ((← (← x.asIntLanes a).mapM fun y => y.toPtr.stampR).map Val.ptr) : M Val)
        (do return Val.vec ((← (← x.asIntLanes a).mapM fun y => y.toPtr.stampR).map Val.ptr) : M Val)
      refine SS.bind_eq (Q := fun _ _ => True) (SS.of_memFree ?_)
        (fun _ _ _ _ _ _ => trivial) fun ys => ?_
      · simp only [Val.asIntLanes]
        split
        · exact MemFree.mapM (fun _ => MemFree.asInt _ _) _
        · exact MemFree.illFormed _
      exact SS.bind_eq (Q := fun _ _ => True) (SS.mapM_eq ys fun _ _ => SS.stampR _)
        (fun _ _ _ _ _ _ => trivial) fun _ => SS.pure rfl
    | _ => exact SS.of_memFree (MemFree.illFormed _)
  | _ => exact SS.of_memFree (MemFree.illFormed _)

end


/-- An integer conversion reads no state. -/
theorem MemFree.valCast (op : CastOp) (fl : CastFlags) (w v : Nat) (x : Val) :
    MemFree (Val.cast op fl w v x : M Val) := by
  unfold Val.cast
  split
  · simp only [Val.asIntLanes]
    exact (MemFree.mapM (fun _ => MemFree.asInt _ _) _).bind fun _ => MemFree.pure _
  · exact (MemFree.asInt _ _).bind fun _ => MemFree.pure _

section
variable [Who]

/-- With an empty slice, `provRes` reads no state. -/
theorem MemFree.provRes_empty (ρ : Env) (v : Val) : MemFree (provRes ρ {} v : M Val) :=
  fun _ _ => ⟨_, rfl, fun _ => rfl⟩

end

/-- **The cast arm of `OpsRecArms`**: integer conversions and `bitcastF` read no state; `ptrtoint`
reads and exposes the source's block (off `sb`), `inttoptr` stamps the escaped flags, and both
read the records of the slice's contributors (off `sb`). -/
theorem opsCastArm : OpsCastArm := by
  intro p m sb o hc hsb fr st fn b i hf hb hi hI0 hE
  obtain ⟨op, fl, src, dst, a, rfl⟩ := hI0
  letI : Who := Who.main
  obtain ⟨d, vb, hd, hvb, ⟨sc, hC⟩, -⟩ := blk_facts hc hf hb
  obtain ⟨sc', ⟨⟨id, ins⟩, md⟩, he, hI⟩ := codeRel_get_mem hC hi
  dsimp only at hI
  simp only [mstep, sem, fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, poisonInits,
    Inst.exec, pure_bind, bind_assoc]
  refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
  cases hI with
  | op hE' =>
    cases hE' with
    | cast hconv hT1 hT2 ha =>
      refine SS.bind_off (SS.opdEval (opdPlain_of_opdRel ha))
        (retsOff_opdEval hsb hE (opdPlain_of_opdRel ha)) fun x hx => ?_
      rename_i conv _ _ _
      rcases conv with _ | c | c <;> try simp [Corr.convTr] at hconv
      all_goals rcases c <;> simp at hconv <;> obtain ⟨rfl, rfl⟩ := hconv
      case Trunc | Zext | Sext =>
        simp only [castVal, Inst.i2pSlice, i2pSliceCast]
        refine SS.of_memFree ((?_ : MemFree _).bind fun _ =>
          (MemFree.provRes_empty _ _).bind fun _ => MemFree.pure _)
        split
        · exact MemFree.valCast _ _ _ _ _
        · exact MemFree.valCast _ _ _ _ _
        · exact MemFree.illFormed _
      case Inttoptr =>
        refine SS.bind_eq (Q := fun _ t => AddrsOffSb sb t.addrs) (SS.castVal_inttoptr _ _ _ _)
          (fun s _ _ t hA h => (FVM.Fixes.run (Equiv.Ops.AddrsKeep.akeeps_castVal ..) h) ▸ hA)
          fun _ => ?_
        exact SS.bind_eq (Q := fun _ _ => True) (SS.provRes hE _ _) (fun _ _ _ _ _ _ => trivial)
          fun _ => SS.pure rfl
      case Ptrtoint =>
        refine SS.bind_eq (Q := fun _ t => AddrsOffSb sb t.addrs) (SS.castVal_ptrtoint _ _ _ hx)
          (fun s _ _ t hA h => (FVM.Fixes.run (Equiv.Ops.AddrsKeep.akeeps_castVal ..) h) ▸ hA)
          fun _ => ?_
        exact SS.bind_eq (Q := fun _ _ => True) (SS.provRes hE _ _) (fun _ _ _ _ _ _ => trivial)
          fun _ => SS.pure rfl
    | bitcastF hfp hT1 hT2 ha =>
      refine SS.bind_off (SS.opdEval (opdPlain_of_opdRel ha))
        (retsOff_opdEval hsb hE (opdPlain_of_opdRel ha)) fun x hx => ?_
      have hL := Equiv.Corr.fpBitcastL_of hfp hT1 hT2
      have hsl : Inst.i2pSlice fn fr.blk (.cast .bitcast {} src dst a) = {} := rfl
      rw [hsl]
      refine SS.of_memFree ((?_ : MemFree _).bind fun _ =>
          (MemFree.provRes_empty _ _).bind fun _ => MemFree.pure _)
      simp only [castVal]
      unfold Equiv.Corr.fpBitcastL at hL
      split at hL <;> first
        | (simp at hL; done)
        | (simp only [bitcastVal]; exact MemFree.bitcastLanes _ _ _)

/-- **The `.ops` piece**, with the cast arm closed. -/
theorem stepStrOn_ops_of : OpsStrOfStmt := stepStrOn_ops_of_cast opsCastArm

end Equiv.Whole.ArgvStrEq
