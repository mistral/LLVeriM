import LLVM2Lean.IR.Spec.Float.Pick

/-!
# The floating-point steps on integer operands, for every format

(docs: floating point, "NaNs"; program logic, "Floating point specifications")

What the per-format specs of `Spec/Float.lean` are instances of, the choice among candidates
being specified in `Spec/Float/Pick.lean`:

* for each step of `Sem/Float.lean` at a format with an implicit bit (`FTy.arith`), its equation on
  integer operands of the format's width: a `match` on the operands' definedness, then `pick`
  over the candidates (`fbinVal_eq`, …), or the value (`fcmpVal_eq`, the conversions to and from
  integers);
* without fast-math flags, on defined operands, the candidates are the value layer's
  (`fbinCands_none`: `FBinOp.bits`; `fpcastCands_none`: `FP.fpcast`; `fmaCands` is `FP.fma`'s),
  so the ∀-spec ranges over `FP.Res.cands`: a result that is not a NaN has its exact bits as its
  only candidate (`Spec.fbinVal_val_of`, …);
* loads of a format read its bits as an integer load (`Mem.load_fp`, `Mem.loadU_fp`); `select` on a defined `i1`
  is an `if` (`Spec.select_i1_val`);
* `llvm.fmuladd`: its results (`fmuladdRes`, the fused candidates then the unfused ones), and its
  ∀-specs over them (`Spec.fmuladdVal_of`, `Spec.fmuladdVal_val_of`), with the oracle counters left
  unspecified.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM
variable {w : Who}

/-! ## The steps -/

/-- The flags of a floating-point instruction without fast-math flags. -/
abbrev FFlags.none : FFlags := ⟨false, false, false⟩

/-- Without flags, the candidates of `op x y` are the value layer's. -/
theorem fbinCands_none (nd : NanDefault) (op : FBinOp) (f : FTy) (x y : BitVec f.width) :
    fbinCands nd op FFlags.none f x y = (op.bits nd f x y).cands := by
  have : fbinCands nd op FFlags.none f x y = ((op.bits nd f x y).cands ++ []).eraseDups := rfl
  rw [this, List.append_nil,
    eraseDups_of_nodup (by unfold FBinOp.bits; exact FP.nodup_ofCore ..)]

/-- Without flags, the candidates of `fptrunc`/`fpext` are the value layer's. -/
theorem fpcastCands_none (nd : NanDefault) (s d : FTy) (x : BitVec s.width) :
    fpcastCands nd FFlags.none s d x = (FP.fpcast nd s d x).cands := by
  have : fpcastCands nd FFlags.none s d x = ((FP.fpcast nd s d x).cands ++ []).eraseDups := rfl
  rw [this, List.append_nil,
    eraseDups_of_nodup (by unfold FP.fpcast; exact FP.nodup_ofCore ..)]

section Steps
variable (fp : FpCfg)

theorem fbinVal_eq {f : FTy} (hf : f.arith = true) (op : FBinOp) (fl : FFlags)
    (x y : PVal f.width) :
    fbinVal fp op fl f (.int f.width x) (.int f.width y) = (match x, y with
      | .val x, .val y => do return Val.int f.width (← pick fp (fbinCands fp.nan op fl f x y))
      | _, _ => do return Val.int f.width (← pick fp ([] : List (BitVec f.width))) : M Val) := by
  cases x <;> cases y <;>
    simp only [fbinVal, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Val.asInt_int, pure_bind]

/-- `fadd` … `frem` without flags: the value layer's candidates on defined operands. -/
theorem fbinVal_none_eq {f : FTy} (hf : f.arith = true) (op : FBinOp) (x y : PVal f.width) :
    fbinVal fp op FFlags.none f (.int f.width x) (.int f.width y) = (match x, y with
      | .val x, .val y => do return Val.int f.width (← pick fp (op.bits fp.nan f x y).cands)
      | _, _ => do return Val.int f.width (← pick fp ([] : List (BitVec f.width))) : M Val) := by
  rw [fbinVal_eq fp hf]; cases x <;> cases y <;> simp only [fbinCands_none]

theorem fnegVal_eq {f : FTy} (hf : f.arith = true) (fl : FFlags) (x : PVal f.width) :
    fnegVal fp fl f (.int f.width x) = (match x with
      | .val x => do return Val.int f.width (← pick fp (fnegCands fl f x))
      | .poison => do return Val.int f.width (← pick fp ([] : List (BitVec f.width))) : M Val) := by
  cases x <;> simp only [fnegVal, hf, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, Val.asInt_int, pure_bind]

/-- `fneg` without flags on a defined operand, at every format (`x86_fp80` included): the sign
flipped (`FP.fneg`), with no choice. -/
theorem fnegVal_none (f : FTy) (x : BitVec f.width) :
    fnegVal fp FFlags.none f (.int f.width (.val x)) =
      (do return Val.int f.width (← pick fp [FP.fneg x]) : M Val) := by
  simp only [fnegVal, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Val.asInt_int, pure_bind]
  rfl

theorem fcmpVal_eq {f : FTy} (hf : f.arith = true) (p : FCmpPred) (fl : FFlags)
    (x y : PVal f.width) :
    fcmpVal p fl f (.int f.width x) (.int f.width y) = (match x, y with
      | .val x, .val y => pure (Val.int 1 (PVal.poisonIf
          (fl.nnan && (FP.isNaN f x || FP.isNaN f y) || fl.ninf && (FP.isInf f x || FP.isInf f y))
          (BitVec.ofBool (p.bits f x y))))
      | _, _ => pure (Val.int 1 .poison) : M Val) := by
  cases x <;> cases y <;>
    simp only [fcmpVal, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Val.asInt_int,
      pure_bind] <;> rfl

/-- `fcmp` without `nnan`/`ninf` on defined operands: the predicate's value (`FCmpPred.bits`). -/
theorem fcmpVal_val {f : FTy} (hf : f.arith = true) (p : FCmpPred) (nsz : Bool)
    (x y : BitVec f.width) :
    fcmpVal p ⟨false, false, nsz⟩ f (.int f.width (.val x)) (.int f.width (.val y)) =
      pure (Val.int 1 (.val (BitVec.ofBool (p.bits f x y)))) := by
  rw [fcmpVal_eq hf]; rfl

theorem fpcastVal_eq {s d : FTy} (hs : s.arith = true) (hd : d.arith = true) {op : FCastOp}
    (hop : op = .fptrunc ∨ op = .fpext) (fl : FFlags) (nn : Bool) (x : PVal s.width) :
    fcastVal fp op fl nn (.fp s) (.fp d) (.int s.width x) = (match x with
      | .val x => do return Val.int d.width (← pick fp (fpcastCands fp.nan fl s d x))
      | .poison => do return Val.int d.width (← pick fp ([] : List (BitVec d.width))) : M Val) := by
  rcases hop with rfl | rfl <;> cases x <;>
    simp only [fcastVal, hs, hd, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Val.asInt_int, pure_bind]

/-- `fptrunc`/`fpext` without flags: the value layer's candidates on a defined operand. -/
theorem fpcastVal_none_eq {s d : FTy} (hs : s.arith = true) (hd : d.arith = true) {op : FCastOp}
    (hop : op = .fptrunc ∨ op = .fpext) (nn : Bool) (x : PVal s.width) :
    fcastVal fp op FFlags.none nn (.fp s) (.fp d) (.int s.width x) = (match x with
      | .val x => do return Val.int d.width (← pick fp (FP.fpcast fp.nan s d x).cands)
      | .poison => do return Val.int d.width (← pick fp ([] : List (BitVec d.width))) : M Val) := by
  rw [fpcastVal_eq fp hs hd hop]; cases x <;> simp only [fpcastCands_none]

theorem fptoiVal_eq {s : FTy} (hs : s.arith = true) {op : FCastOp}
    (hop : op = .fptoui ∨ op = .fptosi) (fl : FFlags) (nn : Bool) (w : Nat) (x : PVal s.width) :
    fcastVal fp op fl nn (.fp s) (.int w) (.int s.width x) = (match x with
      | .val x => match FP.fptoi (op == .fptosi) w s x with
        | some r => pure (Val.int w (.val r))
        | none => pure (Val.int w .poison)
      | .poison => pure (Val.int w .poison) : M Val) := by
  rcases hop with rfl | rfl <;> cases x <;>
    simp only [fcastVal, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Val.asInt_int,
      pure_bind] <;> split <;> simp_all

/-- `uitofp` without `nsz` (under which a zero result may take either sign). -/
theorem uitofpVal_eq {d : FTy} (hd : d.arith = true) (nnan ninf nn : Bool) (w : Nat)
    (x : PVal w) :
    fcastVal fp .uitofp ⟨nnan, ninf, false⟩ nn (.int w) (.fp d) (.int w x) = (match x with
      | .val x => pure (Val.int d.width (PVal.poisonIf
          (nn && x.msb || ninf && FP.isInf d (FP.itofp false d x)) (FP.itofp false d x)))
      | .poison => pure (Val.int d.width .poison) : M Val) := by
  cases x <;> cases nn <;>
    simp only [fcastVal, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Val.asInt_int,
      pure_bind] <;> rfl

/-- `sitofp` without `nsz` (under which a zero result may take either sign). -/
theorem sitofpVal_eq {d : FTy} (hd : d.arith = true) (nnan ninf nn : Bool) (w : Nat)
    (x : PVal w) :
    fcastVal fp .sitofp ⟨nnan, ninf, false⟩ nn (.int w) (.fp d) (.int w x) = (match x with
      | .val x => pure (Val.int d.width (PVal.poisonIf (ninf && FP.isInf d (FP.itofp true d x))
          (FP.itofp true d x)))
      | .poison => pure (Val.int d.width .poison) : M Val) := by
  cases x <;> cases nn <;>
    simp only [fcastVal, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Val.asInt_int,
      pure_bind] <;> rfl

theorem Intrinsic.exec_fma_mk (a b c : Val) (ps : List Ty) (t : Ty) (va : Bool)
    (cfg : SemCfg) :
    Intrinsic.exec .fma [a, b, c] ⟨ps, t, va⟩ cfg = fmaVal cfg.fp t a b c := rfl

theorem Intrinsic.exec_fmuladd_mk (a b c : Val) (ps : List Ty) (t : Ty) (va : Bool)
    (cfg : SemCfg) :
    Intrinsic.exec .fmuladd [a, b, c] ⟨ps, t, va⟩ cfg = fmuladdVal cfg.fp t a b c := rfl

theorem fmaVal_eq {f : FTy} (hf : f.arith = true) (x y z : PVal f.width) :
    fmaVal fp (.fp f) (.int f.width x) (.int f.width y) (.int f.width z) = (match x, y, z with
      | .val x, .val y, .val z => do return Val.int f.width (← pick fp (fmaCands fp.nan f x y z))
      | _, _, _ => do return Val.int f.width (← pick fp ([] : List (BitVec f.width))) : M Val) := by
  cases x <;> cases y <;> cases z <;>
    simp only [fmaVal, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Val.asInt_int, pure_bind]

end Steps

/-! ## Loads of a format -/

/-- A load of a format reads the bits of its width: the same bytes and decoding as an integer
load (`Mem.loadBytes`, `decode`). -/
theorem Mem.load_fp (m : Mem) (f : FTy) (q : PPtr) (a : Nat) :
    m.load (.fp f) q a = m.load (.int f.width) q a := by
  cases f <;> rfl

/-- The load's refusal reads a format's bytes as an integer of its width (every width is whole
bytes, so no excess bit decides a leaf). -/
theorem Fixed.loadRefusal_fp (fx : BlockId → Option Fixed) (f : FTy) (bs : List Byte) :
    Fixed.loadRefusal fx (.fp f) bs = Fixed.loadRefusal fx (.int f.width) bs := by
  cases f <;> simp [Fixed.loadRefusal, Bytes.unspecHit, Fixed.loadHidesAddr, Ty.leaves,
    Bytes.leafUnspec, Fixed.leafHidesAddr, FTy.width]

/-- A load of a format with its refusal is the integer load of its width with its refusal
(`Mem.load_fp`, `Fixed.loadRefusal_fp`). -/
theorem Mem.loadU_fp (m : Mem) (f : FTy) (q : PPtr) (a : Nat) :
    m.loadU (.fp f) q a = m.loadU (.int f.width) q a := by
  simp only [Mem.loadU, Fixed.loadRefusal_fp]
  cases f <;> rfl

/-! ## `select` on a defined condition -/

/-- **`select` on a defined `i1`**: an `if` on the condition, which `vcgen` splits, so that the
chosen arm reaches the next instruction as it is. A floating-point maximum (`fcmp` then `select`,
Clang's `a > b ? a : b`) then returns an operand, where `Spec.select_i1` gives a
`PVal.selectWith` term that the boundary check of a `ret` has no spec for. -/
@[spec high] theorem Spec.select_i1_val (t : Ty) (c : BitVec 1) (a b : Val)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (Val.select t (.int 1 (.val c)) a b : M Val)
      (wp (if c = 1#1 then pure a else pure b : M Val) Q E) Q E :=
  triple_of_eq (by
    simp only [Val.select, Val.select1, Val.asInt_int, PVal.selectWith, bind_pure_comp,
      map_pure]
    split <;> simp_all) Q E

/-! ## The specs on defined operands without flags, for every format -/

section ValSpecs
variable (fp : FpCfg) (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)

theorem Spec.fbinVal_val_of {f : FTy} (hf : f.arith = true) (op : FBinOp) (x y : BitVec f.width) :
    Triple (fbinVal fp op FFlags.none f (.int f.width (.val x)) (.int f.width (.val y)))
      (fun o s h => ∀ c ∈ (op.bits fp.nan f x y).cands, Q (.int f.width (.val c)) o
        (s.setTicks (pickTicks fp (op.bits fp.nan f x y).cands.length s.ticks)) h) Q E := by
  rw [fbinVal_eq fp hf]
  show Triple (do return Val.int f.width (← pick fp (fbinCands fp.nan op FFlags.none f x y)) :
    M Val) _ Q E
  rw [fbinCands_none]
  exact Spec.pick_ret_ne fp E Q (FP.Res.cands_ne_nil _) _

theorem Spec.fnegVal_val_of (f : FTy) (x : BitVec f.width) :
    Triple (fnegVal fp FFlags.none f (.int f.width (.val x)))
      (fun o s h => Q (.int f.width (.val (FP.fneg x))) o (s.setTicks (pickTicks fp 1 s.ticks)) h)
      Q E := by
  rw [fnegVal_none]
  exact ⟨fun o s h hq => (Spec.pick_ret_ne fp E Q (List.cons_ne_nil _ _) _).le_wp o s h
    (by simpa using hq)⟩

theorem Spec.fcmpVal_val_of {f : FTy} (hf : f.arith = true) (p : FCmpPred) (nsz : Bool)
    (x y : BitVec f.width) :
    Triple (fcmpVal p ⟨false, false, nsz⟩ f (.int f.width (.val x)) (.int f.width (.val y)))
      (Q (.int 1 (.val (BitVec.ofBool (p.bits f x y))))) Q E :=
  triple_of_eq_wp (fcmpVal_val hf p nsz x y) fun o s h hq => by rw [M.wp_pure]; exact hq

theorem Spec.fpcastVal_val_of {s d : FTy} (hs : s.arith = true) (hd : d.arith = true)
    {op : FCastOp} (hop : op = .fptrunc ∨ op = .fpext) (nn : Bool) (x : BitVec s.width) :
    Triple (fcastVal fp op FFlags.none nn (.fp s) (.fp d) (.int s.width (.val x)))
      (fun o st h => ∀ c ∈ (FP.fpcast fp.nan s d x).cands, Q (.int d.width (.val c)) o
        (st.setTicks (pickTicks fp (FP.fpcast fp.nan s d x).cands.length st.ticks)) h) Q E := by
  rw [fpcastVal_eq fp hs hd hop]
  show Triple (do return Val.int d.width (← pick fp (fpcastCands fp.nan FFlags.none s d x)) :
    M Val) _ Q E
  rw [fpcastCands_none]
  exact Spec.pick_ret_ne fp E Q (FP.Res.cands_ne_nil _) _

theorem Spec.uitofpVal_val_of {d : FTy} (hd : d.arith = true) (w : Nat) (x : BitVec w) :
    Triple (fcastVal fp .uitofp FFlags.none false (.int w) (.fp d) (.int w (.val x)))
      (Q (.int d.width (.val (FP.itofp false d x)))) Q E :=
  triple_of_eq_wp (uitofpVal_eq fp hd false false false w (.val x)) fun o s h hq => by
    rw [M.wp_pure]; exact hq

theorem Spec.sitofpVal_val_of {d : FTy} (hd : d.arith = true) (nn : Bool) (w : Nat)
    (x : BitVec w) :
    Triple (fcastVal fp .sitofp FFlags.none nn (.int w) (.fp d) (.int w (.val x)))
      (Q (.int d.width (.val (FP.itofp true d x)))) Q E :=
  triple_of_eq_wp (sitofpVal_eq fp hd false false nn w (.val x)) fun o s h hq => by
    rw [M.wp_pure]; exact hq

theorem Spec.fmaVal_val_of {f : FTy} (hf : f.arith = true) (x y z : BitVec f.width) :
    Triple (fmaVal fp (.fp f) (.int f.width (.val x)) (.int f.width (.val y))
        (.int f.width (.val z)))
      (fun o s h => ∀ c ∈ (FP.fma fp.nan f x y z).cands, Q (.int f.width (.val c)) o
        (s.setTicks (pickTicks fp (FP.fma fp.nan f x y z).cands.length s.ticks)) h) Q E := by
  rw [fmaVal_eq fp hf]
  exact Spec.pick_ret_ne fp E Q (FP.Res.cands_ne_nil _) _

end ValSpecs

/-! ## `llvm.fmuladd` -/

/-- The results `llvm.fmuladd` allows on operands `x y z`: the fused candidates, then the unfused
ones (`fmuladdVal`); poison if an operand is. -/
def fmuladdRes (nd : NanDefault) (f : FTy) :
    PVal f.width → PVal f.width → PVal f.width → List (PVal f.width)
  | .val x, .val y, .val z => (fmaCands nd f x y z ++ mulAddCands nd f x y z).map .val
  | _, _, _ => [.poison]

theorem mulAddCands_ne_nil (nd : NanDefault) (f : FTy) (x y z : BitVec f.width) :
    mulAddCands nd f x y z ≠ [] := by
  apply List.ne_nil_of_mem (a := (FBinOp.fadd.bits nd f (FBinOp.fmul.bits nd f x y).dflt z).dflt)
  simp only [mulAddCands, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨_, FP.Res.dflt_mem _, FP.Res.dflt_mem _⟩

/-- **`llvm.fmuladd` returns one of its results** (`fmuladdRes`): under `FpReads.several` without
a choice when the fused and unfused candidates agree, otherwise `either` of the two. -/
theorem fmuladdVal_retsIn (fp : FpCfg) {f : FTy} (hf : f.arith = true) (x y z : PVal f.width) :
    RetsIn (fmuladdVal fp (.fp f) (.int f.width x) (.int f.width y) (.int f.width z))
      ((fmuladdRes fp.nan f x y z).map (Val.int f.width)) := by
  have main : ∀ (F U : List (BitVec f.width)),
      (∀ r ∈ (if F = [] then [PVal.poison] else F.map PVal.val), r ∈ fmuladdRes fp.nan f x y z) →
      (∀ r ∈ (if U = [] then [PVal.poison] else U.map PVal.val), r ∈ fmuladdRes fp.nan f x y z) →
      RetsIn (if (fp.reads == .several && F == U) = true then
          (do return Val.int f.width (← pick fp U) : M Val)
        else FVM.either .int (do return Val.int f.width (← pick fp F))
          (do return Val.int f.width (← pick fp U)))
        ((fmuladdRes fp.nan f x y z).map (Val.int f.width)) := by
    intro F U hF hU
    split
    · exact (RetsIn.pick fp U |>.map (Val.int f.width)).mono fun r hr => by
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr; exact List.mem_map_of_mem (hU r' hr')
    · refine ((RetsIn.pick fp F |>.map (Val.int f.width)).either
        (RetsIn.pick fp U |>.map (Val.int f.width))).mono fun r hr => ?_
      rcases List.mem_append.mp hr with hr | hr <;> obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      · exact List.mem_map_of_mem (hF r' hr')
      · exact List.mem_map_of_mem (hU r' hr')
  cases x <;> cases y <;> cases z <;>
    simp only [fmuladdVal, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Val.asInt_int,
      pure_bind] <;> apply main <;> intro r hr <;>
    simp_all [fmuladdRes, fmaCands, FP.Res.cands_ne_nil, mulAddCands_ne_nil]

section FmulAddSpecs
variable (fp : FpCfg) (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)

/-- **`llvm.fmuladd`, a ∀-spec**: every result (`fmuladdRes`), at any oracle counters. -/
theorem Spec.fmuladdVal_of {f : FTy} (hf : f.arith = true) (x y z : PVal f.width) :
    Triple (fmuladdVal fp (.fp f) (.int f.width x) (.int f.width y) (.int f.width z))
      (fun o s h => ∀ r ∈ fmuladdRes fp.nan f x y z, ∀ t, Q (.int f.width r) o (s.setTicks t) h)
      Q E :=
  ⟨fun o s h hq => ((fmuladdVal_retsIn fp hf x y z).spec Q E).le_wp o s h fun r hr t => by
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr; exact hq r' hr' t⟩

/-- **`llvm.fmuladd` on defined operands**: every fused candidate (`FP.fma`), and every sum of a
candidate of the product with the addend (`fmul`, then `fadd`), at any oracle counters. -/
theorem Spec.fmuladdVal_val_of {f : FTy} (hf : f.arith = true) (x y z : BitVec f.width) :
    Triple (fmuladdVal fp (.fp f) (.int f.width (.val x)) (.int f.width (.val y))
        (.int f.width (.val z)))
      ((fun o s h => ∀ c ∈ (FP.fma fp.nan f x y z).cands, ∀ t,
          Q (.int f.width (.val c)) o (s.setTicks t) h) ⊓
        (fun o s h => ∀ p ∈ (FBinOp.fmul.bits fp.nan f x y).cands,
          ∀ c ∈ (FBinOp.fadd.bits fp.nan f p z).cands, ∀ t,
            Q (.int f.width (.val c)) o (s.setTicks t) h)) Q E :=
  ⟨fun o s h hq => by
    simp only [meet_apply_3] at hq
    refine (Spec.fmuladdVal_of fp Q E hf (.val x) (.val y) (.val z)).le_wp o s h fun r hr t => ?_
    simp only [fmuladdRes, fmaCands, mulAddCands, List.map_append, List.mem_append,
      List.mem_map, List.mem_eraseDups, List.mem_flatMap] at hr
    rcases hr with ⟨c, hc, rfl⟩ | ⟨c, ⟨p, hp, hc⟩, rfl⟩
    · exact hq.1 c hc t
    · exact hq.2 p hp c hc t⟩

end FmulAddSpecs

end LLVM2Lean.IR
