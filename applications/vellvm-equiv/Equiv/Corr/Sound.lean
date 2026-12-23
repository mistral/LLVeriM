import Equiv.Corr.Check

/-!
# Soundness of `corr?`

* `corr?_sound`: a pair that `corr?` accepts is in `Corr`. The witness inference (`inferWits`)
  needs no proof: `corrWith?_sound` holds for every witness.
* `Corr.entryCode`: `Corr` forces `entryCode?`, a necessary condition used to refute `Corr` in the
  mutation tests. It rests on the completeness of the instruction checkers (`code?_complete`).

Each checker is proved sound against its relation by structural recursion, leaves first.
-/

namespace Equiv.Corr
open Equiv.Bridge (tyRel? tyRel?_sound TyRel)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)

theorem zeroConst?_sound {t c} (h : zeroConst? t c = true) : ZeroConst t c := by
  unfold zeroConst? at h
  split at h <;> simp at h
  · subst h; exact .zero _
  · obtain ⟨rfl, rfl⟩ := h; exact .int _
  · subst h; exact .null _

theorem const?_sound {m dt e c} : const? m dt e c = true → ConstRel m dt e c := by
  apply const?.induct (motive_1 := fun dt e c => const? m dt e c = true → ConstRel m dt e c)
    (motive_2 := fun es cs => consts? m es cs = true → ConstsRel m es cs)
  all_goals intros
  all_goals simp_all [const?, consts?]
  case case1 h => obtain ⟨rfl, -⟩ := h; exact .int
  case case3 h => obtain ⟨⟨rfl, rfl⟩, -⟩ := h; exact .bool
  case case4 h => exact .undef (tyRel?_sound h)
  case case5 h => exact .poison (tyRel?_sound h)
  case case6 ht h => exact .zero (Equiv.Bridge.toTy?_eq_some_iff.mp ht) (zeroConst?_sound h)
  case case8 h => obtain ⟨rfl, rfl⟩ := h; exact .null
  case case9 h =>
    obtain ⟨⟨⟨⟨hf, rfl⟩, rfl⟩, rfl⟩, hk⟩ := h
    exact .fp hf hk
  case case11 h =>
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i fn hf; exact .func hf (by simpa using h)
    · simp at h
  case case12 h =>
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    split at h
    · rename_i gl hg; exact .global hg (by simpa using h)
    · simp at h
  case case13 h =>
    obtain ⟨⟨rfl, hi⟩, h⟩ := h
    split at h
    · rename_i dc hd; exact .decl hd (by simpa using h) hi
    · simp at h
  case case14 ih h => obtain ⟨rfl, -⟩ := h; exact .struct rfl ih
  case case15 ih h => obtain ⟨rfl, -⟩ := h; exact .packedStruct rfl ih
  case case16 ih h =>
    obtain ⟨⟨⟨⟨ht, hall⟩, hne⟩, hn⟩, -⟩ := h
    exact .array (tyRel?_sound ht) (fun x hx => hall x.1 x.2 hx) hne hn ih
  case case18 ih h =>
    obtain ⟨⟨⟨ht, hall⟩, hn⟩, -⟩ := h
    exact .cstring (tyRel?_sound ht) (fun x hx => hall x.1 x.2 hx) hn ih
  case case20 ih h =>
    obtain ⟨⟨⟨ht, hall⟩, hn⟩, -⟩ := h
    exact .vector (tyRel?_sound ht) (fun x hx => hall x.1 x.2 hx) hn ih
  case case22 ih h =>
    obtain ⟨⟨⟨⟨rfl, ht⟩, hn⟩, hne⟩, hall⟩ := h
    exact .splat (tyRel?_sound ht) hn hne (fun c hc => ih c (hall c hc))
  case case25 => exact .nil
  case case26 ih2 ih1 _ => exact .cons ih2 ih1

theorem opd?_sound {m sc dt e o} (h : opd? m sc dt e o = true) : OpdRel m sc dt e o := by
  unfold opd? at h
  split at h
  · exact .loc (by simpa using h)
  · exact .const (const?_sound h)
  · simp at h

theorem maskLane?_sound {x k} (h : maskLane? x k = true) : MaskLane x k := by
  unfold maskLane? at h
  split at h <;> simp at h
  · obtain ⟨⟨rfl, h⟩, hk⟩ := h; exact .int h hk
  · subst h; exact .undef
  · subst h; exact .poison

theorem maskLanes?_sound {xs ks} (h : maskLanes? xs ks = true) : MaskLanes xs ks := by
  induction xs generalizing ks with
  | nil => cases ks <;> simp [maskLanes?] at h; exact .nil
  | cons x xs ih =>
    cases ks with
    | nil => simp [maskLanes?] at h
    | cons k ks =>
      simp only [maskLanes?, Bool.and_eq_true] at h
      exact .cons (maskLane?_sound h.1) (ih h.2)

theorem mask?_sound {dt e mask} (h : mask? dt e mask = true) : MaskRel dt e mask := by
  unfold mask? at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .vector h.1 (maskLanes?_sound h.2)
    · simp only [decide_eq_true_eq] at h; subst h; exact .zero
    · simp only [decide_eq_true_eq] at h; subst h; exact .undef
    · simp only [decide_eq_true_eq] at h; subst h; exact .poison
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨h1, h2⟩ := h
        refine h2 ▸ .splat (fun h0 => ?_) (maskLane?_sound h1)
        rw [h0] at h2; simp at h2
      · simp at h
    · simp at h
  · simp at h

theorem gepIdxs?_sound {m sc es os} (h : gepIdxs? m sc es os = true) : GepIdxsRel m sc es os := by
  induction es generalizing os with
  | nil => cases os <;> simp [gepIdxs?] at h; exact .nil
  | cons x es ih =>
    obtain ⟨dt, e⟩ := x
    cases os with
    | nil => simp [gepIdxs?] at h
    | cons o os =>
      obtain ⟨w, o⟩ := o
      simp only [gepIdxs?] at h
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        exact .cons (opd?_sound h1) (ih h2)
      · simp at h

theorem fexpInst?_sound {m sc e i} (h : fexpInst? m sc e i = true) : ExpInstRel m sc e i := by
  unfold fexpInst? at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨ho, hf⟩, hok⟩, rfl⟩, hc⟩, h1⟩, h2⟩ := h
      refine .fbin ho hf hok (fun hn => ?_) (opd?_sound h1) (opd?_sound h2)
      rcases hc with hc | hc
      · rw [hn] at hc; exact absurd hc (by decide)
      · exact hc
    · simp at h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hf, hok⟩, rfl⟩, h1⟩ := h
      exact .fneg hf hok (opd?_sound h1)
    · simp at h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, hf⟩, hok⟩, rfl⟩, h1⟩, h2⟩ := h
      exact .fcmp hf hok (opd?_sound h1) (opd?_sound h2)
    · simp at h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hok⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h1⟩ := h
      exact .fpext hok (opd?_sound h1)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hok⟩, hc⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h1⟩ := h
      exact .fptrunc hok hc (opd?_sound h1)
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.map_eq_some_iff] at h
        obtain ⟨⟨⟨⟨⟨ho, ⟨f, hf, rfl⟩⟩, rfl⟩, rfl⟩, rfl⟩, h1⟩ := h
        exact .fptoi ho hf (opd?_sound h1)
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.map_eq_some_iff] at h
        obtain ⟨⟨⟨⟨ho, ⟨f, hf, rfl⟩⟩, rfl⟩, rfl⟩, h1⟩ := h
        exact .itofp ho hf (opd?_sound h1)
      · simp at h
  · simp at h

theorem expInst?_sound {m sc e i} (h : expInst? m sc e i = true) : ExpInstRel m sc e i := by
  unfold expInst? at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
      exact .bin (opd?_sound h1) (opd?_sound h2)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
      exact .vbin (opd?_sound h1) (opd?_sound h2)
    · simp at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, ht⟩, h1⟩, h2⟩ := h
    exact .icmp (tyRel?_sound ht) (opd?_sound h1) (opd?_sound h2)
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hc, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨⟨⟨⟨rfl, hb⟩, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩
    · exact .cast hc (tyRel?_sound h1) (tyRel?_sound h2) (opd?_sound h3)
    · exact .bitcastF hb (tyRel?_sound h1) (tyRel?_sound h2) (opd?_sound h3)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact .select (tyRel?_sound h1) (tyRel?_sound h2) (opd?_sound h3) (opd?_sound h4) (opd?_sound h5)
  · simp only [Bool.and_eq_true] at h
    exact .freeze (tyRel?_sound h.1) (opd?_sound h.2)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact .extractValue (tyRel?_sound h1) (opd?_sound h2) h3
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact .insertValue (tyRel?_sound h1) (tyRel?_sound h2) (opd?_sound h3) (opd?_sound h4) h5
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
      exact .extractElement (tyRel?_sound h1) (opd?_sound h2) (opd?_sound h3)
    · simp at h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
      exact .insertElement (tyRel?_sound h1) (tyRel?_sound h2) (opd?_sound h3) (opd?_sound h4)
        (opd?_sound h5)
    · simp at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact .shuffleVector (tyRel?_sound h1) (opd?_sound h2) (opd?_sound h3) (mask?_sound h4)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩ := h
    exact .gep (tyRel?_sound h1) (opd?_sound h2) (gepIdxs?_sound h3)
  · exact fexpInst?_sound h

theorem args?_sound {m sc cps as cs} (h : args? m sc cps as cs = true) : ArgsRel m sc cps as cs := by
  induction as generalizing cps cs with
  | nil => cases cs <;> simp [args?] at h; exact .nil
  | cons a as ih =>
    obtain ⟨⟨dt, e⟩, pas⟩ := a
    cases cs with
    | nil => simp [args?] at h
    | cons c cs =>
      simp only [args?, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      exact .cons (pSplit?_sound h1) h2 (tyRel?_sound h3) (opd?_sound h4) (ih h5)

theorem callee?_sound {m s c} (h : callee? m s c = true) : CalleeRel m s c := by
  unfold callee? at h
  split at h
  · split at h
    · rename_i fn hfn; exact .defined hfn (by simpa using h)
    · simp at h
  · split at h
    · rename_i dc hdc; exact .external hdc (by simpa using h)
    · simp at h
  · exact .intrinsic (by simpa using h)
  · simp at h

open Equiv.Bridge (tyRel?_sound) in
theorem callTy?_sound {dt c} (h : callTy? dt c = true) : CallTyRel dt c := by
  unfold callTy? at h; unfold CallTyRel
  cases hv : c.fty.varargs <;> simp only [hv, if_true, if_false, Bool.false_eq_true] at h ⊢
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨tyRel?_sound h.1, h.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, hd⟩, hl⟩, hp⟩ := h
    refine ⟨?_, hd, hl, hp⟩
    revert hc; cases c.callee <;> simp

theorem call?_sound {m sc md dt f args anns obs c} (h : call? m sc md dt f args anns obs c = true) :
    CallRel m sc md dt f args anns obs c := by
  unfold call? at h
  split at h
  · rename_i s
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Option.isNone_iff_eq_none,
      and_assoc] at h
    obtain ⟨hi, hf, hr, ha, ho, hcc, hcc', hfa, hra, hmd, hmd', htl⟩ := h
    exact ⟨s, rfl, hi, callee?_sound hf, callTy?_sound hr, args?_sound ha,
      ho, hcc, hcc', hfa, pSplit?_sound hra, hmd, hmd', htl⟩
  · simp at h

theorem align?_sound {anns dflts a} (h : align? anns dflts a = true) : AlignRel anns dflts a := by
  unfold align? at h; unfold AlignRel
  split at h <;> simp_all

theorem count?_sound {m sc c cw o} (h : count? m sc c cw o = true) : CountRel m sc c cw o := by
  unfold count? at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h; exact .none
    · simp at h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h; exact .some (opd?_sound h)
    · simp at h

theorem inst?_sound {m sc id ins md i} (h : inst? m sc id ins md i = true) : InstRel m sc id ins md i := by
  unfold inst? at h
  split at h
  · exact .op (expInst?_sound h)
  · exact .call (call?_sound h)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩ := h
    exact .alloca (tyRel?_sound h1) h2 (count?_sound h3) (align?_sound h4)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    exact .load (tyRel?_sound h1) h2 (opd?_sound h3) (align?_sound h4) h5
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, rfl⟩, rfl⟩, rfl⟩ := h
    exact .store (tyRel?_sound h1) h2 (opd?_sound h3) (opd?_sound h4) (align?_sound h5)
  · simp at h

theorem code?_sound {m sc code is} (h : code? m sc code is = true) : CodeRel m sc code is := by
  induction code generalizing sc is with
  | nil => cases is <;> simp [code?] at h; exact .nil
  | cons a code ih =>
    obtain ⟨⟨id, ins⟩, md⟩ := a
    cases is with
    | nil => simp [code?] at h
    | cons i is =>
      simp only [code?, Bool.and_eq_true] at h
      exact .cons (inst?_sound h.1.1) h.1.2 (ih h.2)

theorem phiArgs?_sound {m sc src phis os} (h : phiArgs? m sc src phis os = true) :
    PhiArgsRel m sc src phis os := by
  induction phis generalizing os with
  | nil => cases os <;> simp [phiArgs?] at h; exact .nil
  | cons a phis ih =>
    obtain ⟨⟨x, ⟨fm, dt, ins⟩⟩, md⟩ := a
    cases os with
    | nil => simp [phiArgs?] at h
    | cons o os =>
      simp only [phiArgs?, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h3⟩, h2⟩ := h
      split at h1
      · rename_i e he
        refine .cons he (opd?_sound h1) (fun e' he' => ?_) (ih h2)
        have := List.all_eq_true.1 h3 _ he'
        simpa using opd?_sound (by simpa using this)
      · simp at h1

theorem jump?_sound {m bs w sc src tgt j} (h : jump? m bs w sc src tgt j = true) :
    JumpRel m bs w sc src tgt j := by
  unfold jump? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · rename_i b hb; exact ⟨b, hb, phiArgs?_sound h3⟩
  · simp at h3

theorem cases?_sound {m bs wt sc src sz brs cs} (h : cases? m bs wt sc src sz sz.toNat brs cs = true) :
    CasesRel m bs wt sc src sz brs cs := by
  induction brs generalizing cs with
  | nil => cases cs <;> simp [cases?] at h; exact .nil
  | cons a brs ih =>
    obtain ⟨⟨sz', x⟩, tgt⟩ := a
    cases cs with
    | nil => simp [cases?] at h
    | cons c cs =>
      obtain ⟨k, j⟩ := c
      simp only [cases?, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
      exact .cons (jump?_sound h1) (ih h2)

theorem term?_sound {m bs w sc src ret t t'} (h : term? m bs w sc src ret t t' = true) :
    TermRel m bs w sc src ret t t' := by
  unfold term? at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact .ret (tyRel?_sound h.1) (opd?_sound h.2)
  · exact .retVoid (by simpa using h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    exact .condBr (opd?_sound h1) (jump?_sound h2) (jump?_sound h3)
  · exact .br (jump?_sound h)
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
      exact .switch (opd?_sound h1) (jump?_sound h2) (cases?_sound h3)
    · simp at h
  · exact .unreachable
  · simp at h

theorem phiParams?_sound {phis ts} (h : phiParams? phis ts = true) : PhiParamsRel phis ts := by
  induction phis generalizing ts with
  | nil => cases ts <;> simp [phiParams?] at h; exact .nil
  | cons a phis ih =>
    obtain ⟨⟨x, ⟨fm, dt, ins⟩⟩, md⟩ := a
    cases ts with
    | nil => simp [phiParams?] at h
    | cons t ts =>
      simp only [phiParams?, Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .cons (tyRel?_sound h1) (ih h2)

theorem check_ok {b : Bool} {msg : String} (h : check b msg = .ok ()) : b = true := by
  unfold check at h; split at h <;> simp_all

theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem head?_sound {w args l vb b sc0} (h : head? w args l vb b = .ok sc0) :
    if l = 0 then
        b.idom = none ∧ b.inherit = 0 ∧ vb.blk_phis = [] ∧ b.params.length = args.length ∧
        sc0 = args.map some
      else
        ∃ d dsc, b.idom = some d ∧ d < l ∧ w.scopes[d]? = some dsc ∧
          PhiParamsRel vb.blk_phis b.params ∧
          sc0 = dsc.take b.inherit ++ (phiIds vb.blk_phis).map some := by
  unfold head? at h
  split at h
  · rename_i hl
    simp only [hl, ite_true]
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨_, h3, h⟩ := bind_ok h
    have h1 := check_ok h1; have h2 := check_ok h2; have h3 := check_ok h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h1 h2 h3
    cases h
    exact ⟨h1.1, h1.2, h2, h3, rfl⟩
  · rename_i hl
    simp only [hl, ite_false]
    split at h
    · cases h
    · rename_i d hd
      obtain ⟨_, h1, h⟩ := bind_ok h
      split at h
      · cases h
      · rename_i dsc hdsc
        obtain ⟨_, h2, h⟩ := bind_ok h
        cases h
        exact ⟨d, dsc, hd, by simpa using check_ok h1, hdsc, phiParams?_sound (check_ok h2), rfl⟩

theorem block?_sound {m bs w args ret l vb b} (h : block? m bs w args ret l vb b = .ok ()) :
    BlockRel m bs w args ret l vb b := by
  unfold block? at h
  obtain ⟨sc0, h0, h⟩ := bind_ok h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, h1', h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  exact ⟨sc0, head?_sound h0, by simpa using check_ok h1, check_ok h1', code?_sound (check_ok h2),
    by simpa using check_ok h3, term?_sound (check_ok h)⟩

theorem blocks?_sound {m d w ret} : ∀ {l bks}, blocks? m d w ret l bks = .ok () →
    ∀ (i : Nat) (b : LLVM2Lean.IR.Block), bks[i]? = some b →
    ∃ bid vb, w.labels[l + i]? = some bid ∧ findBlock bid d.df_instrs.blks = some vb ∧
      BlockRel m d.df_instrs.blks w d.df_args ret (l + i) vb b
  | _, [], _, _, _, hb => by simp at hb
  | l, b :: bks, h, i, b', hb => by
    unfold blocks? at h
    split at h
    · cases h
    · rename_i bid hbid
      split at h
      · cases h
      · rename_i vb hvb
        split at h
        · cases h
        · rename_i hblk
          cases i with
          | zero =>
            simp at hb; subst hb
            exact ⟨bid, vb, hbid, hvb, block?_sound hblk⟩
          | succ i =>
            have := blocks?_sound h i b' (by simpa using hb)
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem func?_sound {m w d fn} (h : func? m w d fn = .ok ()) : FuncRel m w d fn := by
  unfold func? at h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  obtain ⟨_, h4, h⟩ := bind_ok h
  obtain ⟨_, h5, h⟩ := bind_ok h
  obtain ⟨_, h6, h⟩ := bind_ok h
  obtain ⟨_, h7, h⟩ := bind_ok h
  obtain ⟨_, h8, h⟩ := bind_ok h
  obtain ⟨_, h9, h⟩ := bind_ok h
  obtain ⟨_, h10, h⟩ := bind_ok h
  obtain ⟨_, h11, h⟩ := bind_ok h
  obtain ⟨_, h12, h⟩ := bind_ok h
  have h12 := of_decide_eq_true (check_ok h12)
  have h1 := check_ok h1; have h2 := check_ok h2; have h3 := check_ok h3; have h4 := check_ok h4
  have h5 := check_ok h5; have h6 := check_ok h6; have h7 := check_ok h7; have h8 := check_ok h8
  have h9 := check_ok h9; have h10 := check_ok h10; have h11 := check_ok h11
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h6 h7 h8 h9 h10 h11
  refine ⟨h1, h2.1, h2.2, h3, paramsAttrs?_iff.1 h4, h5, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2,
    h9, h10, h11, h12, ?_⟩
  · intro l b hb
    have := blocks?_sound h l b (by simpa using hb)
    simpa using this

theorem funcs?_sound {m} : ∀ {ds fns ws}, funcs? m ds fns ws = .ok () →
    Forall3 (fun d fn w => FuncRel m w d fn) ds fns ws
  | [], [], [], _ => .nil
  | d :: ds, fn :: fns, w :: ws, h => by
    unfold funcs? at h
    split at h
    · cases h
    · rename_i hf; exact .cons (func?_sound hf) (funcs?_sound h)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [funcs?] at h

theorem loop?_sound {ws p m} (h : loop? ws p m = true) : LoopRel ws p m := by
  unfold loop? at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  refine ⟨fun k l hkl => ?_, fun k hd hk => ?_⟩
  · have h1 := h.1 (k, l) hkl
    simp only at h1
    split at h1
    · rename_i d w hd hw
      split at h1
      · rename_i bid hb
        split at h1
        · rename_i vb hvb
          exact ⟨d, w, bid, vb, hd, hw, hb, hvb, by simpa using h1⟩
        · cases h1
      · cases h1
    · cases h1
  · obtain ⟨⟨k', l⟩, hm, hk'⟩ := h.2 (k, hd) hk
    simp only at hk'
    exact ⟨l, hk' ▸ hm⟩

theorem global?_sound {m g gl} (h : global? m g gl = true) : GlobalRel m g gl := by
  unfold global? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc] at h
  obtain ⟨hn, ht, hc, ha, he, hi, han, hal, hu, hs, hk, hsec, hodr⟩ := h
  refine ⟨hn, tyRel?_sound ht, hc, ha, he, ?_, han, ?_, hu, hs, hk, hsec, hodr⟩
  · split at hi
    · rename_i e c he' hc'; exact ⟨e, c, he', hc', const?_sound hi⟩
    · simp at hi
  · split at hal
    · rename_i x hx
      rw [hx]
      split at hal
      · rename_i a ha'; exact ⟨a, ha', by simpa using hal⟩
      · simp at hal
    · rename_i hx
      rw [hx]; simpa using hal

theorem globals?_sound {m} : ∀ {gs gls}, globals? m gs gls = .ok () → Forall2 (GlobalRel m) gs gls
  | [], [], _ => .nil
  | g :: gs, gl :: gls, h => by
    unfold globals? at h
    split at h
    · rename_i hg; exact .cons (global?_sound hg) (globals?_sound h)
    · cases h
  | [], _ :: _, h | _ :: _, [], h => by simp [globals?] at h

theorem decl?_sound {vd dc} (h : decl? vd dc = true) : DeclRel vd dc := by
  unfold decl? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_iff,
    Option.isNone_iff_eq_none, and_assoc] at h
  obtain ⟨hn, h1, h2, h5, h7, h8, h9⟩ := h
  exact ⟨hn, h1, paramsAttrs?_iff.1 h2, h5, h7, h8, h9⟩

theorem decls?_sound : ∀ {vds dcs}, decls? vds dcs = .ok () → Forall2 DeclRel vds dcs
  | [], [], _ => .nil
  | vd :: vds, dc :: dcs, h => by
    unfold decls? at h
    split at h
    · rename_i hd; exact .cons (decl?_sound hd) (decls?_sound h)
    · cases h
  | [], _ :: _, h | _ :: _, [], h => by simp [decls?] at h

theorem corrWith?_sound {ws p m} (h : corrWith? ws p m = .ok ()) : CorrWith ws p m := by
  unfold corrWith? at h
  obtain ⟨_, h0, h⟩ := bind_ok h
  obtain ⟨_, ht, h⟩ := bind_ok h
  obtain ⟨_, hg, h⟩ := bind_ok h
  obtain ⟨_, hl, h⟩ := bind_ok h
  obtain ⟨_, hd, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  obtain ⟨_, h4, h⟩ := bind_ok h
  obtain ⟨_, hk, h⟩ := bind_ok h
  have hl := check_ok hl; have h3 := check_ok h3; have h4 := check_ok h4; have hk := check_ok hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl h3 h4 hk
  obtain ⟨_, h5, h⟩ := bind_ok h
  exact ⟨check_ok h0, by simpa using check_ok ht, globals?_sound hg, hl.1, hl.2, decls?_sound hd,
    h3, h4, hk, funcs?_sound h5, loop?_sound (check_ok h)⟩

theorem corr?_sound {p m} (h : corr? p m = .ok ()) : Corr p m := by
  unfold corr? at h
  obtain ⟨ws, _, h⟩ := bind_ok h
  exact ⟨ws, corrWith?_sound h⟩

theorem corr?_sound' {p m} (h : (corr? p m).toBool = true) : Corr p m := by
  apply corr?_sound
  revert h
  cases corr? p m <;> simp [Except.toBool]

/-! ## Completeness of the instruction checkers (for `Corr.entryCode`) -/

open Equiv.Bridge (tyRel?_complete) in
theorem zeroConst?_complete {t c} (h : ZeroConst t c) : zeroConst? t c = true := by
  cases h <;> simp [zeroConst?]

open Equiv.Bridge (tyRel?_complete) in
mutual
theorem const?_complete {m dt e c} : ConstRel m dt e c → const? m dt e c = true
  | .int => by simp [const?]
  | .bool => by simp [const?]
  | .undef h => by simpa [const?] using tyRel?_complete h
  | .poison h => by simpa [const?] using tyRel?_complete h
  | .zero ht hz => by simp [const?, Equiv.Bridge.toTy?_eq_some_iff.mpr ht, zeroConst?_complete hz]
  | .null => by simp [const?]
  | .fp hf hk => by simp [const?, hf, hk]
  | .func hf hn => by simp [const?, hf, hn]
  | .global hg hn => by simp [const?, hg, hn]
  | .decl hd hn hi => by simp [const?, hd, hn, hi]
  | .struct rfl h => by simp [const?, consts?_complete h]
  | .packedStruct rfl h => by simp [const?, consts?_complete h]
  | .array ht hall hne hn h => by
    simp [const?, tyRel?_complete ht, hne, hn, consts?_complete h]
    exact fun a b hab => hall _ hab
  | .cstring ht hall hn h => by
    simp [const?, tyRel?_complete ht, hn, consts?_complete h]
    exact fun a b hab => hall _ hab
  | .vector ht hall hn h => by
    simp [const?, tyRel?_complete ht, hn, consts?_complete h]
    exact fun a b hab => hall _ hab
  | .splat ht hn hne hall => by
    simp only [const?, decide_true, Bool.true_and, tyRel?_complete ht, hn, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
    exact ⟨hne, fun c hc => const?_complete (hall c hc)⟩
theorem consts?_complete {m es cs} : ConstsRel m es cs → consts? m es cs = true
  | .nil => rfl
  | .cons h1 h2 => by simp [consts?, const?_complete h1, consts?_complete h2]
end

theorem opd?_complete {m sc dt e o} (h : OpdRel m sc dt e o) : opd? m sc dt e o = true := by
  cases h with
  | loc h => simpa [opd?] using h
  | const h =>
    have := const?_complete h
    unfold opd?; split
    · contradiction
    · rename_i hc; cases hc; exact this
    · simp_all

theorem maskLane?_complete {x k} (h : MaskLane x k) : maskLane? x k = true := by
  cases h <;> simp_all [maskLane?]

theorem maskLanes?_complete {xs ks} (h : MaskLanes xs ks) : maskLanes? xs ks = true := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => simp [maskLanes?, maskLane?_complete h1, ih]

theorem mask?_complete {dt e mask} (h : MaskRel dt e mask) : mask? dt e mask = true := by
  cases h with
  | vector hn h => simp [mask?, hn, maskLanes?_complete h]
  | zero => simp [mask?]
  | undef => simp [mask?]
  | poison => simp [mask?]
  | splat hn h =>
    rename_i n x k
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [mask?, hj, List.replicate_succ, maskLane?_complete h]

theorem gepIdxs?_complete {m sc es os} (h : GepIdxsRel m sc es os) : gepIdxs? m sc es os = true := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => simp [gepIdxs?, opd?_complete h1, ih]

open Equiv.Bridge (tyRel?_complete) in
theorem expInst?_complete {m sc e i} (h : ExpInstRel m sc e i) : expInst? m sc e i = true := by
  cases h with
  | bin h1 h2 => simp [expInst?, opd?_complete h1, opd?_complete h2]
  | icmp ht h1 h2 => simp [expInst?, tyRel?_complete ht, opd?_complete h1, opd?_complete h2]
  | cast hc h1 h2 h3 => simp [expInst?, hc, tyRel?_complete h1, tyRel?_complete h2, opd?_complete h3]
  | select h1 h2 h3 h4 h5 =>
    simp [expInst?, tyRel?_complete h1, tyRel?_complete h2, opd?_complete h3, opd?_complete h4,
      opd?_complete h5]
  | freeze ht h => simp [expInst?, tyRel?_complete ht, opd?_complete h]
  | vbin h1 h2 => simp [expInst?, opd?_complete h1, opd?_complete h2]
  | extractValue ht h hi => simp [expInst?, tyRel?_complete ht, opd?_complete h, hi]
  | insertValue h1 h2 h3 h4 hi =>
    simp [expInst?, tyRel?_complete h1, tyRel?_complete h2, opd?_complete h3, opd?_complete h4, hi]
  | extractElement ht h1 h2 => simp [expInst?, tyRel?_complete ht, opd?_complete h1, opd?_complete h2]
  | insertElement h1 h2 h3 h4 h5 =>
    simp [expInst?, tyRel?_complete h1, tyRel?_complete h2, opd?_complete h3, opd?_complete h4,
      opd?_complete h5]
  | shuffleVector ht h1 h2 hm =>
    simp [expInst?, tyRel?_complete ht, opd?_complete h1, opd?_complete h2, mask?_complete hm]
  | gep ht hb hi => simp [expInst?, tyRel?_complete ht, opd?_complete hb, gepIdxs?_complete hi]
  | fbin ho hf hok hc h1 h2 =>
    rename_i fm _ _ _ _ _ _ _ cs
    simp only [expInst?, fexpInst?, ho, hf, hok, opd?_complete h1, opd?_complete h2, decide_true,
      Bool.and_true, Bool.true_and, Bool.or_eq_true, List.isEmpty_iff]
    cases hm : fm.contains .Contract
    · exact .inr (hc hm)
    · exact .inl rfl
  | fneg hf hok h1 => simp [expInst?, fexpInst?, hf, hok, opd?_complete h1]
  | fcmp hf hok h1 h2 => simp [expInst?, fexpInst?, hf, hok, opd?_complete h1, opd?_complete h2]
  | fpext hok h1 => simp [expInst?, fexpInst?, hok, opd?_complete h1]
  | fptrunc hok hc h1 =>
    simp only [expInst?, fexpInst?, hok, hc, opd?_complete h1]
    first | rfl | decide | simp | (intro hm; have := List.elem_eq_true_of_mem hm; simp_all)
  | fptoi ho hf h1 =>
    rename_i c _ _ _ _ _ _
    cases c <;> simp_all [expInst?, fexpInst?, fptoiTr, opd?_complete h1]
  | itofp ho hf h1 =>
    rename_i c _ _ _ _ _ _ _
    cases c <;> simp_all [expInst?, fexpInst?, itofpTr, opd?_complete h1]
  | bitcastF hb h1 h2 h3 =>
    simp [expInst?, hb, tyRel?_complete h1, tyRel?_complete h2, opd?_complete h3]

open Equiv.Bridge (tyRel?_complete) in
theorem args?_complete {m sc cps as cs} (h : ArgsRel m sc cps as cs) :
    args? m sc cps as cs = true := by
  induction h with
  | nil => rfl
  | cons h1 h2 h3 h4 _ ih =>
    simp only [args?, pSplit?_complete h1, h2, tyRel?_complete h3, opd?_complete h4, ih,
      Bool.not_false, Bool.and_self]

open Equiv.Bridge (tyRel?_complete) in
theorem callee?_complete {m s c} (h : CalleeRel m s c) : callee? m s c = true := by
  cases h with
  | defined hf hn => simp [callee?, hf, hn]
  | external hd hn => simp [callee?, hd, hn]
  | intrinsic hi => simp [callee?, hi]

open Equiv.Bridge (tyRel?_complete) in
theorem callTy?_complete {dt c} (h : CallTyRel dt c) : callTy? dt c = true := by
  unfold CallTyRel at h; unfold callTy?
  cases hv : c.fty.varargs <;> simp only [hv, if_true, if_false, Bool.false_eq_true] at h ⊢
  · simp [tyRel?_complete h.1, h.2]
  · obtain ⟨⟨d, hd⟩, h1, h2, h3⟩ := h
    simp [hd, h1, h2, h3]

open Equiv.Bridge (tyRel?_complete) in
theorem call?_complete {m sc md dt f args anns obs c} (h : CallRel m sc md dt f args anns obs c) :
    call? m sc md dt f args anns obs c = true := by
  obtain ⟨s, rfl, hi, hc, hr, ha, ho, hcc, hcc', hfa, hra, hmd,
    hmd', htl⟩ := h
  subst ho
  simp [call?, callee?_complete hc, hi, callTy?_complete hr, args?_complete ha, hcc, hcc',
    show fnAttrs? _ _ _ _ = true from hfa, pSplit?_complete hra, hmd, hmd', htl]

theorem align?_complete {anns dflts a} (h : AlignRel anns dflts a) : align? anns dflts a = true := by
  unfold AlignRel at h; unfold align?
  split <;> simp_all

theorem count?_complete {m sc c cw o} (h : CountRel m sc c cw o) : count? m sc c cw o = true := by
  cases h with
  | none => simp [count?]
  | some h => simp [count?, opd?_complete h]

open Equiv.Bridge (tyRel?_complete) in
theorem inst?_complete {m sc id ins md i} (h : InstRel m sc id ins md i) : inst? m sc id ins md i = true := by
  cases h with
  | op h => simpa [inst?] using expInst?_complete h
  | call h => simpa [inst?] using call?_complete h
  | alloca ht ha hc hal =>
    simp [inst?, tyRel?_complete ht, ha, count?_complete hc, align?_complete hal]
  | load ht ha hp hal hmd =>
    simp [inst?, tyRel?_complete ht, ha, opd?_complete hp, align?_complete hal, hmd]
  | store ht ha hv hp hal =>
    simp [inst?, tyRel?_complete ht, ha, opd?_complete hv, opd?_complete hp, align?_complete hal]

theorem code?_complete {m sc code is} (h : CodeRel m sc code is) : code? m sc code is = true := by
  induction h with
  | nil => rfl
  | cons h1 h2 _ ih => simp [code?, inst?_complete h1, h2, ih]

/-- `Corr` gives `m.unnamedFns` from Vellvm's annotations (`unnamedFnIds`). -/
theorem Corr.unnamedFns {p : VProg} {m : LLVM2Lean.IR.Module} (h : Corr p m) :
    m.unnamedFns = unnamedFnIds p.m_definitions := by
  obtain ⟨ws, -, -, -, -, -, -, -, hu, -⟩ := h
  exact hu

/-- `Corr` forces the entry blocks' instructions to be related (`entryCode?`). -/
theorem Corr.entryCode {p : VProg} {m : LLVM2Lean.IR.Module} (h : Corr p m) :
    entryCode? p m = true := by
  obtain ⟨ws, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  unfold entryCode?
  generalize p.m_definitions = ds at h
  generalize m.funcs.toList = fns at h
  induction h with
  | nil => rfl
  | @cons d fn w ds fns ws hf _ ih =>
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    split
    · rename_i vb b hvb hb
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h0, -, -, -, hbl⟩ := hf
      obtain ⟨bid, vb', hl, hvb', sc0, hhead, -, -, hcode, -⟩ := hbl 0 b hb
      rw [h0] at hl; cases hl
      rw [hvb] at hvb'; cases hvb'
      simp only [ite_true] at hhead
      obtain ⟨-, -, -, -, rfl⟩ := hhead
      exact code?_complete hcode
    · rfl

/-! ## The entry block's edges (`Corr.entryTerm`) -/

theorem phiArgs?_complete {m sc src phis os} (h : PhiArgsRel m sc src phis os) :
    phiArgs? m sc src phis os = true := by
  induction h with
  | nil => rfl
  | cons he ho hall _ ih =>
    simp only [phiArgs?, he, opd?_complete ho, ih, Bool.and_true, Bool.true_and]
    exact List.all_eq_true.2 fun ⟨s, e'⟩ hm => by
      by_cases hs : s = src
      · subst hs; simp [opd?_complete (hall e' hm)]
      · simp [hs]

theorem JumpRel.jumpArgs {m bs w sc src tgt j} (h : JumpRel m bs w sc src tgt j) :
    jumpArgs? m bs sc src tgt j = true := by
  obtain ⟨-, -, b, hb, hp⟩ := h
  simp [jumpArgs?, hb, phiArgs?_complete hp]

open Equiv.Bridge (tyRel?_complete) in
theorem TermRel.termArgs {m bs w sc src ret t t'} (h : TermRel m bs w sc src ret t t') :
    termArgs? m bs sc src ret t t' = true := by
  cases h with
  | ret ht ho => simp [termArgs?, tyRel?_complete ht, opd?_complete ho]
  | retVoid h => simp [termArgs?, h]
  | condBr hc h1 h2 => simp [termArgs?, opd?_complete hc, h1.jumpArgs, h2.jumpArgs]
  | br h => simpa [termArgs?] using h.jumpArgs
  | switch hc hd _ => simp [termArgs?, opd?_complete hc, hd.jumpArgs]
  | unreachable => rfl

/-- `Corr` forces the entry blocks' terminators to be related, up to the labels of their jumps
(`entryTerm?`). -/
theorem Corr.entryTerm {p : VProg} {m : LLVM2Lean.IR.Module} (h : Corr p m) :
    entryTerm? p m = true := by
  obtain ⟨ws, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  unfold entryTerm?
  generalize p.m_definitions = ds at h
  generalize m.funcs.toList = fns at h
  induction h with
  | nil => rfl
  | @cons d fn w ds fns ws hf _ ih =>
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    split
    · rename_i vb b hvb hb
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h0, -, -, -, hbl⟩ := hf
      obtain ⟨bid, vb', hl, hvb', sc0, hhead, -, -, -, -, hterm⟩ := hbl 0 b hb
      rw [h0] at hl; cases hl
      rw [hvb] at hvb'; cases hvb'
      simp only [ite_true] at hhead
      obtain ⟨-, -, -, -, rfl⟩ := hhead
      exact hterm.termArgs
    · rfl

/-! ## φ-nodes match the predecessors (`Corr.phisWf`) -/

/-- `Corr` holds only of programs whose φ-nodes match the predecessors, in every definition: a
property of `p` alone, so `¬ PhisWf` refutes `Corr p m` for every `m` (`not_corr_verify`). -/
theorem Corr.phisWf {p : VProg} {m : LLVM2Lean.IR.Module} (h : Corr p m) :
    ∀ d ∈ p.m_definitions, PhisWf d.df_instrs.blks := by
  obtain ⟨ws, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  generalize p.m_definitions = ds at h
  generalize m.funcs.toList = fns at h
  induction h with
  | nil => simp
  | cons hf _ ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hf.phis
    · exact ih d hd

/-! ## The definitions' attributes (`Corr.protoAttrs`) -/

/-- The return and parameter attributes of every definition are related (`FuncRel`'s attribute
clauses), a necessary condition for the P2.4g mutation tests. -/
def protoAttrs? (p : VProg) (m : LLVM2Lean.IR.Module) : Bool :=
  (p.m_definitions.zip m.funcs.toList).all fun (d, fn) =>
    pAttrs? fn.ty.ret d.df_prototype.dc_param_attrs.1 fn.retAttrs &&
    paramsAttrs? fn.ty.params d.df_prototype.dc_param_attrs.2 fn.paramAttrs

/-- `Corr` forces `protoAttrs?`: refuting it refutes `Corr`. -/
theorem Corr.protoAttrs {p : VProg} {m : LLVM2Lean.IR.Module} (h : Corr p m) :
    protoAttrs? p m = true := by
  obtain ⟨ws, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  unfold protoAttrs?
  generalize p.m_definitions = ds at h
  generalize m.funcs.toList = fns at h
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨⟨hf.2.2.2.1, paramsAttrs?_iff.2 hf.2.2.2.2.1⟩, ih⟩

/-! ## The module's symbols (`Corr.symbols`) -/

/-- The global variables and the declarations are related, the symbols' clauses of `CorrWith`
(a third necessary condition, for the F4 mutation tests). -/
def symbols? (p : VProg) (m : LLVM2Lean.IR.Module) : Bool :=
  (globals? m p.m_globals m.globals.toList).toBool && (decls? (keptDecls p.m_declarations) m.decls.toList).toBool

open Equiv.Bridge (tyRel?_complete) in
theorem global?_complete {m g gl} (h : GlobalRel m g gl) : global? m g gl = true := by
  obtain ⟨hn, ht, hc, ha, he, ⟨e, c, he', hc', hec⟩, han, hal, hu, hs, hk, hsec, hodr⟩ := h
  unfold global?
  simp only [hn, tyRel?_complete ht, hc, ha, he, he', hc', const?_complete hec, han, hu, hs, hk,
    hsec, hodr, decide_true, Bool.not_false, Bool.true_and, Bool.and_true]
  split at hal
  · rename_i x hx
    obtain ⟨a, ha', hx'⟩ := hal
    simp [hx, ha', hx']
  · rename_i hx
    simp [hx, hal]

theorem globals?_complete {m gs gls} (h : Forall2 (GlobalRel m) gs gls) :
    globals? m gs gls = .ok () := by
  induction h with
  | nil => simp only [globals?]
  | cons h _ ih => simp only [globals?, global?_complete h, ite_true, ih]

theorem decl?_complete {vd dc} (h : DeclRel vd dc) : decl? vd dc = true := by
  obtain ⟨hn, h1, h2, h5, h7, h8, h9⟩ := h
  simp [decl?, hn, show pAttrs? _ _ _ = true from h1, paramsAttrs?_iff.2 h2,
    show fnAttrs? _ _ _ _ = true from h5, h7, h8, h9]

theorem decls?_complete {vds dcs} (h : Forall2 DeclRel vds dcs) : decls? vds dcs = .ok () := by
  induction h with
  | nil => simp only [decls?]
  | cons h _ ih => simp only [decls?, decl?_complete h, ite_true, ih]

/-- `Corr` forces `symbols?`: refuting it refutes `Corr`. -/
theorem Corr.symbols {p : VProg} {m : LLVM2Lean.IR.Module} (h : Corr p m) : symbols? p m = true := by
  obtain ⟨ws, -, -, hg, -, -, hd, -⟩ := h
  simp [symbols?, globals?_complete hg, decls?_complete hd, Except.toBool]

end Equiv.Corr
