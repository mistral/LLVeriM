import Equiv.Whole.RelF6
import Equiv.Whole.WildPairsF6Push

/-!
# `EnvRel6` under a larger map, and the pairing clause through aggregates, for the
op/alloca classes

Writing a local is `WildPairsF6.EnvRel6.push`. Growing the map, at either `wild`:

* `envRel6_mono`: `IotaMono.EnvRel.mono`; the pairing clause does not mention the map.

And the pairing clause through aggregates:

* `extract_wildPair`/`insert_wildPair`: `extractvalue`/`insertvalue` keep `WildPairV`
  (`Ops.extract_agree`/`insert_agree`'s inductions over the index path), for `op_finish6`'s third
  `hprov` conjunct at `true`.

At `false`, `envRel6_mono` is the `EnvRel` lemma literally (`EnvRel6 false` is `EnvRel`).
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap ValRel TyRel PtrLe)
open LLVM2Lean.IR (Env Ctx Val)

set_option autoImplicit false

namespace Equiv.Whole.OpWildF6

open Equiv.Whole.WildPairsF6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`EnvRel6` is monotone in the map** at every `wild` (`IotaMono.EnvRel.mono`; the pairing clause
does not read `ι`). -/
theorem envRel6_mono {wild : Bool} {ι ι' : PtrMap} (h : PtrLe ι ι') {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {l : local_env} {ρ : Env} (hE : EnvRel6 wild ι sc Γ l ρ) :
    EnvRel6 wild ι' sc Γ l ρ := by
  cases wild
  · exact Equiv.Sim.IotaMono.EnvRel.mono h hE
  · exact ⟨Equiv.Sim.IotaMono.EnvRel.mono h hE.1, hE.2⟩


/-- **A related pointer-free value meets the pairing clause** (`RelF6.wildPairV_of_rel`: no Vellvm
pointer leaf, `PtrIn`, and no `noprov` LLVM2Lean leaf), the form `InstrF3.noPtr_of_valRel` gives. -/
theorem wildPairV_of_noPtr {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val} (hr : ValRel ι dt v w)
    (hv : ∀ p, ¬ Equiv.Sim.InstrF3.PtrIn p v) (hw : Equiv.Whole.RelF3.valNoprov w = false) :
    WildPairV v w :=
  Equiv.Whole.RelF6.wildPairV_of_rel hr
    (fun p hp => absurd (Equiv.Whole.RelF3.ptrIn_of_mem_dvPtrs hp) (hv p)) hw

/-! ## `extractvalue`/`insertvalue` keep the pairing clause -/

section Agg
open Vellvm.Semantics.EOU (EOU option_ub)
open Equiv.Sim.InstrF3 (EOU_bind_inv option_ub_inv)

/-- `WildPairL` at one position. -/
theorem wildPairL_get : ∀ {vs : List dvalue} {ws : List Val} {i : Nat} {a : dvalue} {b : Val},
    WildPairV.WildPairL vs ws → vs[i]? = some a → ws[i]? = some b → WildPairV a b
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, _, h, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb; subst ha hb
    exact h.1
  | _ :: _, _ :: _, i + 1, _, _, h, ha, hb =>
    wildPairL_get (i := i) h.2 (by simpa using ha) (by simpa using hb)

/-- `WildPairL` after replacing one position by a pair. -/
theorem wildPairL_set : ∀ {vs : List dvalue} {ws : List Val} {i : Nat} {a : dvalue} {b : Val},
    WildPairV.WildPairL vs ws → WildPairV a b → WildPairV.WildPairL (vs.set i a) (ws.set i b)
  | [], _, _, _, _, _, _ => by simp [WildPairV.WildPairL]
  | _ :: _, [], _, _, _, _, _ => by cases ‹Nat› <;> simp [WildPairV.WildPairL]
  | _ :: _, _ :: _, 0, _, _, h, hab => ⟨hab, h.2⟩
  | _ :: _, _ :: _, i + 1, _, _, h, hab => ⟨h.1, wildPairL_set (i := i) h.2 hab⟩

/-- `canonicalize_agg` either gives `DVALUE_Poison` (unconstrained) or the aggregate itself. -/
theorem wildPairV_canon {dt : dtyp} {vs : List dvalue} {w : Val}
    (h : WildPairV (match dt with
      | .DTYPE_Struct p _ => .DVALUE_Struct p vs
      | .DTYPE_Array b _ _ => .DVALUE_Array b vs
      | .DTYPE_Base _ => .DVALUE_Base .DVALUE_Poison) w) :
    WildPairV (canonicalize_agg dt vs) w := by
  unfold canonicalize_agg; split
  · simp [WildPairV]
  · exact h

/-- A poison value of a type meets the pairing clause (no pointer leaf on either side). -/
theorem wildPairV_poison {ι : PtrMap} {d : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel d t) :
    WildPairV (poison_of_dtyp d) (Val.poisonOf t) :=
  wildPairV_of_noPtr (Equiv.Ops.ValRel.poisonOfDtyp (ι := ι) ht)
    (fun _ => by letI : LLVM2Lean.IR.Who := .main; exact Equiv.Sim.InstrF3.ptrIn_poison_of_dtyp)
    (Equiv.Sim.InstrF3.poisonFill_noprov t)

/-- The poison fields of a struct type meet the pairing clause. -/
theorem wildPairL_poisonFields {ι : PtrMap} {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}
    (hts : Equiv.Bridge.TyRelList dts ts) :
    WildPairV.WildPairL (dts.map poison_of_dtyp) (Val.fillList ⟨fun _ => .poison, .poison⟩ ts) :=
  Equiv.Whole.RelF6.wildPairL_of_fields (Equiv.Ops.fields_poison' (ι := ι) hts)
    (fun p hp => by
      obtain ⟨v, hv, hpv⟩ := Equiv.Whole.RelF3.ptrIn_of_mem_dvPtrsL hp
      letI : LLVM2Lean.IR.Who := .main
      exact absurd hpv (Equiv.Sim.InstrF3.ptrIn_map_poison hv))
    (Equiv.Sim.InstrF3.poisonFillList_noprov ts)

/-- `n` copies of a pair. -/
theorem wildPairL_replicate {a : dvalue} {b : Val} (h : WildPairV a b) :
    ∀ n, WildPairV.WildPairL (List.replicate n a) (List.replicate n b)
  | 0 => by simp [WildPairV.WildPairL]
  | n + 1 => ⟨h, wildPairL_replicate h n⟩

/-- `bind`-then-`pure` in `Except`: the bound computation succeeded. -/
theorem except_map_ok {ε α β : Type} {X : Except ε α} {f : α → β} {y : β}
    (h : (X >>= fun c => pure (f c)) = Except.ok y) : ∃ c, X = .ok c ∧ y = f c := by
  cases X with
  | error e => cases h
  | ok c => exact ⟨c, rfl, by cases h; rfl⟩

/-- **`extractvalue` keeps the pairing clause** (`Ops.extract_agree`'s induction): the element at
the index path of two related values that meet `WildPairV` meets it too. -/
theorem extract_wildPair {ι : PtrMap} {dt dt' : dtyp} {v : dvalue} {w : Val} {zs : List Z}
    {is : List Nat} (h : ValRel ι dt v w) (hwp : WildPairV v w) (hi : Equiv.Ops.IdxRel zs is)
    (hp : Equiv.Ops.pathTy dt is = some dt') {r : dvalue} {w' : Val}
    (hr : extract_value dt v zs = .raise_ret r)
    (hx : Val.extractValue (m := Except LLVM2Lean.IR.Outcome) w is = .ok w') : WildPairV r w' := by
  induction is generalizing dt v w zs with
  | nil =>
    cases zs with
    | cons _ _ => simp [Equiv.Ops.IdxRel] at hi
    | nil =>
      simp only [extract_value, LLVM2Lean.IR.Val.extractValue] at hr hx
      cases hr; cases hx; exact hwp
  | cons i is ih =>
    cases zs with
    | nil => simp [Equiv.Ops.IdxRel] at hi
    | cons z zs =>
      simp only [Equiv.Ops.IdxRel, List.map_cons, List.cons.injEq] at hi
      obtain ⟨hz, hi⟩ := hi
      cases dt with
      | DTYPE_Base b => simp [Equiv.Ops.pathTy] at hp
      | DTYPE_Struct p dts =>
        simp only [Equiv.Ops.pathTy] at hp
        split at hp
        · rename_i d hd
          simp only [extract_value] at hr
          obtain ⟨⟨⟨pre_t, sub_t⟩, post_t⟩, hs, hr⟩ := EOU_bind_inv hr
          have hs := option_ub_inv hs
          rw [Equiv.Ops.split_eq dts z i hz, hd] at hs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
          cases h with
          | struct _ _ vs ws hf =>
            obtain ⟨v', w', hv, hw', hr'⟩ := Equiv.Ops.fields_get hf hd
            dsimp only at hr
            obtain ⟨⟨⟨pre, sub⟩, post⟩, he, hr⟩ := EOU_bind_inv hr
            have he := option_ub_inv he
            rw [Equiv.Ops.split_eq vs z i hz, hv] at he
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
            simp only [LLVM2Lean.IR.Val.extractValue, LLVM2Lean.IR.Val.asAgg, pure_bind, hw'] at hx
            exact ih hr' (wildPairL_get hwp hv hw') hi hp hr hx
          | poison _ t ht =>
            have ht := Equiv.Bridge.toTy?_sound ht
            cases ht with
            | struct _ _ ts hts =>
              obtain ⟨t', ht', hd'⟩ := Equiv.Ops.tyList_get hts hd
              simp only [Val.poisonOf, LLVM2Lean.IR.Val.fill, LLVM2Lean.IR.Val.extractValue,
                LLVM2Lean.IR.Val.asAgg, pure_bind, Equiv.Ops.fillList_get, ht', Option.map_some] at hx
              exact ih (Equiv.Ops.ValRel.poisonOfDtyp hd') (wildPairV_poison (ι := ι) hd') hi hp hr hx
        · simp at hp
      | DTYPE_Array vb n d =>
        cases vb with
        | true => simp [Equiv.Ops.pathTy] at hp
        | false =>
        simp only [Equiv.Ops.pathTy] at hp
        split at hp
        · rename_i hin
          simp only [extract_value] at hr
          cases h with
          | arr _ _ t vs ws ht hl he' =>
            obtain ⟨v', w', hv, hw', hr'⟩ := Equiv.Ops.elts_get he' (by rw [hl]; exact hin)
            obtain ⟨⟨⟨pre, sub⟩, post⟩, he, hr⟩ := EOU_bind_inv hr
            have he := option_ub_inv he
            rw [Equiv.Ops.split_eq vs z i hz, hv] at he
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
            simp only [LLVM2Lean.IR.Val.extractValue, LLVM2Lean.IR.Val.asAgg, pure_bind, hw'] at hx
            exact ih hr' (wildPairL_get hwp hv hw') hi hp hr hx
          | poison _ t ht =>
            have ht := Equiv.Bridge.toTy?_sound ht
            cases ht with
            | arr _ _ t hdt =>
              simp only [Val.poisonOf, LLVM2Lean.IR.Val.fill, LLVM2Lean.IR.Val.extractValue,
                LLVM2Lean.IR.Val.asAgg, pure_bind, List.getElem?_replicate, hin, ite_true] at hx
              exact ih (Equiv.Ops.ValRel.poisonOfDtyp hdt) (wildPairV_poison (ι := ι) hdt) hi hp hr hx
        · simp at hp

/-- **`insertvalue` keeps the pairing clause** (`Ops.insert_agree`'s induction): inserting a pair
into a pair at the index path gives a pair; each rebuilt level is `canonicalize_agg`
(`wildPairV_canon`), and a poison aggregate's other positions are poison (`wildPairV_poison`). -/
theorem insert_wildPair {ι : PtrMap} {dt de : dtyp} {v e : dvalue} {w x : Val} {zs : List Z}
    {is : List Nat} (h : ValRel ι dt v w) (hwp : WildPairV v w) (hex : WildPairV e x)
    (hi : Equiv.Ops.IdxRel zs is) (hp : Equiv.Ops.pathTy dt is = some de) {r : dvalue} {w' : Val}
    (hr : insert_value dt v e zs = .raise_ret r)
    (hx : Val.insertValue (m := Except LLVM2Lean.IR.Outcome) w x is = .ok w') :
    WildPairV r w' := by
  induction is generalizing dt v w zs r w' with
  | nil =>
    cases zs with
    | cons _ _ => simp [Equiv.Ops.IdxRel] at hi
    | nil =>
      simp only [insert_value, LLVM2Lean.IR.Val.insertValue] at hr hx
      cases hr; cases hx; exact hex
  | cons i is ih =>
    cases zs with
    | nil => simp [Equiv.Ops.IdxRel] at hi
    | cons z zs =>
      simp only [Equiv.Ops.IdxRel, List.map_cons, List.cons.injEq] at hi
      obtain ⟨hz, hi⟩ := hi
      cases dt with
      | DTYPE_Base b => simp [Equiv.Ops.pathTy] at hp
      | DTYPE_Struct p dts =>
        simp only [Equiv.Ops.pathTy] at hp
        split at hp
        · rename_i d hd
          have hlen : i < dts.length := (List.getElem?_eq_some_iff.mp hd).1
          simp only [insert_value] at hr
          obtain ⟨⟨⟨pre_t, sub_t⟩, post_t⟩, hs, hr⟩ := EOU_bind_inv hr
          have hs := option_ub_inv hs
          rw [Equiv.Ops.split_eq dts z i hz, hd] at hs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
          cases h with
          | struct _ _ vs ws hf =>
            obtain ⟨v', w', hv, hw', hr'⟩ := Equiv.Ops.fields_get hf hd
            have hlv : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
            dsimp only at hr
            obtain ⟨⟨⟨pre, sub⟩, post⟩, he, hr⟩ := EOU_bind_inv hr
            have he := option_ub_inv he
            rw [Equiv.Ops.split_eq vs z i hz, hv] at he
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
            obtain ⟨a, ha, hr⟩ := EOU_bind_inv hr
            cases hr
            simp only [LLVM2Lean.IR.Val.insertValue, LLVM2Lean.IR.Val.asAgg, pure_bind, hw'] at hx
            obtain ⟨b, hb, rfl⟩ := except_map_ok hx
            have hab := ih hr' (wildPairL_get hwp hv hw') hi hp ha hb
            apply wildPairV_canon
            rw [Equiv.Ops.take_set_drop _ _ _ hlv]
            exact wildPairL_set hwp hab
          | poison _ t ht =>
            have ht := Equiv.Bridge.toTy?_sound ht
            cases ht with
            | struct _ _ ts hts =>
              obtain ⟨t', ht', hd'⟩ := Equiv.Ops.tyList_get hts hd
              dsimp only at hr
              obtain ⟨a, ha, hr⟩ := EOU_bind_inv hr
              cases hr
              simp only [Val.poisonOf, LLVM2Lean.IR.Val.fill, LLVM2Lean.IR.Val.insertValue,
                LLVM2Lean.IR.Val.asAgg, pure_bind, Equiv.Ops.fillList_get, ht', Option.map_some] at hx
              obtain ⟨b, hb, rfl⟩ := except_map_ok hx
              have hab := ih (Equiv.Ops.ValRel.poisonOfDtyp hd') (wildPairV_poison (ι := ι) hd') hi hp
                ha hb
              apply wildPairV_canon
              rw [List.map_take, List.map_drop, Equiv.Ops.take_set_drop _ _ _ (by simpa using hlen)]
              exact wildPairL_set (wildPairL_poisonFields (ι := ι) hts) hab
        · simp at hp
      | DTYPE_Array vb n d =>
        cases vb with
        | true => simp [Equiv.Ops.pathTy] at hp
        | false =>
        simp only [Equiv.Ops.pathTy] at hp
        split at hp
        · rename_i hin
          simp only [insert_value] at hr
          cases h with
          | arr _ _ t vs ws ht hl he' =>
            obtain ⟨v', w', hv, hw', hr'⟩ := Equiv.Ops.elts_get he' (by rw [hl]; exact hin)
            have hlv : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
            obtain ⟨⟨⟨pre, sub⟩, post⟩, he, hr⟩ := EOU_bind_inv hr
            have he := option_ub_inv he
            rw [Equiv.Ops.split_eq vs z i hz, hv] at he
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
            obtain ⟨a, ha, hr⟩ := EOU_bind_inv hr
            cases hr
            simp only [LLVM2Lean.IR.Val.insertValue, LLVM2Lean.IR.Val.asAgg, pure_bind, hw'] at hx
            obtain ⟨b, hb, rfl⟩ := except_map_ok hx
            have hab := ih hr' (wildPairL_get hwp hv hw') hi hp ha hb
            apply wildPairV_canon
            rw [Equiv.Ops.take_set_drop _ _ _ hlv]
            exact wildPairL_set hwp hab
          | poison _ t ht =>
            have ht := Equiv.Bridge.toTy?_sound ht
            cases ht with
            | arr _ _ t hdt =>
              obtain ⟨⟨pre, post⟩, hsi, hr⟩ := EOU_bind_inv hr
              have hsi := option_ub_inv hsi
              rw [Equiv.Ops.split_indices_eq z n i hz hin] at hsi
              simp only [Option.some.injEq, Prod.mk.injEq] at hsi
              obtain ⟨rfl, rfl⟩ := hsi
              obtain ⟨a, ha, hr⟩ := EOU_bind_inv hr
              cases hr
              simp only [Val.poisonOf, LLVM2Lean.IR.Val.fill, LLVM2Lean.IR.Val.insertValue,
                LLVM2Lean.IR.Val.asAgg, pure_bind, List.getElem?_replicate, hin, ite_true] at hx
              obtain ⟨b, hb, rfl⟩ := except_map_ok hx
              have hab := ih (Equiv.Ops.ValRel.poisonOfDtyp hdt) (wildPairV_poison (ι := ι) hdt) hi hp
                ha hb
              apply wildPairV_canon
              rw [Equiv.Ops.repeatN_eq, Equiv.Ops.repeatN_eq, Equiv.Bridge.Num.N_toNat_ofNat,
                Equiv.Bridge.Num.N_toNat_ofNat]
              have e1 : List.replicate i (poison_of_dtyp d) ++
                  ([a] ++ List.replicate (n.toNat - (i + 1)) (poison_of_dtyp d))
                  = (List.replicate n.toNat (poison_of_dtyp d)).set i a := by
                rw [← Equiv.Ops.take_set_drop _ _ _ (by simpa using hin)]
                simp [List.take_replicate, List.drop_replicate]; omega
              rw [e1]
              exact wildPairL_set (wildPairL_replicate (wildPairV_poison (ι := ι) hdt) _) hab
        · simp at hp

end Agg

end Equiv.Whole.OpWildF6
