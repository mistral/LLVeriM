import Equiv.Sim.VMem
import Equiv.Bridge.Num

/-!
# `RM`'s order is lawful

Vellvm's local environments are `rmap`s, `Std.TreeMap raw_id _ RM.cmp` (`Vellvm/Syntax/RawIdMaps.lean`),
and the port gives `RM.cmp` no `Std.TransCmp` instance, so `Std.TreeMap`'s lemmas did not apply
(`Equiv/Sim/VTactic.lean`, `vfind`). This file gives the instances: `RM.cmp` is `compareOn key` for an
injective `key : raw_id → List Int` (`cmp_eq`: `Anon < Name < Raw`, then `Z.compare`, or the
strings' character codes lexicographically, as `RawIDOrd.cmp` and `String_as_OT.cmp`). Then
`lookup_add`: reading a local after a write, as `code_sim` (`Equiv/Sim/Instr.lean`) needs.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.RawIdMaps

namespace Equiv.Sim.RMLaw
open Vellvm.Utils.IntMaps (ordering_of_comparison)

def strKey : string → List Int
  | .EmptyString => []
  | .String c s => ((ascii.N_of_ascii c).toNat : Int) :: strKey s

def key : raw_id → List Int
  | .Anon n => [0, n.toInt]
  | .Name s => 1 :: strKey s
  | .Raw n => [2, n.toInt]

theorem ord_cmp (o : Ordering) : ordering_of_comparison (Equiv.Bridge.Num.cmpOfOrdering o) = o := by
  cases o <;> rfl

theorem ord_Z (x y : Z) : ordering_of_comparison (Z.compare x y) = compare x.toInt y.toInt := by
  rw [Equiv.Bridge.Num.Z_compare_toInt, ord_cmp]

theorem ord_ascii (a b : ascii) : ordering_of_comparison (ascii.compare a b) =
    compare ((ascii.N_of_ascii a).toNat : Int) ((ascii.N_of_ascii b).toNat : Int) := by
  unfold ascii.compare
  rw [Equiv.Bridge.Num.N_compare_toNat, ord_cmp]
  generalize (ascii.N_of_ascii a).toNat = x
  generalize (ascii.N_of_ascii b).toNat = y
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · rw [Nat.compare_eq_lt.mpr h, Int.compare_eq_lt.mpr (by omega)]
  · simp
  · rw [Nat.compare_eq_gt.mpr h, Int.compare_eq_gt.mpr (by omega)]

theorem ord_str (s t : string) : ordering_of_comparison (string.compare s t) = compare (strKey s) (strKey t) := by
  induction s generalizing t with
  | EmptyString => cases t <;> rfl
  | String c s ih =>
    cases t with
    | EmptyString => rfl
    | String d t =>
      simp only [string.compare, strKey, List.compare_cons_cons]
      rw [← ord_ascii]
      rw [← ih]
      cases ascii.compare c d <;> cases string.compare s t <;> rfl

theorem cmp_eq (a b : raw_id) : RM.cmp a b = compare (key a) (key b) := by
  cases a <;> cases b <;>
    simp only [RM.cmp, Vellvm.Syntax.AstLib.RawIDOrd.cmp, key, List.compare_cons_cons, ord_Z, ord_str,
      String_as_OT.cmp] <;> first | rfl | simp

theorem ascii_of_N_of_ascii (a : ascii) : ascii.ascii_of_N (ascii.N_of_ascii a) = a := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := a
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    cases b7 <;> rfl

theorem strKey_inj : ∀ {s t : string}, strKey s = strKey t → s = t
  | .EmptyString, .EmptyString, _ => rfl
  | .String c s, .String d t, h => by
    simp only [strKey, List.cons.injEq] at h
    obtain ⟨hc, hs⟩ := h
    have hc' : ascii.N_of_ascii c = ascii.N_of_ascii d :=
      Equiv.Bridge.Num.N_toNat_inj (by exact_mod_cast hc)
    have : c = d := by
      have := congrArg ascii.ascii_of_N hc'
      rwa [ascii_of_N_of_ascii, ascii_of_N_of_ascii] at this
    rw [this, strKey_inj hs]

theorem key_inj {a b : raw_id} (h : key a = key b) : a = b := by
  cases a <;> cases b <;> simp only [key, List.cons.injEq, and_true] at h <;>
    first
    | exact congrArg _ (Z.toInt_inj h.2)
    | exact congrArg _ (strKey_inj h.2)
    | exact absurd h.1 (by decide)

theorem cmp_eq_compareOn : RM.cmp = compareOn key := by
  funext a b; exact cmp_eq a b

instance : Std.TransCmp RM.cmp := cmp_eq_compareOn ▸ inferInstance

instance : Std.LawfulEqCmp RM.cmp where
  compare_self {a} := by rw [cmp_eq]; exact Std.ReflCmp.compare_self
  eq_of_compare {a b} h := key_inj (Std.LawfulEqCmp.eq_of_compare (by rw [cmp_eq] at h; exact h))

theorem find_insert {V : Type} (x y : raw_id) (v : V) (m : Std.TreeMap RM.key V RM.cmp) :
    Std.TreeMap.get? (Std.TreeMap.insert m y v) x = if y = x then some v else Std.TreeMap.get? m x := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.TreeMap.get?_eq_getElem?]
  by_cases h : y = x
  · subst h; simp
  · have : RM.cmp y x ≠ .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e)
    simp [this, h]

theorem lookup_add {V : Type} (x y : raw_id) (v : V) (m : rmap V) :
    Maps.lookup x (Maps.add y v m) = if y = x then some v else Maps.lookup x m :=
  find_insert x y v m

theorem lookup_add_ne {V : Type} {x y : raw_id} (v : V) (m : rmap V) (h : y ≠ x) :
    Maps.lookup x (Maps.add y v m) = Maps.lookup x m := by
  rw [lookup_add, ite_eq_right_iff.mpr (fun h' => absurd h' h)]

theorem lookup_add_eq {V : Type} (x : raw_id) (v : V) (m : rmap V) :
    Maps.lookup x (Maps.add x v m) = some v := by
  simp [lookup_add]
end Equiv.Sim.RMLaw