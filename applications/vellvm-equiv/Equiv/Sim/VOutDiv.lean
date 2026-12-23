import Equiv.Sim.VLibCall
open ITree Vellvm.Semantics.LLVMEvents Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
/-!
# Output, then divergence, Vellvm side

A tree that reaches an `IO_stdout bs` node through `Tau`s and then spins (an infinite chain of
guarded `Tau` steps, `ObsV_div_of_TauTo`'s premise) diverges with output `bs`: its chain of
outputs has the limit of the constant chain `{ out := bytes bs }`. This is the shape of a program
that prints, then loops for ever without `mustprogress` being read (D-0035's `spin` programs).

* `ObsV_step_div`: one observable step `w` in front of a divergence prefixes its chain by `w`.
* `ObsV_out_div`: the composition, up to `Out.SameLimit` (the comparison `Agree` makes on `.div`).

The axioms are propext, Classical.choice and Quot.sound.
-/
namespace Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory

/-- The chain `c` after one step that writes `w`. -/
def consOut (w : Out) (c : Nat → Except Scope Out) : Nat → Except Scope Out
  | 0 => .ok {}
  | k + 1 => (c k).map (w ++ ·)

theorem Out.append_assoc' (a b c : Out) : a ++ b ++ c = a ++ (b ++ c) := by
  show Out.append (Out.append a b) c = Out.append a (Out.append b c)
  simp only [Out.append, List.append_assoc]

theorem Out.append_empty' (a : Out) : a ++ ({} : Out) = a := by
  show Out.append a {} = a
  cases a; simp only [Out.append]; simp

/-- **One step, then divergence.** -/
theorem ObsV_step_div {t t' : V.Tree} {w : Out} (hn : V.node t = .inl (w, t'))
    {c : Nat → Except Scope Out} (h : ObsV t' (.div c)) : ObsV t (.div (consOut w c)) := by
  cases h with
  | div ts ws h0 hs =>
    let ts' : Nat → V.Tree := fun i => match i with | 0 => t | i + 1 => ts i
    let ws' : Nat → Out := fun i => match i with | 0 => w | i + 1 => ws i
    have hp : ∀ k, V.pathOut ws' (k + 1) = w ++ V.pathOut ws k := by
      intro k
      induction k with
      | zero => show ({} : Out) ++ w = w ++ {}; rw [Out.empty_append, Out.append_empty']
      | succ k ih => show V.pathOut ws' (k + 1) ++ ws k = _; rw [ih, Out.append_assoc']; rfl
    have e : (fun k => (.ok (V.pathOut ws' k) : Except Scope Out)) = consOut w (fun k => .ok (V.pathOut ws k)) := by
      funext k; cases k with
      | zero => rfl
      | succ k => simp only [consOut, hp]; rfl
    rw [← e]
    refine ObsV.div ts' ws' rfl ?_
    intro i
    cases i with
    | zero => show V.node t = _; rw [hn, ← h0]
    | succ i => exact hs i

/-- The output node of `IO_stdout bs`. -/
theorem V.node_out (bs : List Vellvm.Semantics.VellvmIntegers.int8) (k : Unit → V.Tree) :
    V.node (Vis (.inl1 (IO_stdout bs)) k) = .inl ({ out := V.bytes bs }, k ()) := by
  simp [V.node, observe_Vis]

/-- **Output, then a spin.** `t` reaches `IO_stdout bs` through `Tau`s; the continuation reaches
`X 0` through `Tau`s and each `X i` reaches `Tau (X (i + 1))`. Then `t` diverges, with a chain
defined everywhere whose limit is the output `bs`. -/
theorem ObsV_out_div {t : V.Tree} {bs : List Vellvm.Semantics.VellvmIntegers.int8} {k : Unit → V.Tree}
    (h : TauTo t (Vis (.inl1 (IO_stdout bs)) k)) (X : Nat → V.Tree) (h0 : TauTo (k ()) (X 0))
    (hX : ∀ i, TauTo (X i) (Tau (X (i + 1)))) :
    ∃ c, ObsV t (.div c) ∧ (∀ n, ∃ o, c n = .ok o) ∧
      Out.SameLimit c (fun _ => .ok { out := V.bytes bs }) := by
  have hk := ObsV_div_of_TauTo (k ()) X h0 hX
  have hv := ObsV_step_div (V.node_out bs k) hk
  obtain ⟨c', h', hok, hl⟩ := ObsV_TauTo_div h hv
  refine ⟨c', h', hok, fun b => (hl b).trans ?_⟩
  constructor
  · rintro ⟨n, o, hn, hb⟩
    cases n with
    | zero =>
      cases hn
      refine ⟨0, _, rfl, ?_⟩
      obtain ⟨h1, h2⟩ := hb
      exact ⟨(List.prefix_nil.mp h1) ▸ List.nil_prefix, (List.prefix_nil.mp h2) ▸ List.nil_prefix⟩
    | succ n =>
      simp only [consOut, Except.map] at hn
      cases hn
      exact ⟨0, _, rfl, by rw [Out.append_empty'] at hb; exact hb⟩
  · rintro ⟨n, o, hn, hb⟩
    cases hn
    refine ⟨1, _, rfl, ?_⟩
    simp only [Out.append_empty']
    exact hb

end Equiv.Sim.VInstr
