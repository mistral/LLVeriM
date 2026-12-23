import FVM.Libraries.Concurrency.PoolLogic.AgreedRule.Ghost

/-!
# Agreed groups: what a step does to them

Provisional: no language uses this module yet, so a release may change it without an alias.

A running thread's step under the agreed rule (`AgPSpec`, `PoolLogic.AgreedRule`) uses at most one
group, the one its specification names (`uses`): if the thread holds a token of it, the step borrows
the group's cells at the values `u` they hold, with the fact that the cells the thread wrote hold the
group's value (`AgV.lent`). The step then does one thing to the groups (`AgAct`), and gives back
what that act asks (`AgAct.back`):
* `stay u' ws`: the borrowed cells, each at its old value or at the group's at the step's end, the
  cells the thread says it wrote (`ws`) at the group's value; nothing when it borrowed nothing. The
  values are checked at the step's end, not at each write (a deviation the agreed rule's module
  doc names);
* `opn W V u₀ n`: what it borrowed, unchanged, and cells `W` in full at `u₀`, handed to a new group
  of value `V` with `n` tokens, at least one, all its own;
* `cls`: nothing, the thread holding every token of the group it borrowed, whose cells it keeps.

The ghost state follows (`AgAct.st`), and so does the thread's view (`AgAct.view`); the other
threads' views stay (`AgG.act`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

/-- **What a step does to the agreed groups.** -/
inductive AgAct (Loc Cell : Type) where
  /-- gives the borrowed cells back at `u'`, the cells the thread wrote now `ws` -/
  | stay (u' : Loc → Cell) (ws : Loc → Prop)
  /-- opens a group on cells `W` at values `u₀`, of value `V`, with `n` tokens -/
  | opn (W : Loc → Prop) (V u₀ : Loc → Cell) (n : Nat)
  /-- closes the borrowed group, keeping its cells -/
  | cls

variable {Loc Cell Blk Info : Type}

/-- **What a step borrows**: the cells of group `γ?`, if the thread holds a token of it, at values
`u`, with the fact that the cells the thread wrote hold the group's value; nothing otherwise. -/
def AgV.lent (a : AgV Loc Cell) (γ? : Option AgId) (u : Option (Loc → Cell)) :
    MProp Blk Loc Cell Info :=
  match γ?.bind a.tok, u with
  | some tk, some u => fun r => ownPt tk.W (fun _ => Perm.full) u r ∧ ∀ l, tk.ws l → u l = tk.V l
  | some _, none => fun _ => False
  | none, _ => emp

/-- **What a step gives back**, for each act, from view `a`, having borrowed group `γ?` at `u`. -/
def AgAct.back (a : AgV Loc Cell) (γ? : Option AgId) (u : Option (Loc → Cell)) :
    AgAct Loc Cell → MProp Blk Loc Cell Info
  | .stay u' ws => match γ?.bind a.tok, u with
    | some tk, some u => fun r => ownPt tk.W (fun _ => Perm.full) u' r ∧
        (∀ l, tk.W l → u' l = u l ∨ u' l = tk.V l) ∧ ∀ l, ws l → tk.W l ∧ u' l = tk.V l
    | some _, none => fun _ => False
    | none, _ => emp
  | .opn W _ u₀ n => a.lent γ? u ∗ fun r => ownPt W (fun _ => Perm.full) u₀ r ∧ 0 < n
  | .cls => match γ?.bind a.tok with
    | some tk => fun r => r = Res.emp ∧ tk.c = tk.n
    | none => fun _ => False

/-- **The thread's view after the act**. -/
def AgAct.view (a : AgV Loc Cell) (i : Tid) (γ? : Option AgId) : AgAct Loc Cell → AgV Loc Cell
  | .stay _ ws => match γ? with
    | some γ => a.setWs γ ws
    | none => a
  | .opn W V _ n => a.opn i W V n
  | .cls => match γ? with
    | some γ => a.cls γ
    | none => a

/-- **The ghost state after thread `i`'s act**. -/
def AgAct.st (G : AgG Loc Cell) (i : Tid) (γ? : Option AgId) : AgAct Loc Cell → AgG Loc Cell
  | .stay u' ws => match γ? with
    | some γ => match G.grp γ with
      | some gr => if 0 < gr.own.count i then
          G.set γ { gr with u := u', ws := AgGrp.wsAt gr.ws i ws } else G
      | none => G
    | none => G
  | .opn W V u₀ n => G.opn i W V u₀ n
  | .cls => match γ? with
    | some γ => G.cls γ
    | none => G

namespace AgG

variable {σ μ E C R : Type} {G : AgG Loc Cell} {k : Cfg σ μ E C R}

/-- What thread `t` sees of group `γ` is what the ghost state keeps of it. -/
theorem view_tok {t : Tid} {γ : AgId} {tk : AgTok Loc Cell} (h : (G.view t).tok γ = some tk) :
    ∃ gr, G.grp γ = some gr ∧ 0 < gr.own.count t ∧
      tk = ⟨gr.W, gr.V, gr.own.length, gr.own.count t, gr.ws t⟩ := by
  simp only [view] at h
  cases hg : G.grp γ with
  | none => rw [hg] at h; cases h
  | some gr =>
    rw [hg] at h
    simp only [Option.bind_some, AgGrp.tokOf] at h
    split at h
    · cases h; exact ⟨gr, rfl, by assumption, rfl⟩
    · cases h

/-- **A step's act on the agreed groups**: what the ghost state holds is what the step borrows
beside a rest; what the step gives back, beside the rest, is what the ghost state holds after the
act, which agrees with the configuration; the thread's view follows the act, and the others' stay. -/
theorem act (h : G.Ok k) {i : Tid} (hi : k.has i = true) (γ? : Option AgId) :
    ∃ (u : Option (Loc → Cell)) (Rst : MProp Blk Loc Cell Info),
      (G.held : MProp Blk Loc Cell Info) = ((G.view i).lent γ? u ∗ Rst) ∧
      ∀ (e : AgAct Loc Cell) (r : Res Blk Loc Cell Info),
        (AgAct.back (G.view i) γ? u e ∗ Rst) r →
        (AgAct.st G i γ? e).held r ∧ (AgAct.st G i γ? e).Ok k ∧
        (AgAct.st G i γ? e).view i = AgAct.view (G.view i) i γ? e ∧
        ∀ j, j ≠ i → (AgAct.st G i γ? e).view j = G.view j := by
  cases htk : γ?.bind (G.view i).tok with
  | some tk =>
    obtain ⟨γ, hγ, hγt⟩ : ∃ γ, γ? = some γ ∧ (G.view i).tok γ = some tk := by
      cases γ? with
      | none => cases htk
      | some γ => exact ⟨γ, rfl, htk⟩
    subst hγ
    obtain ⟨gr, hg, hc, rfl⟩ := view_tok hγt
    refine ⟨some gr.u, G.rest γ, ?_, fun e r hr => ?_⟩
    · rw [held_pick h hg]
      congr 1
      funext r
      simp only [AgV.lent, htk]
      exact propext ⟨fun hr => ⟨hr, fun l hl => (h.agreed γ gr i l hg hl).2⟩, fun hr => hr.1⟩
    · cases e with
      | stay u' ws =>
        simp only [AgAct.back, htk] at hr
        obtain ⟨a, b, hab, ⟨hpt, hu, hws⟩, hb⟩ := hr
        simp only [AgAct.st, hg, hc, ite_true, AgAct.view]
        refine ⟨?_, h.set hg hi hu hws, view_set_self hg i u' ws,
          fun j hji => view_set_other hg hji u' ws⟩
        rw [held_set h hg]
        exact ⟨a, b, hab, hpt, hb⟩
      | opn W V u₀ n =>
        simp only [AgAct.back] at hr
        obtain ⟨a, b, hab, ⟨a₁, a₂, h₁₂, hl, hpt, hn⟩, hb⟩ := hr
        simp only [AgAct.st, AgAct.view]
        refine ⟨?_, h.opn hi W V u₀ n, view_opn_self i W V u₀ hn,
          fun j hji => view_opn_other h hji W V u₀ n⟩
        rw [held_opn h, held_pick h hg]
        simp only [AgV.lent, htk] at hl
        obtain ⟨c, hc₁, hc₂⟩ := Res.Join.assoc h₁₂.comm hab
        exact ⟨a₂, c, hc₂, hpt, a₁, b, hc₁, hl.1, hb⟩
      | cls =>
        simp only [AgAct.back, htk] at hr
        obtain ⟨a, b, hab, ⟨rfl, hall⟩, hb⟩ := hr
        simp only [AgAct.st, AgAct.view]
        refine ⟨?_, h.cls γ, view_cls_self γ i, fun j hji => view_cls_other hg hall hji⟩
        rw [held_cls, Res.Join.emp_left_iff.1 hab]
        exact hb
  | none =>
    have hnone : ∀ γ, γ? = some γ → ∀ gr, G.grp γ = some gr → gr.own.count i = 0 := by
      intro γ hγ gr hg
      subst hγ
      simp only [Option.bind_some, view, hg, AgGrp.tokOf] at htk
      split at htk
      · cases htk
      · omega
    refine ⟨none, G.held, ?_, fun e r hr => ?_⟩
    · simp only [AgV.lent, htk, emp_sep]
    · cases e with
      | stay u' ws =>
        simp only [AgAct.back, htk, emp_sep] at hr
        have hst : AgAct.st G i γ? (.stay u' ws) = G := by
          cases γ? with
          | none => rfl
          | some γ =>
            simp only [AgAct.st]
            cases hg : G.grp γ with
            | none => rfl
            | some gr => simp [hnone γ rfl gr hg]
        refine ⟨by rw [hst]; exact hr, by rw [hst]; exact h, ?_, fun j _ => by rw [hst]⟩
        rw [hst]
        cases γ? with
        | none => rfl
        | some γ =>
          simp only [Option.bind_some] at htk
          show G.view i = (G.view i).setWs γ ws
          generalize G.view i = a at htk ⊢
          cases a with
          | mk cnt tok =>
            simp only [AgV.setWs, AgV.mk.injEq, true_and]
            funext δ
            by_cases hδ : δ = γ
            · subst hδ
              have htk' : tok δ = none := htk
              simp [htk']
            · simp [hδ]
      | opn W V u₀ n =>
        simp only [AgAct.back] at hr
        obtain ⟨a, b, hab, ⟨a₁, a₂, h₁₂, hl, hpt, hn⟩, hb⟩ := hr
        simp only [AgV.lent, htk] at hl
        subst hl
        rw [Res.Join.emp_left_iff.1 h₁₂] at hab
        simp only [AgAct.st, AgAct.view]
        refine ⟨?_, h.opn hi W V u₀ n, view_opn_self i W V u₀ hn,
          fun j hji => view_opn_other h hji W V u₀ n⟩
        rw [held_opn h]
        exact ⟨a₂, b, hab, hpt, hb⟩
      | cls =>
        simp only [AgAct.back, htk] at hr
        obtain ⟨a, b, hab, ha, hb⟩ := hr
        exact ha.elim

end AgG

end FVM.Concurrency
