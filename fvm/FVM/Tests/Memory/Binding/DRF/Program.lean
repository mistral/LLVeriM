import FVM.Tests.Memory.Binding.DRF.Prefix

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Program`: DRF-SC for a program

**Straight-line programs** (`slProg`) instantiate the abstract program: thread `t` runs the
instructions `code[t]`, each event is produced by its instruction, and a read's value is free.
They have both properties for any code: a closed prefix keeps instructions at their positions
(P1), and a read may return any value (P2).

**A program with SC atomics and plain accesses** (`sbCode`): store buffering with SC accesses,
and thread `0` writes and reads `z` with plain accesses in between. No initialising thread: under
`Sourceless.anyValue` a read with no source write reads the initial value. Its SC graphs are
race-free (`sb_drf`): plain accesses are all at `z` and all in thread `0`, so program order orders
any two; any other two accesses are SC. DRF-SC then says what RC11 does on it: the weak store
buffering outcome is RC11-inconsistent because it is SC-inconsistent (`sbW_not_rc11`, derived
through `drf_sc11`, not computed), and an outcome both models accept is race-free (`sbOk`).

**The `freeze` self-justification** (`selfJust`, a documented case for the bindings):
`r1 = x; if (freeze r1 == 1) y := 1 ‖ r2 = y; if (freeze r2 == 1) x := 1` with plain accesses.
Over graphs whose reads return the model's values, its SC graphs are race-free (both read `0`
and write nothing, `selfJustSc`), and the graph where both read `1` from each other's write is racy
but neither RC11- nor SC-consistent (`selfJust_racy`, `selfJust_not_rc11`). If a racing read
returns an undefined value instead (the instance's rule for a data race), that graph's reads race
whatever they read from, each `freeze` may give `1`, and the writes justify the races that justify
them: the program would have a racy execution under SC. DRF-SC then has to range over SC graphs
under the same rule for racing reads, which the bindings decide.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open FVM.Concurrency.Check (Allowed)

open _root_.FVM.Memory.Binding.DRF (raceFree_of_check racy_of_check scSync_of_check scModes_of_check not_scSync_of_check)

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-! ## Straight-line programs -/

/-- An instruction of a straight-line program: the label it produces, a read's value free. -/
inductive Ins where
  /-- a read of `x` in mode `m`, of any value -/
  | rd (m : Mo) (x : Nat)
  /-- a write of `v` to `x` in mode `m` -/
  | wr (m : Mo) (x v : Nat)
  deriving DecidableEq

/-- the instruction's location -/
def Ins.loc : Ins → Nat
  | .rd _ x | .wr _ x _ => x

/-- the instruction's mode -/
def Ins.md : Ins → Mo
  | .rd m _ | .wr m _ _ => m

/-- the instruction may produce the label -/
def Ins.gives : Ins → L → Bool
  | .rd m x, .rd m' x' _ => m' == m && x' == x
  | .wr m x v, l => l == .wr m x v
  | _, _ => false

theorem Ins.gives_loc {i : Ins} {l : L} (h : i.gives l = true) :
    l.loc? = some i.loc ∧ l.md ModeClass.atomic = ModeClass.atomic i.md := by
  cases i <;> cases l <;> simp_all [Ins.gives, Ins.loc, Ins.md, Lab.loc?, Lab.md, Lab.mode?]

/-- the instruction at an event -/
def insAt (code : List (List Ins)) (e : Eid) : Option Ins := code[e.tid]?.bind (·[e.idx]?)

/-- **A straight-line program**: thread `t` runs `code[t]`, each event produced by its
instruction, a read returning any value. -/
def slProg (code : List (List Ins)) : GraphProg Mo Nat Nat Empty where
  runs L := ∀ e l, L e = some l → ((insAt code e).any fun i => i.gives l) = true
  closed _ _ h _ _ e l hl := h e l (lab_of_restrict hl).2
  recv L m l hL hlm _ _ hR _ v := by
    have h := hL m l hlm
    cases hi : insAt code m with
    | none => rw [hi] at h; cases h
    | some i =>
      rw [hi] at h
      cases i with
      | rd md x =>
        cases l with
        | rd md' x' v' =>
          simp only [Option.any_some, Ins.gives, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨.rd md' x' v, ⟨rfl, rfl, rfl⟩, fun e l' he => ?_⟩
          by_cases hem : e = m
          · subst hem; simp only [↓reduceIte, Option.some.injEq] at he; subst he
            simp [hi, Ins.gives]
          · simp only [hem, ↓reduceIte] at he; exact hL e l' he
        | _ => simp [Ins.gives] at h
      | wr md x v' =>
        simp only [Option.any_some, Ins.gives, beq_iff_eq] at h
        subst h; cases hR

/-- the labels of the listed events follow the code, decided -/
def runsB (code : List (List Ins)) (G : FVM.Tests.Concurrency.Model.Gr) : Bool :=
  G.events.all fun e => match G.lab e with
    | some l => (insAt code e).any fun i => i.gives l
    | none => true

theorem runs_of_check {code : List (List Ins)} {G : FVM.Tests.Concurrency.Model.Gr} (h : runsB code G = true) :
    (slProg code).runs G.lab := fun e l he => by
  have := List.all_eq_true.mp h e ((mem_events e).mpr (mem_of_lab he))
  simpa [he] using this

/-! ## Store buffering with SC atomics and thread-local plain accesses -/

/-- store buffering with SC accesses, and thread `0` writing and reading `z` with plain
accesses -/
def sbCode : List (List Ins) :=
  [[.wr .sc 0 1, .wr .na 2 1, .rd .na 2, .rd .sc 1], [.wr .sc 1 1, .rd .sc 0]]

theorem sbCode_z {e : Eid} {i : Ins} (h : insAt sbCode e = some i) (hz : i.loc = 2) :
    e.tid = 0 := by
  obtain ⟨t, k⟩ := e
  rcases t with _ | _ | t
  · rfl
  · rcases k with _ | _ | k <;> simp [insAt, sbCode] at h <;> subst h <;> simp [Ins.loc] at hz
  · simp [insAt, sbCode] at h

theorem sbCode_sc {e : Eid} {i : Ins} (h : insAt sbCode e = some i) (hz : i.loc ≠ 2) :
    ModeClass.atomic i.md = true := by
  obtain ⟨t, k⟩ := e
  rcases t with _ | _ | t
  · rcases k with _ | _ | _ | _ | k <;> simp [insAt, sbCode] at h <;> subst h <;>
      simp_all [Ins.loc, Ins.md, ModeClass.atomic]
  · rcases k with _ | _ | k <;> simp [insAt, sbCode] at h <;> subst h <;>
      simp [Ins.md, ModeClass.atomic]
  · simp [insAt, sbCode] at h

/-- **The SC graphs of the program are race-free**: plain accesses are all at `z` in thread `0`,
ordered by program order; the other accesses are SC. (Every graph of it, in fact.) -/
theorem sb_drf : (slProg sbCode).ScRaceFree RC11.rs11 .anyValue := by
  rintro H hP - - ⟨a, b, hne, ⟨x, hxa, hxb⟩, -, hna, hab, hba⟩
  have ins : ∀ e, H.loc? e = some x → ∃ i l, insAt sbCode e = some i ∧ H.lab e = some l ∧
      i.gives l = true := fun e he => by
    cases hl : H.lab e with
    | none => simp [Graph.loc?, hl] at he
    | some l =>
      have := hP e l hl
      cases hi : insAt sbCode e with
      | none => rw [hi] at this; cases this
      | some i => rw [hi] at this; exact ⟨i, l, rfl, rfl, this⟩
  obtain ⟨ia, la, hia, hla, hga⟩ := ins a hxa
  obtain ⟨ib, lb, hib, hlb, hgb⟩ := ins b hxb
  have hxa' : ia.loc = x := by
    have := (Ins.gives_loc hga).1; simp [Graph.loc?, hla, this] at hxa; exact hxa
  have hxb' : ib.loc = x := by
    have := (Ins.gives_loc hgb).1; simp [Graph.loc?, hlb, this] at hxb; exact hxb
  by_cases hx : x = 2
  · have ha0 := sbCode_z hia (hxa'.trans hx)
    have hb0 := sbCode_z hib (hxb'.trans hx)
    have hidx : a.idx ≠ b.idx := fun h => hne (by cases a; cases b; simp_all)
    rcases Nat.lt_or_gt_of_ne hidx with h | h
    · exact hab (RC11.po_sub_hb _ _ _ (sb_po ⟨ha0.trans hb0.symm, h, mem_of_lab hlb⟩))
    · exact hba (RC11.po_sub_hb _ _ _ (sb_po ⟨hb0.trans ha0.symm, h, mem_of_lab hla⟩))
  · apply hna
    refine ⟨⟨la, hla, ?_⟩, ⟨lb, hlb, ?_⟩⟩
    · rw [(Ins.gives_loc hga).2]; exact sbCode_sc hia (hxa' ▸ hx)
    · rw [(Ins.gives_loc hgb).2]; exact sbCode_sc hib (hxb' ▸ hx)

/-- the weak outcome: both SC reads see the initial value (no source) -/
def sbWThr : Thr :=
  [[.wr .sc 0 1, .wr .na 2 1, .rd .na 2 1, .rd .sc 1 0], [.wr .sc 1 1, .rd .sc 0 0]]
/-- the graph of the weak outcome -/
abbrev sbWG : FVM.Tests.Concurrency.Model.Gr := mkG sbWThr [(⟨0, 2⟩, ⟨0, 1⟩)] []

/-- **DRF-SC decides RC11 on the weak outcome**: it is SC-inconsistent, so RC11-inconsistent. -/
theorem sbW_not_rc11 : ¬ rc11.cons .anyValue sbWG := fun hc =>
  (not_cons_of_checkPair (c := sc) (src := .anyValue) (by decide +kernel) (by decide +kernel))
    (drf_sc11 (slProg sbCode) sb_drf (runs_of_check (by decide +kernel))
      (wfB_iff.mp (by decide +kernel)) hc (scSync_of_check (by decide +kernel))).2

/-- the checker agrees -/
example : ¬ rc11.cons .anyValue sbWG :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)

/-- an outcome both models accept: thread `1` reads `x = 1` -/
def sbOkThr : Thr :=
  [[.wr .sc 0 1, .wr .na 2 1, .rd .na 2 1, .rd .sc 1 0], [.wr .sc 1 1, .rd .sc 0 1]]
/-- the graph of that outcome -/
abbrev sbOkG : FVM.Tests.Concurrency.Model.Gr := mkG sbOkThr [(⟨0, 2⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩)] []

/-- **DRF-SC on a graph of the program**: race-free and SC-consistent. -/
theorem sbOk : sbOkG.RaceFree RC11.rs11 ∧ sc.cons .anyValue sbOkG :=
  drf_sc11 (slProg sbCode) sb_drf (runs_of_check (by decide +kernel))
    (wfB_iff.mp (by decide +kernel)) (cons_of_check (by decide +kernel) (by decide +kernel))
    (scSync_of_check (by decide +kernel))

/-- **DRF-SC on the program's graph seen as a possibly infinite graph**: its closed finite
prefixes are the program's and in the fragment, so it is race-free and SC-consistent prefix-wise. -/
example :
    RaceFreeInf RC11.rs11 (IG.ofGraph sbOkG) ∧ ConsistentInf (sc.cons .anyValue) (IG.ofGraph sbOkG) := by
  have hW : sbOkG.Wf := wfB_iff.mp (by decide +kernel)
  have hsync : sbOkG.ScSync := scSync_of_check (by decide +kernel)
  refine drf_sc_inf (slProg sbCode) rs11_ok sb_drf (fun H hH hpre => ?_)
    ((Cat.consistentInf_ofGraph _ _ _ hW).mpr
      (cons_of_check (by decide +kernel) (by decide +kernel)))
  obtain ⟨hn, hlab, -, -⟩ := hpre.porfClosed hW hH
  refine ⟨hlab ▸ (slProg sbCode).closed _ hW (runs_of_check (by decide +kernel)) _ hn, ?_⟩
  have hs := hsync.restrict H.len
  exact ⟨fun e l hl hsy => hs.sc e l (hlab ▸ hl) hsy,
    fun a b la lb x ha hb => hs.nap a b la lb x (hlab ▸ ha) (hlab ▸ hb)⟩

/-! ## A mixed-size program: apart accesses ordered by program order

`sbMixCode`: store buffering with SC accesses of width `4`, and thread `0` reads `x` back at width
`2` after writing it at width `4` (`WMo`, `FVM.Tests.Memory.Binding.DRF.Basic`). Its graphs are
outside the narrow fragment (the two accesses are atomic and apart), so `drf_sc` says nothing on
them; the general theorem (`drf_scA`) applies: its SC graphs have no race of either kind
(`sbMix_drf`), since its only apart pair is in one thread, so the weak store-buffering outcome is
RC11-inconsistent because it is SC-inconsistent (`sbMixW_not_rc11`). -/

/-- An instruction at `WMo`: the label it produces, a read's value free. -/
inductive InsW where
  /-- a read of `x` in mode `m`, of any value -/
  | rd (m : WMo) (x : Nat)
  /-- a write of `v` to `x` in mode `m` -/
  | wr (m : WMo) (x v : Nat)
  deriving DecidableEq

/-- the instruction's location -/
def InsW.loc : InsW → Nat
  | .rd _ x | .wr _ x _ => x

/-- the instruction's mode -/
def InsW.md : InsW → WMo
  | .rd m _ | .wr m _ _ => m

/-- the instruction writes -/
def InsW.isW : InsW → Bool
  | .rd .. => false
  | .wr .. => true

/-- the instruction may produce the label -/
def InsW.gives : InsW → WL → Bool
  | .rd m x, .rd m' x' _ => m' == m && x' == x
  | .wr m x v, l => l == .wr m x v
  | _, _ => false

theorem InsW.gives_facts {i : InsW} {l : WL} (h : i.gives l = true) :
    l.loc? = some i.loc ∧ l.mode? = some i.md ∧ l.isW = i.isW := by
  cases i <;> cases l <;> simp_all [InsW.gives, InsW.loc, InsW.md, InsW.isW, Lab.loc?, Lab.mode?,
    Lab.isW]

/-- the instruction at an event -/
def insAtW (code : List (List InsW)) (e : Eid) : Option InsW := code[e.tid]?.bind (·[e.idx]?)

/-- **A straight-line program at `WMo`**, as `slProg`. -/
def slProgW (code : List (List InsW)) : GraphProg WMo Nat Nat Empty where
  runs L := ∀ e l, L e = some l → ((insAtW code e).any fun i => i.gives l) = true
  closed _ _ h _ _ e l hl := h e l (lab_of_restrict hl).2
  recv L m l hL hlm _ _ hR _ v := by
    have h := hL m l hlm
    cases hi : insAtW code m with
    | none => rw [hi] at h; cases h
    | some i =>
      rw [hi] at h
      cases i with
      | rd md x =>
        cases l with
        | rd md' x' v' =>
          simp only [Option.any_some, InsW.gives, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨.rd md' x' v, ⟨rfl, rfl, rfl⟩, fun e l' he => ?_⟩
          by_cases hem : e = m
          · subst hem; simp only [↓reduceIte, Option.some.injEq] at he; subst he
            simp [hi, InsW.gives]
          · simp only [hem, ↓reduceIte] at he; exact hL e l' he
        | _ => simp [InsW.gives] at h
      | wr md x v' =>
        simp only [Option.any_some, InsW.gives, beq_iff_eq] at h
        subst h; cases hR

/-- the labels of the listed events follow the code, decided -/
def runsWB (code : List (List InsW)) (G : Graph WMo Nat Nat Empty) : Bool :=
  G.events.all fun e => match G.lab e with
    | some l => (insAtW code e).any fun i => i.gives l
    | none => true

theorem runsW_of_check {code : List (List InsW)} {G : Graph WMo Nat Nat Empty}
    (h : runsWB code G = true) : (slProgW code).runs G.lab := fun e l he => by
  have := List.all_eq_true.mp h e ((mem_events e).mpr (mem_of_lab he))
  simpa [he] using this

/-- store buffering at width `4`, thread `0` reading `x` back at width `2` -/
def sbMixCode : List (List InsW) :=
  [[.wr ⟨.sc, 4⟩ 0 1, .rd ⟨.sc, 2⟩ 0, .rd ⟨.sc, 4⟩ 1], [.wr ⟨.sc, 4⟩ 1 1, .rd ⟨.sc, 4⟩ 0]]

/-- **Two instructions of `sbMixCode` that may race, apart races counted, are in one thread**: at
one location, one a write, not both atomic or with apart modes. -/
theorem sbMix_pair {a b : Eid} {ia ib : InsW} (ha : insAtW sbMixCode a = some ia)
    (hb : insAtW sbMixCode b = some ib) (hl : ia.loc = ib.loc) (hw : (ia.isW || ib.isW) = true)
    (hk : (!(ModeClass.atomic ia.md && ModeClass.atomic ib.md) ||
      ModeClass.apart ia.md ib.md) = true) : a.tid = b.tid := by
  obtain ⟨ta, ka⟩ := a
  obtain ⟨tb, kb⟩ := b
  rcases ta with _ | _ | ta <;> rcases tb with _ | _ | tb <;>
    first
      | rfl
      | (rcases ka with _ | _ | _ | ka <;> rcases kb with _ | _ | _ | kb <;>
          simp [insAtW, sbMixCode] at ha hb <;> subst ha hb <;> revert hl hw hk <;> decide)

/-- **The graphs of the mixed-size program have no race of either kind**: all accesses are atomic,
and its only apart pair (the write of `x` at width `4` and its read at width `2`) is in thread
`0`, ordered by program order. -/
theorem sbMix_freeA (H : Graph WMo Nat Nat Empty) (hP : (slProgW sbMixCode).runs H.lab) :
    H.RaceFreeA RC11.rs11 := by
  intro a b hr
  have ins : ∀ e x, H.loc? e = some x → ∃ i l, insAtW sbMixCode e = some i ∧ H.lab e = some l ∧
      i.gives l = true := fun e x he => by
    cases hl : H.lab e with
    | none => simp [Graph.loc?, hl] at he
    | some l =>
      have := hP e l hl
      cases hi : insAtW sbMixCode e with
      | none => rw [hi] at this; cases this
      | some i => rw [hi] at this; exact ⟨i, l, rfl, rfl, this⟩
  obtain ⟨x, hxa, hxb⟩ := hr.sameLoc
  obtain ⟨ia, la, hia, hla, hga⟩ := ins a x hxa
  obtain ⟨ib, lb, hib, hlb, hgb⟩ := ins b x hxb
  obtain ⟨hla1, hla2, hla3⟩ := InsW.gives_facts hga
  obtain ⟨hlb1, hlb2, hlb3⟩ := InsW.gives_facts hgb
  have hloc : ia.loc = ib.loc := by
    simp only [Graph.loc?, hla, hlb, Option.bind_some, hla1, hlb1, Option.some.injEq] at hxa hxb
    rw [hxa, hxb]
  have hmd : ∀ (p : WMo → Bool) (l : WL) (i : InsW), l.mode? = some i.md → l.md p = p i.md :=
    fun p l i h => by simp [Lab.md, h]
  have hw : (ia.isW || ib.isW) = true := by
    have : H.isW a ∨ H.isW b := by rcases hr with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> exact h
    rcases this with ⟨l, hl, h⟩ | ⟨l, hl, h⟩
    · rw [hla] at hl; cases hl; rw [hla3] at h; simp [h]
    · rw [hlb] at hl; cases hl; rw [hlb3] at h; simp [h]
  have hk : (!(ModeClass.atomic ia.md && ModeClass.atomic ib.md) ||
      ModeClass.apart ia.md ib.md) = true := by
    rcases hr with ⟨-, -, -, hna, -⟩ | ⟨-, -, -, ⟨la', lb', ha', hb', hap⟩, -⟩
    · have : ¬ (ModeClass.atomic ia.md = true ∧ ModeClass.atomic ib.md = true) :=
        fun ⟨h1, h2⟩ => hna ⟨⟨la, hla, by rw [hmd _ _ _ hla2]; exact h1⟩,
          ⟨lb, hlb, by rw [hmd _ _ _ hlb2]; exact h2⟩⟩
      cases h1 : ModeClass.atomic ia.md <;> cases h2 : ModeClass.atomic ib.md <;> simp_all
    · rw [hla] at ha'; cases ha'; rw [hlb] at hb'; cases hb'
      simp only [Lab.apart, hla2, hlb2] at hap
      simp [hap]
  have ht := sbMix_pair hia hib hloc hw hk
  have hne := hr.ne
  obtain ⟨hab, hba⟩ := hr.not_hb
  have hidx : a.idx ≠ b.idx := fun h => hne (by cases a; cases b; simp_all)
  rcases Nat.lt_or_gt_of_ne hidx with h | h
  · exact hab (RC11.po_sub_hb _ _ _ (sb_po ⟨ht, h, mem_of_lab hlb⟩))
  · exact hba (RC11.po_sub_hb _ _ _ (sb_po ⟨ht.symm, h, mem_of_lab hla⟩))

/-- **The SC graphs of the mixed-size program have no race of either kind.** -/
theorem sbMix_drf : (slProgW sbMixCode).ScRaceFreeA RC11.rs11 .anyValue :=
  fun H hP _ _ => sbMix_freeA H hP

/-- the weak outcome: both width-`4` SC reads see the initial value (no source) -/
def sbMixWThr : List (List WL) :=
  [[.wr ⟨.sc, 4⟩ 0 1, .rd ⟨.sc, 2⟩ 0 1, .rd ⟨.sc, 4⟩ 1 0], [.wr ⟨.sc, 4⟩ 1 1, .rd ⟨.sc, 4⟩ 0 0]]
/-- the graph of the weak outcome -/
abbrev sbMixWG : Graph WMo Nat Nat Empty := mkG sbMixWThr [(⟨0, 1⟩, ⟨0, 0⟩)] []

/-- Outside the narrow fragment: thread `0`'s accesses to `x` are atomic and apart. -/
theorem sbMixWG_not_sync : ¬ sbMixWG.ScSync := not_scSync_of_check (by decide +kernel)

/-- **The general DRF-SC theorem decides RC11 on the weak outcome**: it is SC-inconsistent, so
RC11-inconsistent. -/
theorem sbMixW_not_rc11 : ¬ (RC11.cat11 : Cat WMo Nat Nat Empty).cons .anyValue sbMixWG := fun hc =>
  (not_cons_of_checkPair (c := SC.cat) (src := .anyValue) (by decide +kernel) (by decide +kernel))
    (drf_sc11A (slProgW sbMixCode) sbMix_drf (runsW_of_check (by decide +kernel))
      (wfB_iff.mp (by decide +kernel)) hc (scModes_of_check (by decide +kernel))).2

/-- the checker agrees -/
example : ¬ (RC11.cat11 : Cat WMo Nat Nat Empty).cons .anyValue sbMixWG :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)

/-- an outcome both models accept: thread `1` reads `x = 1` -/
def sbMixOkThr : List (List WL) :=
  [[.wr ⟨.sc, 4⟩ 0 1, .rd ⟨.sc, 2⟩ 0 1, .rd ⟨.sc, 4⟩ 1 0], [.wr ⟨.sc, 4⟩ 1 1, .rd ⟨.sc, 4⟩ 0 1]]
/-- the graph of that outcome -/
abbrev sbMixOkG : Graph WMo Nat Nat Empty :=
  mkG sbMixOkThr [(⟨0, 1⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩)] []

/-- **General DRF-SC on a graph of the program**: no race of either kind, and SC-consistent. -/
theorem sbMixOk : sbMixOkG.RaceFreeA RC11.rs11 ∧
    (SC.cat : Cat WMo Nat Nat Empty).cons .anyValue sbMixOkG :=
  drf_sc11A (slProgW sbMixCode) sbMix_drf (runsW_of_check (by decide +kernel))
    (wfB_iff.mp (by decide +kernel)) (cons_of_check (by decide +kernel) (by decide +kernel))
    (scModes_of_check (by decide +kernel))

/-! ## The `freeze` self-justification -/

/-- both reads return `1`, each from the other thread's write -/
def selfJustThr : Thr := [initNa 2, [.rd .na 0 1, .wr .na 1 1], [.rd .na 1 1, .wr .na 0 1]]
/-- the self-justifying graph -/
abbrev selfJust : FVM.Tests.Concurrency.Model.Gr :=
  mkG selfJustThr [(⟨1, 0⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem selfJust_racy : ¬ selfJust.RaceFree RC11.rs11 :=
  racy_of_check (by decide +kernel) (by decide +kernel)
theorem selfJust_not_rc11 : ¬ Allowed .forbidden rc11 selfJustThr [] :=
  forbidden (by decide +kernel)
theorem selfJust_not_sc : ¬ Allowed .forbidden sc selfJustThr [] :=
  forbidden (by decide +kernel)

/-- the program's SC graph: both read `0` and write nothing -/
def selfJustScThr : Thr := [initNa 2, [.rd .na 0 0], [.rd .na 1 0]]
/-- the graph of the program's SC run -/
abbrev selfJustSc : FVM.Tests.Concurrency.Model.Gr := mkG selfJustScThr [(⟨1, 0⟩, ⟨0, 0⟩), (⟨2, 0⟩, ⟨0, 1⟩)] []

example : sc.cons .forbidden selfJustSc := cons_of_check (by decide +kernel) (by decide +kernel)
example : selfJustSc.RaceFree RC11.rs11 := raceFree_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.DRF
