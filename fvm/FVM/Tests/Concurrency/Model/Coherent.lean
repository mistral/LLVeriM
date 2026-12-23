import FVM.Libraries.Concurrency.Model.Coherent
import FVM.Tests.Concurrency.Model.Check

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Coherent`

Modes with one order outside coherence (`Mu`: non-atomic, exempt, relaxed, acquire, release,
sequentially consistent, and the order of a bookkeeping access), and the same orders with the
classifiers of coherence and bookkeeping left at their defaults (`MuD`, every mode coherent);
`atDefault` maps a program's modes to them. Toy models, with program order as happens-before
(`Concurrency.Model` has no weak model of its own): `plain` (`irrefl (po ; eco?)` and
`irrefl atomicity`), `filtered` (the same over `ecoCoherent` and `atomicityCoherent`, and the
visibility axioms over `po`), `filterOnly` (without the visibility axioms) and `fromReads` (the
hidden-write axiom in its from-reads form, `irrefl (frAll ; po)`). Location `x` is `0`; thread `0`
writes `x := 0` and spawns the others. Verdicts by kernel evaluation over every reads-from and
coherence choice (`FVM.Tests.Concurrency.Model.Check`):

* **CoRR with two exempt reads** (`corr`: `x := 1 ‖ r1 = x; r2 = x`, `r1 = 1`, `r2 = 0`): allowed
  filtered, forbidden by `plain`, and forbidden filtered at the default classifier.
* **An exempt read of a write coherence-before a write of its own thread** (`coWR`:
  `x := 1 ‖ x := 2; r = x ‖ s1 = x; s2 = x`, `r = 1`, `s1 = 1`, `s2 = 2`; the relaxed reads put
  `x := 1` before `x := 2` in coherence): allowed filtered, since no happens-before hides `x := 1`
  from `r`; forbidden by `plain`, and by the from-reads form of the hidden-write axiom.
* **An exempt read of a hidden write** (`hidden`: `x := 1; x := 2; r = x`, `r = 1`) and **of a
  write it happens before** (`future`: `r = x; x := 1`, `r = 1`): forbidden filtered, allowed by
  `filterOnly`: the visibility axioms forbid them.
* At the default classifier the filtered relations are the unfiltered ones, and `filtered` is
  `plain` on every well-formed graph.
-/

open FVM.Concurrency.Check (Allowed allowed_of_verdict not_allowed_of_verdict)

namespace FVM.Tests.Concurrency.Model.Coherent

open FVM.Concurrency RE
open FVM.Tests.Concurrency.Model

/-- non-atomic, exempt from coherence, relaxed, acquire, release, sequentially consistent, and a
bookkeeping access's -/
inductive Mu where
  | na | ex | rlx | acq | rel | sc | bk
  deriving DecidableEq, Repr

instance : ModeClass Mu where
  atomic | .na => false | _ => true
  rel | .rel | .sc => true | _ => false
  acq | .acq | .sc => true | _ => false
  sc | .sc => true | _ => false
  coherent | .ex => false | _ => true
  bookkeeping | .bk => true | _ => false

/-- the same orders, with `coherent` and `bookkeeping` at their defaults -/
structure MuD where
  mu : Mu
  deriving DecidableEq, Repr

instance : ModeClass MuD where
  atomic m := ModeClass.atomic m.mu
  rel m := ModeClass.rel m.mu
  acq m := ModeClass.acq m.mu
  sc m := ModeClass.sc m.mu

abbrev LU := Lab Mu Nat Nat Empty
abbrev LD := Lab MuD Nat Nat Empty

/-- thread `0`: writes `x := 0` and spawns threads `1` to `k` -/
def initU (k : Nat) : List LU := [.wr .rel 0 0] ++ (List.range k).map (.spawn ·.succ)

/-- the program with its modes at the default classifiers -/
def atDefault (thr : List (List LU)) : List (List LD) := thr.map (·.map (Lab.mapMd MuD.mk))

/-! ## The classifiers on labels -/

#guard (Lab.rd Mu.rlx 0 0 : LU).isCoherent && (Lab.fence Mu.sc : LU).isCoherent
#guard !(Lab.rd Mu.ex 0 0 : LU).isCoherent && !(Lab.wr Mu.ex 0 0 : LU).isCoherent
#guard !(Lab.spawn 1 : LU).isCoherent && (Lab.rd ⟨.ex⟩ 0 0 : LD).isCoherent
#guard (Lab.wr Mu.bk 1 1 : LU).isBookkeeping && !(Lab.fence Mu.bk : LU).isBookkeeping
#guard !(Lab.wr Mu.rlx 1 1 : LU).isBookkeeping && !(Lab.wr ⟨.bk⟩ 1 1 : LD).isBookkeeping

/-! ## Toy models -/

section Models
variable {Md : Type} [ModeClass Md]

/-- coherence and atomicity, unfiltered -/
def plain : Cat Md Nat Nat Empty :=
  { axs := [.irrefl (seq po (opt eco)), .irrefl atomicity], hb := po }

/-- coherence and atomicity among coherent events, and what a read may see -/
def filtered : Cat Md Nat Nat Empty :=
  { axs := [.irrefl (seq po (opt ecoCoherent)), .irrefl atomicityCoherent] ++
      Cat.visibilityAxioms po,
    hb := po }

/-- coherence and atomicity among coherent events alone -/
def filterOnly : Cat Md Nat Nat Empty :=
  { axs := [.irrefl (seq po (opt ecoCoherent)), .irrefl atomicityCoherent], hb := po }

/-- the filtered model with the hidden-write axiom in its from-reads form -/
def fromReads : Cat Md Nat Nat Empty :=
  { axs := [.irrefl (seq po (opt ecoCoherent)), .irrefl atomicityCoherent, .irrefl (seq rf po),
      .irrefl (seq frAll po)],
    hb := po }

end Models

/-! ## CoRR with exempt reads -/

def corr : List (List LU) := [initU 2, [.wr .rlx 0 1], [.rd .ex 0 1, .rd .ex 0 0]]

/-- **Two exempt reads may read against coherence**, filtered. -/
theorem corr_filtered : Allowed .forbidden filtered corr [] :=
  allowed_of_verdict (by decide +kernel)

theorem corr_plain : ¬ Allowed .forbidden plain corr [] :=
  not_allowed_of_verdict (by decide +kernel)

/-- **At the default classifier the filter forbids CoRR**, as the unfiltered model does. -/
theorem corr_default : ¬ Allowed .forbidden filtered (atDefault corr) [] :=
  not_allowed_of_verdict (by decide +kernel)

/-! ## An exempt read of a write coherence-before, not happens-before, a write of its thread -/

def coWR : List (List LU) :=
  [initU 3, [.wr .rlx 0 1], [.wr .rlx 0 2, .rd .ex 0 1], [.rd .rlx 0 1, .rd .rlx 0 2]]

/-- **No happens-before hides the write**, so the exempt read may see it, filtered. -/
theorem coWR_filtered : Allowed .forbidden filtered coWR [] :=
  allowed_of_verdict (by decide +kernel)

theorem coWR_plain : ¬ Allowed .forbidden plain coWR [] :=
  not_allowed_of_verdict (by decide +kernel)

/-- **The from-reads form of the hidden-write axiom forbids it**: why the axiom reads
happens-before. -/
theorem coWR_fromReads : ¬ Allowed .forbidden fromReads coWR [] :=
  not_allowed_of_verdict (by decide +kernel)

/-! ## Exempt reads of a hidden write and of a later write -/

def hidden : List (List LU) := [initU 1, [.wr .rlx 0 1, .wr .rlx 0 2, .rd .ex 0 1]]

/-- **An exempt read of a hidden write is forbidden**, filtered. -/
theorem hidden_filtered : ¬ Allowed .forbidden filtered hidden [] :=
  not_allowed_of_verdict (by decide +kernel)

/-- **Without the visibility axioms the filter allows it.** -/
theorem hidden_filterOnly : Allowed .forbidden filterOnly hidden [] :=
  allowed_of_verdict (by decide +kernel)

def future : List (List LU) := [initU 1, [.rd .ex 0 1, .wr .rlx 0 1]]

theorem future_filtered : ¬ Allowed .forbidden filtered future [] :=
  not_allowed_of_verdict (by decide +kernel)

theorem future_filterOnly : Allowed .forbidden filterOnly future [] :=
  allowed_of_verdict (by decide +kernel)

/-! ## At the default classifier, the filtered model is the model -/

example (G : Graph MuD Nat Nat Empty) (hG : G.Wf) :
    (ecoCoherent : RE MuD Nat Nat Empty).den G = eco.den G :=
  den_ecoCoherent hG (Graph.allCoherent_of (fun _ => rfl) G)

example (G : Graph MuD Nat Nat Empty) (hG : G.Wf) :
    (atomicityCoherent : RE MuD Nat Nat Empty).den G = atomicity.den G :=
  den_atomicityCoherent hG (Graph.allCoherent_of (fun _ => rfl) G)

example (G : Graph MuD Nat Nat Empty) :
    (programEvents : RE MuD Nat Nat Empty).den G = (RE.id : RE MuD Nat Nat Empty).den G :=
  den_programEvents_of (fun _ => rfl)

/-- **`plain` with the visibility axioms is `plain`**, on every well-formed graph. -/
example (src : Sourceless) (G : Graph Mu Nat Nat Empty) (hG : G.Wf) :
    ({ plain with axs := plain.axs ++ Cat.visibilityAxioms po } : Cat Mu Nat Nat Empty).cons src G
      ↔ plain.cons src G :=
  Cat.cons_append_visibilityAxioms src plain List.mem_cons_self hG

/-- **At the default classifier, `filtered` is `plain`**, on every well-formed graph. -/
example (src : Sourceless) (G : Graph MuD Nat Nat Empty) (hG : G.Wf) :
    (filtered : Cat MuD Nat Nat Empty).cons src G ↔ plain.cons src G := by
  have hC := Graph.allCoherent_of (fun _ => rfl) G
  rw [← Cat.cons_append_visibilityAxioms src plain List.mem_cons_self hG]
  simp only [Cat.cons, filtered, plain, List.cons_append, List.mem_cons, forall_eq_or_imp,
    Ax.holds, den, opt, den_ecoCoherent hG hC, den_atomicityCoherent hG hC]

end FVM.Tests.Concurrency.Model.Coherent
