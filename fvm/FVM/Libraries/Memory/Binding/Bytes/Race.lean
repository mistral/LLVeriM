import FVM.Libraries.Memory.Binding.Bytes.Lab
import FVM.Libraries.Memory.Binding.Sim
import FVM.Libraries.Memory.Binding.LogSteps

/-!
# Race freedom from the pool logic over byte labels

Accesses judged byte by byte (`ILab.expand`, `FVM.Libraries.Memory.Binding.Bytes.Lab`) are at byte
modes that keep the access's extent. Two byte modes of different extents are apart
(`ByteMode.apart_def`): RC11's synchronisation takes only reads-from steps between byte modes that
are not apart (`RE.rfS`). No byte instance has the no-apart hypothesis of `PSpec.race_free_graph`
(`ByteMode.not_noApart`).

Race freedom from the pool logic (`FVM.Libraries.Memory.Binding.LogicRace`) asks only that each
synchronisation's chain of updates act together (`WritesNapart`), which a proof gets from the
writes to its guards having modes of one class (`PSpec.GuardModes`). Over byte labels a cell's
class is the byte modes of one extent (`ByteMode.OfExt`, not apart when their access modes are
not: `ByteMode.apart_of_ofExt`):

* `race_free_bytes`: a program proved with the guard discipline whose atomic accesses to each
  byte are parts of accesses of one extent (`PSpec.AtomIn` with `ByteMode.OfExt`: a mutex's lock
  word taken and released only by four-byte compare-exchanges and exchanges, say) has graphs with
  no two atomic bytes of different extents at one cell (`Graph.NoApartAtomics`), no data race and
  no apart race (`Graph.ApartRace`, the mixed-size race), under RC11's happens-before and SC's.
  Other cells may be accessed plainly in any size: the guard discipline orders those accesses.
* `drf_sc_bytesA`: plain DRF-SC over byte labels for such a proof (`PSpec.drf_scA_modes`,
  `FVM.Libraries.Memory.Binding.Sim`), for the SC graphs its runs realize: an RC11-consistent
  graph of the program whose synchronising bytes are sequentially consistent (`Graph.ScModes`)
  has no data race and no apart race, and is SC-consistent. The graph may have atomic bytes of
  different extents at one cell (a two-byte atomic access inside a four-byte one, ordered by
  happens-before): it need not be a run's graph, so `PSpec.AtomIn` says nothing of it.
  `drf_sc_bytes` is its form for a graph with no such pair (`Graph.ScSync`).

The race theorems hold for access modes no two of which are apart (`hmd`, by default proved by
`rfl` for a mode class with the default `apart`): only the extents then make byte modes apart.

The absence of data races alone needs one extent only for the writes to the guards
(`PSpec.race_free_graph_modes` with `PSpec.GuardModes` and `ByteMode.OfExt`).

**The byte accesses of a step.** A client proved over an instance's heap logs its accesses step by
step (`Prog.withLog`, `PSpec.withLog`, `FVM.Libraries.Memory.Binding.LogSteps`), each step's
accesses as the instance labels them: an access's label expanded to its bytes (`ILab.expand`) and
read as the pool's memory events (`ILab.accesses`, `BLab.access?`).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM.Memory
open ByteInit (v₀)

namespace ByteMode

variable {Md Blk : Type} [ModeClass Md] [DecidableEq Blk]

/-- **The byte modes of one extent**: those of the bytes of an access of location `x`. -/
def OfExt (x : AccLoc Blk) (m : ByteMode Md Blk) : Prop := m.acc = x

/-- **Byte modes of one extent are not apart** when their access modes are not: accesses of the
exact same bytes act together (`AccLoc.not_mixed_self`). -/
theorem apart_of_ofExt {x : AccLoc Blk} {m m' : ByteMode Md Blk} (h : m.OfExt x)
    (h' : m'.OfExt x) (hmd : ModeClass.apart m.md m'.md = false := by rfl) :
    ModeClass.apart m m' = false := by
  unfold OfExt at h h'
  rw [apart_def, hmd, h, h', AccLoc.not_mixed_self, Bool.false_or]

/-- **Byte modes have apart pairs**: a four-byte and a two-byte access at one address. So the
no-apart hypothesis of `PSpec.race_free_graph` fails for every byte instance. -/
theorem not_noApart [Inhabited Md] [Inhabited Blk] :
    ¬ ∀ m m' : ByteMode Md Blk, ModeClass.apart m m' = false := fun h => by
  have := h ⟨default, 0, { blk := default, off := 0, size := 4 }, 0⟩
    ⟨default, 0, { blk := default, off := 0, size := 2 }, 0⟩
  simp [apart_def, AccLoc.mixed, AccLoc.overlaps] at this

end ByteMode

section Race

variable {Md Blk : Type} [ModeClass Md] [DecidableEq Blk]
  {μ Bk Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Bk (ByteLoc Blk) Cell Info Γ Op Err] {σ ε E C R X V O : Type}
  {p : Prog σ μ ε E C R (Access (ByteLoc Blk) V (ByteMode Md Blk))}

/-- **A program proved with the guard discipline over byte labels, whose atomic accesses to each
byte are parts of accesses of one extent `ex`, has graphs with no race, apart races included**:
for every run from a configuration satisfying the pool invariant, every graph whose events are
the run's (`labsOf`) and whose updates read the last write before them (`RfLast`) has no two
atomic bytes of different extents at one cell, and no data race nor apart race under RC11's
happens-before, for a release sequence that goes on through chains of synchronising updates
(`rs11`, `rs20`), and under SC's (`PSpec.race_free_graph_atom`). -/
theorem race_free_bytes (sp : PSpec p X) {Sh : ByteLoc Blk → Prop} {gd : ByteLoc Blk → ByteLoc Blk}
    (hG : sp.Guarded Sh gd) {ex : ByteLoc Blk → AccLoc Blk}
    (hA : sp.AtomIn fun y (m : ByteMode Md Blk) => m.OfExt (ex y))
    {po : POrc} {g₀ : Ghost X} {k₀ kf : Cfg σ μ E C R}
    {Lf : List (Ev E (Access (ByteLoc Blk) V (ByteMode Md Blk)))} (h₀ : PInv sp po g₀ k₀)
    (hNR : NoReuse p po k₀) (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) (hrf : RfLast obs Lf G)
    {rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O} (hrs : RsChain rs)
    (hmd : ∀ a b : Md, ModeClass.apart a b = false := by intro _ _; rfl) :
    G.NoApartAtomics ∧
      (¬ G.Racy ((RC11.hb rs).den G) ∧ G.ApartFree ((RC11.hb rs).den G)) ∧
      (¬ G.Racy ((SC.cat : Cat (ByteMode Md Blk) (ByteLoc Blk) V O).hb.den G) ∧
        G.ApartFree ((SC.cat : Cat (ByteMode Md Blk) (ByteLoc Blk) V O).hb.den G)) :=
  sp.race_free_graph_atom hG
  (fun l _ _ h h' => ByteMode.apart_of_ofExt (x := ex l) h h' (hmd _ _)) hA h₀ hNR hr obs
    hn hthr hrf hrs

/-- **Plain DRF-SC over byte labels for a guarded proof whose atomic accesses to each byte have
one extent, races of either kind counted**: for a program given by its label functions
(`GraphProg`) whose SC graphs the runs realize (`Realizes`), an RC11-consistent graph of it whose
synchronising bytes are `seq_cst` (`Graph.ScModes`) has no data race and no apart race, and is
SC-consistent (`PSpec.drf_scA_modes`). The graph may have atomic bytes of different extents at
one cell. -/
theorem drf_sc_bytesA [ScLaws Md] (sp : PSpec p X) {Sh : ByteLoc Blk → Prop}
    {gd : ByteLoc Blk → ByteLoc Blk} (hG : sp.Guarded Sh gd) {ex : ByteLoc Blk → AccLoc Blk}
    (hA : sp.AtomIn fun y (m : ByteMode Md Blk) => m.OfExt (ex y))
    {k₀ : Cfg σ μ E C R} (h₀ : ∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀)
    (hNR : ∀ po, NoReuse p po k₀) (obs : E → Option O) {rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O}
    (hok : RsOk rs) (hrs : RsChain rs) (Pg : GraphProg (ByteMode Md Blk) (ByteLoc Blk) V O)
    {src : Sourceless}
    (hreal : ∀ H : Graph (ByteMode Md Blk) (ByteLoc Blk) V O, Pg.runs H.lab → H.Wf →
      (SC.cat : Cat (ByteMode Md Blk) (ByteLoc Blk) V O).cons src H → Realizes p k₀ obs H)
    {G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O} (hP : Pg.runs G.lab) (hW : G.Wf)
    (hc : (RC11.cat rs).cons src G) (hsync : G.ScModes)
    (hmd : ∀ a b : Md, ModeClass.apart a b = false := by intro _ _; rfl) :
    G.RaceFreeA rs ∧ (SC.cat : Cat (ByteMode Md Blk) (ByteLoc Blk) V O).cons src G :=
  sp.drf_scA_modes hG
  (fun l _ _ h h' => ByteMode.apart_of_ofExt (x := ex l) h h' (hmd _ _)) hA h₀ hNR obs hok hrs Pg
    hreal hP hW hc hsync

/-- **Plain DRF-SC over byte labels, for a graph with no atomic bytes of different extents at one
cell** (`Graph.ScSync`): `drf_sc_bytesA`, whose conclusion is then no data race
(`RaceFreeA.raceFree`) and no apart race. -/
theorem drf_sc_bytes [ScLaws Md] (sp : PSpec p X) {Sh : ByteLoc Blk → Prop}
    {gd : ByteLoc Blk → ByteLoc Blk} (hG : sp.Guarded Sh gd) {ex : ByteLoc Blk → AccLoc Blk}
    (hA : sp.AtomIn fun y (m : ByteMode Md Blk) => m.OfExt (ex y))
    {k₀ : Cfg σ μ E C R} (h₀ : ∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀)
    (hNR : ∀ po, NoReuse p po k₀) (obs : E → Option O) {rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O}
    (hok : RsOk rs) (hrs : RsChain rs) (Pg : GraphProg (ByteMode Md Blk) (ByteLoc Blk) V O)
    {src : Sourceless}
    (hreal : ∀ H : Graph (ByteMode Md Blk) (ByteLoc Blk) V O, Pg.runs H.lab → H.Wf →
      (SC.cat : Cat (ByteMode Md Blk) (ByteLoc Blk) V O).cons src H → Realizes p k₀ obs H)
    {G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O} (hP : Pg.runs G.lab) (hW : G.Wf)
    (hc : (RC11.cat rs).cons src G) (hsync : G.ScSync)
    (hmd : ∀ a b : Md, ModeClass.apart a b = false := by intro _ _; rfl) :
    G.RaceFree rs ∧ G.ApartFree ((RC11.hb rs).den G) ∧
      (SC.cat : Cat (ByteMode Md Blk) (ByteLoc Blk) V O).cons src G :=
  have h := drf_sc_bytesA sp hG hA h₀ hNR obs hok hrs Pg hreal hP hW hc hsync.scModes hmd
  ⟨h.1.raceFree, h.1.apartFree, h.2⟩

end Race

/-! ## The byte accesses of a step -/

section Accesses

/-- An access at byte labels: the pool's memory event over byte modes and byte locations. -/
abbrev ByteAcc (Md Blk V : Type) := Access (ByteLoc Blk) V (ByteMode Md Blk)

/-- **A byte label as the pool's memory event**: a read, a write, a read-modify-write or a fence;
`none` for the labels with no memory effect. -/
def BLab.access? {Md Blk V O : Type} : BLab Md Blk V O → Option (ByteAcc Md Blk V)
  | .rd m x v => some (.read x v m)
  | .wr m x v => some (.write x v m)
  | .upd m x vr vw => some (.update x vr vw m)
  | .fence m => some (.fence m)
  | _ => none

/-- **The byte accesses of an access's label**, in group `g`: its byte labels (`ILab.expand`) as
the pool's memory events. -/
def ILab.accesses {Md Blk V O : Type} [Inhabited Blk] [ByteInit V] (g : Nat)
    (l : ILab Md Blk V O) : List (ByteAcc Md Blk V) :=
  (ILab.expand g l).filterMap BLab.access?

section
variable {Md Blk V O : Type} [Inhabited Blk] [ByteInit V] {g : Nat} {m : Md} {x : AccLoc Blk}
  {w : ByteAcc Md Blk V}

/-- A byte access of a read: a read of one of its bytes, at its mode, in its group. -/
theorem ILab.mem_accesses_rd {v : List V} (h : w ∈ ILab.accesses (O := O) g (.rd m x v)) :
    ∃ i < x.size, w = .read (x.byte i) (v.getD i v₀) ⟨m, g, x, i⟩ := by
  simp only [ILab.accesses, ILab.expand, List.mem_filterMap, List.mem_map, List.mem_range] at h
  obtain ⟨b, ⟨i, hi, rfl⟩, hb⟩ := h
  exact ⟨i, hi, (Option.some.inj hb).symm⟩

/-- A byte access of a write: a write of one of its bytes, at its mode, in its group. -/
theorem ILab.mem_accesses_wr {v : List V} (h : w ∈ ILab.accesses (O := O) g (.wr m x v)) :
    ∃ i < x.size, w = .write (x.byte i) (v.getD i v₀) ⟨m, g, x, i⟩ := by
  simp only [ILab.accesses, ILab.expand, List.mem_filterMap, List.mem_map, List.mem_range] at h
  obtain ⟨b, ⟨i, hi, rfl⟩, hb⟩ := h
  exact ⟨i, hi, (Option.some.inj hb).symm⟩

/-- A byte access of a read-modify-write: an update of one of its bytes, at its mode, in its
group. -/
theorem ILab.mem_accesses_upd {vr vw : List V}
    (h : w ∈ ILab.accesses (O := O) g (.upd m x vr vw)) :
    ∃ i < x.size, w = .update (x.byte i) (vr.getD i v₀) (vw.getD i v₀) ⟨m, g, x, i⟩ := by
  simp only [ILab.accesses, ILab.expand, List.mem_filterMap, List.mem_map, List.mem_range] at h
  obtain ⟨b, ⟨i, hi, rfl⟩, hb⟩ := h
  exact ⟨i, hi, (Option.some.inj hb).symm⟩

/-- **The first byte of a read-modify-write is updated.** -/
theorem ILab.upd_mem_accesses {vr vw : List V} (hx : 0 < x.size) :
    .update (x.byte 0) (vr.getD 0 v₀) (vw.getD 0 v₀) ⟨m, g, x, 0⟩ ∈
      ILab.accesses (O := O) g (.upd m x vr vw) := by
  simp only [ILab.accesses, ILab.expand, List.mem_filterMap, List.mem_map, List.mem_range]
  exact ⟨_, ⟨0, hx, rfl⟩, rfl⟩

end

end Accesses

end FVM.Memory.Binding
