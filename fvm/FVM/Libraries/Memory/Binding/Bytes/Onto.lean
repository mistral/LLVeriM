import FVM.Libraries.Memory.Binding.Bytes.Req
import FVM.Libraries.Memory.Binding.Pool

/-!
# Decoder completeness of the byte bindings

The byte bindings' decoder is complete at the level of labels (`Binding.Lawful.choose_onto`) for
**every model** (`byte_choose_onto`): whatever admissible accesses give a request's labels and keep
the log `pre`-consistent (`Binding.PreExt`), the decoder has a choice whose accesses give the same
graph. Admissible is one key per untorn request (`OneKey`, the bindings' `Binding.adm`): accesses
that give an untorn request's bytes different keys are not ones the guessing memory makes, and the
decoder does not offer the graphs they would give (a torn exchange), though the models may accept
them.

* **The choice read off the accesses** (`BReq.chOf`): each byte's value and source from the access
  at that byte, each write's key from its key (`0` for a keyless write), which an untorn request
  reads at its first byte (`keyIx`, `getD_wk_keyIx`).
* **Its accesses are the given ones, normalized** (`accs_chOf`): `BAcc.norm` forgets what no graph
  reads (a read's write key, a write's source) and keys a keyless write. Labels and sources are
  kept, keys too where there is one, so the normalized log is `pre`-consistent with the given one
  (`Binding.pre_rekey`, from `poolGraph_rekey`: a keyless write of a well-formed graph is the only
  write at its location).
* **The log before is already normal** (`map_norm_of_greaches`): the guessing memory's accesses
  are (`norm_accs`).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open ByteInit (v₀)

variable {Md Blk V E O : Type}

/-- The label of an access of the guessing memory, its mode the byte mode (`Binding.alab` of the
byte bindings). -/
abbrev BAcc.lab (a : BAcc Md Blk V) : BLab Md Blk V O :=
  (Access.lab a : Lab (AMd Md Blk) (ByteLoc Blk) V O).mapMd Prod.fst

/-- **An access with what no graph reads normalized**: a read's write key and a write's source
forgotten, a fence's keys forgotten, a keyless write keyed `0`. -/
def BAcc.norm : BAcc Md Blk V → BAcc Md Blk V
  | .read l v (m, s, _) => .read l v (m, s, none)
  | .write l v (m, _, k) => .write l v (m, none, some (k.getD 0))
  | .update l vr vw (m, s, k) => .update l vr vw (m, s, some (k.getD 0))
  | .fence (m, _, _) => .fence (m, none, none)

/-- The byte choice an access makes: the value it reads (the initial value for one that reads
nothing) and the source it names. -/
def BAcc.ch [ByteInit V] : BAcc Md Blk V → BCh V
  | .read _ v (_, s, _) | .update _ v _ (_, s, _) => (v, s)
  | _ => (v₀, none)

/-- The coherence key of an access, `0` when it has none. -/
def BAcc.wk : BAcc Md Blk V → Nat
  | .write _ _ (_, _, k) | .update _ _ _ (_, _, k) => k.getD 0
  | _ => 0

/-- **The choice of a request read off accesses**: per byte, the value read and the source of the
access at that byte, and its key. -/
def BReq.chOf [ByteInit V] : {β : Type} → (q : BReq Md Blk V β) → List (BAcc Md Blk V) → q.Ch
  | _, .read .., as => as.map BAcc.ch
  | _, .write .., as => as.map BAcc.wk
  | _, .upd .., as => (as.map BAcc.ch, as.map BAcc.wk)
  | _, .fence .., _ => ()

/-! ## What an access's label tells of it -/

section Shape

theorem norm_of_rd [ByteInit V] {a : BAcc Md Blk V} {mb : ByteMode Md Blk} {l : ByteLoc Blk}
    {w : V}
    (h : (BAcc.lab a : BLab Md Blk V O) = .rd mb l w) :
    a.norm = .read l w (mb, a.ch.2, none) ∧ a.ch.1 = w := by
  rcases a with ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', vr, vw, ⟨mb', s, k⟩⟩ |
      ⟨mb', s, k⟩ <;>
    simp [BAcc.lab, Access.lab, Lab.mapMd] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem norm_of_wr {a : BAcc Md Blk V} {mb : ByteMode Md Blk} {l : ByteLoc Blk} {w : V}
    (h : (BAcc.lab a : BLab Md Blk V O) = .wr mb l w) :
    a.norm = .write l w (mb, none, some a.wk) := by
  rcases a with ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', vr, vw, ⟨mb', s, k⟩⟩ |
      ⟨mb', s, k⟩ <;>
    simp [BAcc.lab, Access.lab, Lab.mapMd] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem norm_of_upd [ByteInit V] {a : BAcc Md Blk V} {mb : ByteMode Md Blk} {l : ByteLoc Blk}
    {vr vw : V}
    (h : (BAcc.lab a : BLab Md Blk V O) = .upd mb l vr vw) :
    a.norm = .update l vr vw (mb, a.ch.2, some a.wk) ∧ a.ch.1 = vr := by
  rcases a with ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', vr', vw', ⟨mb', s, k⟩⟩ |
      ⟨mb', s, k⟩ <;>
    simp [BAcc.lab, Access.lab, Lab.mapMd] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem norm_of_fence {a : BAcc Md Blk V} {mb : ByteMode Md Blk}
    (h : (BAcc.lab a : BLab Md Blk V O) = .fence mb) :
    a.norm = .fence (mb, none, none) := by
  rcases a with ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', vr, vw, ⟨mb', s, k⟩⟩ |
      ⟨mb', s, k⟩ <;>
    simp [BAcc.lab, Access.lab, Lab.mapMd] at h
  subst h
  rfl

/-- A list mapped to a map over `range n` has `n` entries, entry `i` mapped to the `i`-th. -/
theorem eq_range_of_map {α γ : Type} {f : α → γ} {as : List α} {n : Nat} {F : Nat → γ}
    (h : as.map f = (List.range n).map F) :
    as.length = n ∧ ∀ i (hi : i < as.length), f as[i] = F i := by
  have hl : as.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simpa [hi, hl ▸ hi] using this

theorem getD_map_eq {α γ : Type} (f : α → γ) {as : List α} {i : Nat} (hi : i < as.length)
    (d : γ) : (as.map f).getD i d = f as[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

variable [ModeClass Md] [DecidableEq Blk]

/-- A write's untorn key is its key when its mode is untorn. -/
theorem akey_of_wr {a : BAcc Md Blk V} {mb : ByteMode Md Blk} {l : ByteLoc Blk} {w : V}
    (h : (BAcc.lab a : BLab Md Blk V O) = .wr mb l w) :
    a.akey = if ModeClass.untorn mb then some a.wk else none := by
  rcases a with ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', vr, vw, ⟨mb', s, k⟩⟩ |
      ⟨mb', s, k⟩ <;>
    simp [BAcc.lab, Access.lab, Lab.mapMd] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- So is an update's. -/
theorem akey_of_upd {a : BAcc Md Blk V} {mb : ByteMode Md Blk} {l : ByteLoc Blk} {vr vw : V}
    (h : (BAcc.lab a : BLab Md Blk V O) = .upd mb l vr vw) :
    a.akey = if ModeClass.untorn mb then some a.wk else none := by
  rcases a with ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', w', ⟨mb', s, k⟩⟩ | ⟨l', vr', vw', ⟨mb', s, k⟩⟩ |
      ⟨mb', s, k⟩ <;>
    simp [BAcc.lab, Access.lab, Lab.mapMd] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **The key the choice read off accesses gives byte `i`** is that byte's own key, when the
accesses have one key per untorn request (`OneKey`) and each is untorn exactly when `m` is. -/
theorem getD_wk_keyIx {as : List (BAcc Md Blk V)} (hk : OneKey as) {m : Md}
    (hak : ∀ j (hj : j < as.length),
      as[j].akey = if ModeClass.untorn m then some as[j].wk else none)
    {i : Nat} (hi : i < as.length) : (as.map BAcc.wk).getD (keyIx m i) 0 = as[i].wk := by
  unfold keyIx
  by_cases hm : ModeClass.untorn m = true
  · simp only [hm, ↓reduceIte]
    have h0 : 0 < as.length := by omega
    rw [getD_map_eq _ h0]
    exact hk _ (List.getElem_mem h0) _ (List.getElem_mem hi) _ _
      (by rw [hak 0 h0]; simp only [hm, ↓reduceIte]) (by rw [hak i hi]; simp only [hm, ↓reduceIte])
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    exact getD_map_eq _ hi 0

end Shape

variable [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V]

/-! ## The accesses of the choice read off accesses -/

/-- **The choice read off accesses that give a request's labels, with one key per untorn request,
makes those accesses, normalized.** -/
theorem accs_chOf {β : Type} (q : BReq Md Blk V β) (v : β) (as : List (BAcc Md Blk V))
    (h : as.map (BAcc.lab (O := O)) = q.qlab v) (hk : OneKey as) :
    q.accs (q.chOf as) = as.map BAcc.norm := by
  cases q with
  | read m g x =>
    simp only [BReq.qlab, BReq.ilab, BReq.grp, ILab.expand] at h
    obtain ⟨hl, hi⟩ := eq_range_of_map h
    refine List.ext_getElem (by simp [BReq.accs, hl]) fun i h1 h2 => ?_
    have h2' : i < as.length := by simpa using h2
    obtain ⟨hn, hv⟩ := norm_of_rd (hi i h2')
    simp only [BReq.accs, BReq.chOf, List.getElem_map, List.getElem_range,
      getD_map_eq _ h2', hn, hv]
  | write m g x bs =>
    simp only [BReq.qlab, BReq.ilab, BReq.grp, ILab.expand] at h
    obtain ⟨hl, hi⟩ := eq_range_of_map h
    have hak : ∀ j (hj : j < as.length),
        as[j].akey = if ModeClass.untorn m then some as[j].wk else none :=
      fun j hj => akey_of_wr (hi j hj)
    refine List.ext_getElem (by simp [BReq.accs, hl]) fun i h1 h2 => ?_
    have h2' : i < as.length := by simpa using h2
    have hn := norm_of_wr (hi i h2')
    simp only [BReq.accs, BReq.chOf, List.getElem_map, List.getElem_range,
      getD_wk_keyIx hk hak h2', hn]
  | upd m mf g x f =>
    simp only [BReq.qlab, BReq.ilab, BReq.grp] at h
    -- the bytes the choice reads are the bytes the labels show
    have hvals : ∀ (F : Nat → BLab Md Blk V O),
        (as.map BAcc.lab = (List.range x.size).map F) →
        (∀ i (hi : i < as.length), (as[i].ch).1 = v.getD i v₀) →
        vals (as.map BAcc.ch) x.size = padB v x.size := by
      intro F hF hv
      obtain ⟨hl, -⟩ := eq_range_of_map hF
      unfold vals padB
      refine List.map_congr_left fun i hi => ?_
      simp only [List.mem_range] at hi
      rw [getD_map_eq _ (hl ▸ hi), hv i (hl ▸ hi)]
    cases hf : f (padB v x.size) with
    | some wb =>
      rw [hf] at h
      simp only [ILab.expand] at h
      obtain ⟨hl, hi⟩ := eq_range_of_map h
      have hv : ∀ i (hi' : i < as.length), (as[i].ch).1 = v.getD i v₀ :=
        fun i hi' => (norm_of_upd (hi i hi')).2
      have hf' : f (vals (as.map BAcc.ch) x.size) = some wb := by rw [hvals _ h hv, hf]
      have hak : ∀ j (hj : j < as.length),
          as[j].akey = if ModeClass.untorn m then some as[j].wk else none :=
        fun j hj => akey_of_upd (hi j hj)
      simp only [BReq.accs, BReq.chOf, hf']
      refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
      have h2' : i < as.length := by simpa using h2
      obtain ⟨hn, hv'⟩ := norm_of_upd (hi i h2')
      simp only [List.getElem_map, List.getElem_range, getD_map_eq _ h2', getD_wk_keyIx hk hak h2',
        hn, hv']
    | none =>
      rw [hf] at h
      simp only [ILab.expand] at h
      obtain ⟨hl, hi⟩ := eq_range_of_map h
      have hv : ∀ i (hi' : i < as.length), (as[i].ch).1 = v.getD i v₀ :=
        fun i hi' => (norm_of_rd (hi i hi')).2
      have hf' : f (vals (as.map BAcc.ch) x.size) = none := by rw [hvals _ h hv, hf]
      simp only [BReq.accs, BReq.chOf, hf']
      refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
      have h2' : i < as.length := by simpa using h2
      obtain ⟨hn, hv'⟩ := norm_of_rd (hi i h2')
      simp only [List.getElem_map, List.getElem_range, getD_map_eq _ h2', hn, hv']
  | fence m g x =>
    simp only [BReq.qlab] at h
    rcases as with _ | ⟨a, _ | ⟨a', as⟩⟩
    · simp at h
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      simp only [BReq.accs, List.map_cons, List.map_nil, norm_of_fence h]
    · simp at h

omit [DecidableEq Blk] [Inhabited Blk] in
/-- The guessing memory's accesses are normal. -/
theorem norm_accs {β : Type} (q : BReq Md Blk V β) (c : q.Ch) : ∀ a ∈ q.accs c, a.norm = a := by
  cases q with
  | read m g x =>
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    rfl
  | write m g x bs =>
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    rfl
  | upd m mf g x f =>
    obtain ⟨c, k⟩ := c
    intro a ha
    simp only [BReq.accs] at ha
    split at ha
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      rfl
  | fence m g x =>
    intro a ha
    simp only [BReq.accs, List.mem_singleton] at ha
    subst ha
    rfl

section
variable [ByteInitAt Blk V] {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O}
  {race : BRule Md Blk V O} {π : PoolKinds} {obs : E → Option O}

/-- **A log the guessing memory reaches is normal.** -/
theorem map_norm_of_greaches {H : BLog Md Blk V E} {m : Unit}
    (h : (byteBinding sm race π obs).GReaches H m) :
    H.map (fun e => (e.1, e.2.mapMem BAcc.norm)) = H := by
  induction h with
  | nil => rfl
  | @req H m t β q c v m' _ _ ih =>
    rw [List.map_append, ih]
    congr 1
    show (tagAccs t (q.accs c)).map _ = _
    simp only [tagAccs, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp [PoolEv.mapMem, norm_accs q c a ha]
  | pool t e _ hne ih =>
    rw [List.map_append, ih]
    congr 1
    cases e with
    | mem a => exact absurd rfl (hne a)
    | _ => rfl

/-- **Decoder completeness, for every model** (`Binding.Lawful.choose_onto`): admissible accesses
(`OneKey`) with a request's labels that keep a reached log `pre`-consistent are, normalized, the
accesses of a choice (`accs_chOf`), which keeps it `pre`-consistent (`Binding.pre_rekey`), and
whose answer has the same labels. -/
theorem byte_choose_onto (H : BLog Md Blk V E) (m : Unit)
    (hG : (byteBinding sm race π obs).GReaches H m)
    (t : Tid) {β : Type} (q : BReq Md Blk V β) (v : β)
    (hX : (byteBinding sm race π obs).PreExt H t ((byteBinding sm race π obs).qlab q v)) :
    ∃ c v' m', (byteBinding sm race π obs).choose H t q c ∧
      (byteBinding sm race π obs).run ((byteBinding sm race π obs).D.dec q c) m = .ok (v', m') ∧
      (byteBinding sm race π obs).qlab q v' = (byteBinding sm race π obs).qlab q v := by
  obtain ⟨as, hlab, hP, hadm⟩ := hX
  have hacc := accs_chOf q v as hlab hadm
  refine ⟨q.chOf as, q.gans (q.chOf as), (), ?_, rfl, ?_⟩
  · have hR := (byteBinding sm race π obs).pre_rekey (fun k => Nat.lt_irrefl k) BAcc.norm
      (fun a => by
        rcases a with ⟨l, w, ⟨mb, s, k⟩⟩ | ⟨l, w, ⟨mb, s, k⟩⟩ | ⟨l, vr, vw, ⟨mb, s, k⟩⟩ |
          ⟨mb, s, k⟩ <;> rfl)
      (fun a => by
        rcases a with ⟨l, w, ⟨mb, s, k⟩⟩ | ⟨l, w, ⟨mb, s, k⟩⟩ | ⟨l, vr, vw, ⟨mb, s, k⟩⟩ |
          ⟨mb, s, k⟩ <;> rfl)
      (fun a => by
        rcases a with ⟨l, w, ⟨mb, s, k⟩⟩ | ⟨l, w, ⟨mb, s, k⟩⟩ | ⟨l, vr, vw, ⟨mb, s, k⟩⟩ |
          ⟨mb, s, k⟩
        · exact .inl rfl
        · cases k <;> simp [PoolEv.key, BAcc.norm]
        · cases k <;> simp [PoolEv.key, BAcc.norm]
        · exact .inl rfl)
      hP
    rw [List.map_append, map_norm_of_greaches hG] at hR
    show (byteBase sm race π obs Tid.enc).Pre (H ++ tagAccs t (q.accs (q.chOf as)))
    rw [hacc]
    simp only [tagAccs, List.map_map, Function.comp_def, PoolEv.mapMem] at hR ⊢
    exact hR
  · show q.qlab (q.gans (q.chOf as)) = q.qlab v
    rw [← accs_lab, hacc, List.map_map]
    refine Eq.trans (List.map_congr_left fun a _ => ?_) hlab
    rcases a with ⟨l, w, ⟨mb, s, k⟩⟩ | ⟨l, w, ⟨mb, s, k⟩⟩ | ⟨l, vr, vw, ⟨mb, s, k⟩⟩ | ⟨mb, s, k⟩ <;>
      rfl

end

end FVM.Memory.Binding
