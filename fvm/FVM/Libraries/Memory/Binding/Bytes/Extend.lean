import FVM.Libraries.Memory.Binding.Bytes.Onto

/-!
# Every request of the byte bindings has an answer

The decoder of the byte bindings is nonempty (`Binding.Lawful.choose_nonempty`) for every model
extensible by groups of byte events at the initial value (`byte_choose_nonempty`): every fit
index's (`byteModel_choose_nonempty`). The answer, after a `pre`-consistent log the guessing memory
reaches (`exists_group`):

* a read, or the read of an update, takes at each byte the value of the coherence-maximal write
  there (the initial value if there is none, `ReadSrc`, `exists_readSrc`) and names that write's
  key;
* a write, or the write of an update, gives byte `i` the key `K0 + keyIx m i`, `K0` above every key
  of the log (`bkmax`): `K0` for every byte of an untorn request, `K0 + i` for another write's; so
  each write is coherence-last at its byte;
* a fence chooses nothing.

The bytes of an access are distinct locations, so each byte's extension in the log's graph is
enough (`ExtList.of_distinct`), and the bytes of an untorn request may share their key; the log
extended by the access has the graph extended by its byte labels (`Binding.graph_append_snocs`),
consistent by the model's extensibility (`Binding.pre_append_group`). The reads take the
coherence-latest bytes, so an untorn read may read its bytes from different writes when mixed-size
untorn writes overlap: the models used here allow this (no `NoTear`).

**No tearing among joint sources** (`byteNTJ_choose_nonempty`, for the models of
`SplitModel.withNoTearJ`). The same answer keeps `Graph.NoTearJ`. The access is new: its `i`-th
byte is at index `i` of the access (`accs_bmode`) and is appended at the thread's next event plus
`i`, so no event of the log is of it (`accReads_of_next`), whatever group the request names. Its
joint sources are one write access (`acc_eq_of_max`): two coherence-maximal writes at bytes `i` and
`j` of the access, untorn and of its extent (a byte event touches the byte its mode names,
`loc_of_greaches`; not apart means the same extent, `acc_eq_of_byte`), each have a sibling at the
other's byte with their key (`keyAt_sibling_of_greaches`), at most the key of the maximal write
there (`key_le_of_max`); so their keys are equal, and the sibling is the maximal write
(`key_inj_of_wf`), of the same group (`grp_eq_of_max`). The bytes of one request are consecutive
events of its thread, byte `i` at the request's first event plus `i`
(`keyAt_sibling_eid_of_greaches`, through `untornRow_of_greaches`), so the sibling is of the same
access too: same thread, same first event.

**No tearing in coherence** (`byteNTC_choose_nonempty`, for the models of
`SplitModel.withNoTearC`). The same answer keeps `Graph.NoTearC`, more simply: the access is new
among all modes (`aacc_lab_of`), and each byte reads a write no write of the log is coherence-after
(`noTearC_snocs`), so the sources' groups need not be compared (`exists_keepsNTC`).

**The bytes of an untorn request share its key in every log the guessing memory reaches**
(`akey_sibling_of_greaches`): an untorn writing access has, at every byte of its access, an access
of the same thread, mode and group with the same key. So two untorn requests that write the same
bytes are in the same coherence order at each of them (a graph's coherence is the keys' order at a
location), the condition a torn exchange breaks.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open ByteInit (v₀)
open ByteInitAt (initAt)

variable {Md Blk V E O : Type}

/-- The largest key a log's entries carry. -/
def bkmax (H : BLog Md Blk V E) : Nat :=
  (H.map fun e => (PoolEv.key (fun a : AMd Md Blk => a.2.2) e.2).getD 0).foldr max 0

variable [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V]

section
variable {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
  {π : PoolKinds} {obs : E → Option O}

local notation "bL" => byteBinding sm race π obs

omit [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
theorem le_bkmax {H : BLog Md Blk V E} {e : Ev E (BAcc Md Blk V)} (he : e ∈ H) {k : Nat}
    (hk : PoolEv.key (fun a : (AMd Md Blk) => a.2.2) e.2 = some k) : k ≤ bkmax H := by
  induction H with
  | nil => cases he
  | cons a H ih =>
    simp only [bkmax, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp he with rfl | he
    · rw [hk]; simp only [Option.getD_some]; omega
    · have := ih he; omega

/-- The memory events of a log the guessing memory reaches are its normal accesses. -/
theorem norm_of_greaches {H : BLog Md Blk V E} {m : Unit} (h : (bL).GReaches H m) :
    ∀ e ∈ H, ∀ a, e.2 = .mem a → a.norm = a := by
  induction h with
  | nil => intro e he; cases he
  | @req H m t β q c v m' _ _ ih =>
    intro e he a hea
    rcases List.mem_append.mp he with he | he
    · exact ih e he a hea
    · change e ∈ tagAccs t (q.accs c) at he
      simp only [tagAccs, List.mem_map] at he
      obtain ⟨a', ha', rfl⟩ := he
      cases hea
      exact norm_accs q c a ha'
  | pool t e' _ hne ih =>
    intro e he a hea
    rcases List.mem_append.mp he with he | he
    · exact ih e he a hea
    · simp only [List.mem_singleton] at he; subst he; exact absurd hea (hne a)

omit [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- A normal access that writes carries a key. -/
theorem key_of_norm {a : BAcc Md Blk V} (hn : a.norm = a)
    (hW : (BAcc.lab a : BLab Md Blk V O).isW = true) :
    ∃ k, PoolEv.key (E := E) (fun a : (AMd Md Blk) => a.2.2) (.mem a) = some k := by
  rcases a with ⟨l, w, ⟨mb, s, k⟩⟩ | ⟨l, w, ⟨mb, s, k⟩⟩ | ⟨l, vr, vw, ⟨mb, s, k⟩⟩ | ⟨mb, s, k⟩
  · simp [BAcc.lab, Access.lab, Lab.mapMd, Lab.isW] at hW
  · cases k with
    | none => simp [BAcc.norm] at hn
    | some k => exact ⟨k, rfl⟩
  · cases k with
    | none => simp [BAcc.norm] at hn
    | some k => exact ⟨k, rfl⟩
  · simp [BAcc.lab, Access.lab, Lab.mapMd, Lab.isW] at hW

/-- **The writing entries of a reached log carry keys**, at most `bkmax`. -/
theorem keyed_of_greaches {H : BLog Md Blk V E} {m : Unit} (h : (bL).GReaches H m) :
    ∀ e ∈ H, ((bL).plab e.2).any Lab.isW = true →
      ∃ k, PoolEv.key (bL).wkey e.2 = some k ∧ k ≤ bkmax H := by
  intro e he hW
  obtain ⟨u, p⟩ := e
  cases p with
  | mem a =>
    obtain ⟨k, hk⟩ := key_of_norm (E := E) (norm_of_greaches h _ he a rfl)
      (by simpa [Binding.plab, PoolEv.labVia, Binding.alab] using hW)
    exact ⟨k, hk, le_bkmax he hk⟩
  | ev e' => cases ho : obs e' <;> simp [Binding.plab, PoolEv.labVia, ho, Lab.isW] at hW
  | badJoin u' why =>
    cases why <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW
  | spawn _ kd => cases kd <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW
  | arrive b n kd => cases kd <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW
  | rdv r e =>
    cases e with
    | meet n kd => cases kd <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW
    | _ => simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW
  | test _ _ m => cases m <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW
  | _ => simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW

/-- **The writes of a reached log's graph carry keys.** -/
theorem keyAt_of_greaches {H : BLog Md Blk V E} {m : Unit} (h : (bL).GReaches H m) {w : Eid}
    (hw : ((bL).graph H).isW w) :
    ∃ k, keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w = some k := by
  obtain ⟨q, hq, hqW, hqk⟩ := keyAt_of_isW (bL).plab (PoolEv.key (bL).wkey) hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  obtain ⟨k, hk, -⟩ := keyed_of_greaches h e he hqW
  exact ⟨k, hqk.trans hk⟩

/-- The byte mode of an access. -/
def BAcc.bmode : BAcc Md Blk V → ByteMode Md Blk
  | .read _ _ a | .write _ _ a | .update _ _ _ a | .fence a => a.1

/-- The byte an access touches (none for a fence). -/
def BAcc.loc : BAcc Md Blk V → Option (ByteLoc Blk)
  | .read l _ _ | .write l _ _ | .update l _ _ _ => some l
  | .fence _ => none

omit [Inhabited Blk] [ByteInitAt Blk V] in
/-- **A request's untorn writing access has a sibling at every byte of its access** among the
request's accesses: same mode and group, that byte's index and location, the same key. -/
theorem akey_sibling_accs {β : Type} (q : BReq Md Blk V β) (c : q.Ch) {a : BAcc Md Blk V}
    (ha : a ∈ q.accs c)
    {k : Nat} (hk : a.akey = some k) {i : Nat} (hi : i < a.bmode.acc.size) :
    ∃ a' ∈ q.accs c, a'.akey = some k ∧ a'.bmode = { a.bmode with idx := i } ∧
      a'.loc = some (a.bmode.acc.byte i) := by
  cases q with
  | read m g x =>
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    simp [BAcc.akey] at hk
  | write m g x bs =>
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hm, rfl⟩ := akey_keyIx hk
    exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, akey_of_untorn g x i c hm, rfl,
      rfl⟩
  | upd m mf g x f =>
    obtain ⟨c, kk⟩ := c
    simp only [BReq.accs] at ha ⊢
    split at ha
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hm, rfl⟩ := akey_keyIx hk
      exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, akey_of_untorn g x i kk hm, rfl,
        rfl⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      simp [BAcc.akey] at hk
  | fence m g x =>
    simp only [BReq.accs, List.mem_singleton] at ha
    subst ha
    simp [BAcc.akey] at hk

/-- **The bytes of an untorn request share its key in every log the guessing memory reaches**: an
untorn writing access of thread `u` (`BAcc.akey`, key `k`) has, at every byte `i` of its access,
an access of thread `u` in the log with the same mode and group, index `i`, at that byte, and key
`k`. Two untorn requests that write the same bytes are thus in one coherence order at all of
them. -/
theorem akey_sibling_of_greaches {H : BLog Md Blk V E} {m : Unit} (h : (bL).GReaches H m) {u : Tid}
    {a : BAcc Md Blk V} (ha : (u, .mem a) ∈ H) {k : Nat} (hk : a.akey = some k) {i : Nat}
    (hi : i < a.bmode.acc.size) :
    ∃ a', (u, .mem a') ∈ H ∧ a'.akey = some k ∧ a'.bmode = { a.bmode with idx := i } ∧
      a'.loc = some (a.bmode.acc.byte i) := by
  induction h with
  | nil => cases ha
  | @req H m t β q c v m' _ _ ih =>
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨a', h1, h2⟩ := ih ha
      exact ⟨a', List.mem_append_left _ h1, h2⟩
    · change (u, PoolEv.mem a) ∈ tagAccs t (q.accs c) at ha
      simp only [tagAccs, List.mem_map, Prod.mk.injEq] at ha
      obtain ⟨a0, ha0, rfl, h0⟩ := ha
      cases h0
      obtain ⟨a', ha', h2⟩ := akey_sibling_accs q c ha0 hk hi
      exact ⟨a', List.mem_append_right _ (List.mem_map.mpr ⟨a', ha', rfl⟩), h2⟩
  | pool t e _ hne ih =>
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨a', h1, h2⟩ := ih ha
      exact ⟨a', List.mem_append_left _ h1, h2⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at ha
      exact absurd ha.2.symm (hne a)

omit [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
theorem BAcc.lab_mode (a : BAcc Md Blk V) :
    (BAcc.lab a : BLab Md Blk V O).mode? = some a.bmode := by
  rcases a with ⟨l, v, ⟨mb, s, k⟩⟩ | ⟨l, v, ⟨mb, s, k⟩⟩ | ⟨l, vr, vw, ⟨mb, s, k⟩⟩ | ⟨mb, s, k⟩ <;>
    rfl

omit [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
theorem BAcc.lab_loc (a : BAcc Md Blk V) : (BAcc.lab a : BLab Md Blk V O).loc? = a.loc := by
  rcases a with ⟨l, v, ⟨mb, s, k⟩⟩ | ⟨l, v, ⟨mb, s, k⟩⟩ | ⟨l, vr, vw, ⟨mb, s, k⟩⟩ | ⟨mb, s, k⟩ <;>
    rfl

omit [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- A normal access with an untorn key writes, and carries that key. -/
theorem key_of_akey {a : BAcc Md Blk V} (hn : a.norm = a) {k : Nat} (h : a.akey = some k) :
    (BAcc.lab a : BLab Md Blk V O).isW = true ∧
      PoolEv.key (E := E) (fun x : (AMd Md Blk) => x.2.2) (.mem a) = some k := by
  rcases a with ⟨l, v, ⟨mb, s, kk⟩⟩ | ⟨l, v, ⟨mb, s, kk⟩⟩ | ⟨l, vr, vw, ⟨mb, s, kk⟩⟩ | ⟨mb, s, kk⟩
  · simp [BAcc.akey] at h
  · cases kk with
    | none => simp [BAcc.norm] at hn
    | some kk =>
      by_cases hm : ModeClass.untorn mb = true <;>
        simp_all [BAcc.akey, BAcc.lab, Access.lab, Lab.mapMd, Lab.isW, PoolEv.key]
  · cases kk with
    | none => simp [BAcc.norm] at hn
    | some kk =>
      by_cases hm : ModeClass.untorn mb = true <;>
        simp_all [BAcc.akey, BAcc.lab, Access.lab, Lab.mapMd, Lab.isW, PoolEv.key]
  · simp [BAcc.akey] at h

omit [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- An untorn writing access's key is its untorn key. -/
theorem akey_of_key {a : BAcc Md Blk V} (hW : (BAcc.lab a : BLab Md Blk V O).isW = true)
    (ha : ModeClass.untorn a.bmode = true) {k : Nat}
    (hk : PoolEv.key (E := E) (fun x : AMd Md Blk => x.2.2) (.mem a) = some k) :
    a.akey = some k := by
  rcases a with ⟨l, v, ⟨mb, s, kk⟩⟩ | ⟨l, v, ⟨mb, s, kk⟩⟩ | ⟨l, vr, vw, ⟨mb, s, kk⟩⟩ | ⟨mb, s, kk⟩
  · simp [BAcc.lab, Access.lab, Lab.mapMd, Lab.isW] at hW
  · simp only [PoolEv.key] at hk
    simp only [BAcc.bmode] at ha
    simp [BAcc.akey, ha, hk]
  · simp only [PoolEv.key] at hk
    simp only [BAcc.bmode] at ha
    simp [BAcc.akey, ha, hk]
  · simp [BAcc.lab, Access.lab, Lab.mapMd, Lab.isW] at hW

/-- **The bytes of an untorn request share its key, in the graph of every reached log**: a write
`w` whose byte mode `mb` is untorn has, at every byte `i` of its access, a write of the same
thread at that byte, with mode `{mb with idx := i}` (the same access mode and group) and `w`'s key.
A graph's coherence at a location is its keys' order there, so two untorn requests that write the
same bytes are in one coherence order at all of them. -/
theorem keyAt_sibling_of_greaches {H : BLog Md Blk V E} {m : Unit} (h : (bL).GReaches H m) {w : Eid}
    {l : BLab Md Blk V O} (hl : ((bL).graph H).lab w = some l) (hW : l.isW = true)
    {mb : ByteMode Md Blk}
    (hmb : l.mode? = some mb) (ha : ModeClass.untorn mb = true) {i : Nat}
    (hi : i < mb.acc.size) :
    ∃ w' l', w'.tid = w.tid ∧ ((bL).graph H).lab w' = some l' ∧ l'.isW = true ∧
      l'.mode? = some { mb with idx := i } ∧ l'.loc? = some (mb.acc.byte i) ∧
      keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w' =
        keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w := by
  obtain ⟨q, hq, hqt, hql, hqW, hqk⟩ :=
    keyAt_lab_of_isW (bL).plab (PoolEv.key (bL).wkey) (L := (bL).mlog H)
      (n := numThr ((bL).mlog H)) (w := w) ⟨l, hl, hW⟩
  obtain ⟨⟨u, p⟩, hup, rfl⟩ := List.mem_map.mp hq
  cases p with
  | mem a =>
    change (BAcc Md Blk V) at a
    have hla : (BAcc.lab a : BLab Md Blk V O) = l := by
      have : (bL).plab (.mem a) = some l := hql.trans hl
      simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at this
      exact this
    have hmode : a.bmode = mb := by
      have := BAcc.lab_mode (O := O) a
      rw [hla, hmb] at this
      exact (Option.some.inj this).symm
    have hn := norm_of_greaches h _ hup a rfl
    obtain ⟨k, hk⟩ := key_of_norm (E := E) hn (by rw [hla]; exact hW)
    have hak : a.akey = some k :=
      akey_of_key (E := E) (O := O) (by rw [hla]; exact hW) (by rw [hmode]; exact ha) hk
    obtain ⟨a', ha', hak', hbm', hloc'⟩ :=
      akey_sibling_of_greaches h hup hak (by rw [hmode]; exact hi)
    obtain ⟨hW', hk'⟩ := key_of_akey (E := E) (O := O) (norm_of_greaches h _ ha' a' rfl) hak'
    have hmem : ((bL).thr u, PoolEv.mem a') ∈ (bL).mlog H := List.mem_map.mpr ⟨_, ha', rfl⟩
    obtain ⟨e', he't, he'⟩ := exists_evAt (bL).plab hmem rfl
    have ht' : e'.tid < numThr ((bL).mlog H) := he't ▸ lt_nthr hmem
    refine ⟨e', BAcc.lab a', he't.trans hqt, ?_, hW', ?_, ?_, ?_⟩
    · show (poolLabels (bL).plab ((bL).mlog H) (numThr ((bL).mlog H))).lab e' = _
      rw [lab_evAt _ _ _ _ _ e' ht', he']
      rfl
    · rw [BAcc.lab_mode, hbm', hmode]
    · rw [BAcc.lab_loc, hloc', hmode]
    · rw [hqk]
      simp only [keyAt, he', Option.bind_some]
      exact hk'.trans hk.symm
  | ev e' => cases ho : obs e' <;> simp [Binding.plab, PoolEv.labVia, ho, Lab.isW] at hqW
  | badJoin u' why => cases why <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
  | spawn _ kd => cases kd <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
  | arrive b n kd => cases kd <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
  | rdv r e =>
    cases e with
    | meet n kd => cases kd <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
    | _ => simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
  | test _ _ m => cases m <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
  | _ => simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW

/-- **The bytes of each untorn request are in a row** in a list of pool events: an untorn writing
access `a` (`BAcc.akey`, key `k`) at position `j` has at least its index of entries before it,
and byte `i` of its access at `j` less its index plus `i`, with key `k`, the same mode and group,
index `i`, at that byte. -/
def UntornRow (S : List (PoolEv E (BAcc Md Blk V))) : Prop :=
  ∀ (j : Nat) (a : BAcc Md Blk V) (k : Nat), S[j]? = some (PoolEv.mem a) → a.akey = some k →
    a.bmode.idx ≤ j ∧
    ∀ i < a.bmode.acc.size, ∃ a', S[j - a.bmode.idx + i]? = some (PoolEv.mem a') ∧
      a'.akey = some k ∧ a'.bmode = { a.bmode with idx := i } ∧
      a'.loc = some (a.bmode.acc.byte i)

omit [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- **Rows put end to end are rows.** -/
theorem UntornRow.append {S T : List (PoolEv E (BAcc Md Blk V))} (hS : UntornRow S)
    (hT : UntornRow T) : UntornRow (S ++ T) := by
  intro j a k h hk
  by_cases hj : j < S.length
  · rw [List.getElem?_append_left hj] at h
    obtain ⟨h1, h2⟩ := hS j a k h hk
    refine ⟨h1, fun i hi => ?_⟩
    obtain ⟨a', h3, h4⟩ := h2 i hi
    have hlt : j - a.bmode.idx + i < S.length := (List.getElem?_eq_some_iff.mp h3).1
    exact ⟨a', by rw [List.getElem?_append_left hlt]; exact h3, h4⟩
  · rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨h1, h2⟩ := hT _ a k h hk
    refine ⟨by omega, fun i hi => ?_⟩
    obtain ⟨a', h3, h4⟩ := h2 i hi
    refine ⟨a', ?_, h4⟩
    rw [List.getElem?_append_right (by omega)]
    have : j - a.bmode.idx + i - S.length = j - S.length - a.bmode.idx + i := by omega
    rw [this]
    exact h3

omit [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- A list of pool events none of which is an access is a row. -/
theorem UntornRow.of_not_mem {S : List (PoolEv E (BAcc Md Blk V))}
    (hS : ∀ x ∈ S, ∀ a, x ≠ .mem a) : UntornRow S :=
  fun _ a _ h _ => absurd rfl (hS _ (List.mem_of_getElem? h) a)

omit [Inhabited Blk] [ByteInitAt Blk V] in
/-- **A request's accesses are a row**: byte `i` of an untorn writing access is the request's
`i`-th access. -/
theorem untornRow_accs {β : Type} (q : BReq Md Blk V β) (c : q.Ch) :
    UntornRow ((q.accs c).map (PoolEv.mem (E := E))) := by
  intro j a k h hk
  rw [List.getElem?_map] at h
  obtain ⟨a0, h0, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  cases q with
  | read m g x =>
    simp only [BReq.accs, List.getElem?_map, Option.map_eq_some_iff] at h0
    obtain ⟨j', -, rfl⟩ := h0
    simp [BAcc.akey] at hk
  | write m g x bs =>
    simp only [BReq.accs, List.getElem?_map, Option.map_eq_some_iff] at h0
    obtain ⟨j', hj', rfl⟩ := h0
    obtain rfl : j' = j := by
      obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hj'; simpa using h.symm
    obtain ⟨hm, rfl⟩ := akey_keyIx hk
    refine ⟨Nat.le_refl _, fun i hi => ⟨.write (x.byte i) (bs.getD i v₀)
      (BReq.bm m g x i, none, some (c.getD (keyIx m i) 0)), ?_, akey_of_untorn g x i c hm, rfl,
      rfl⟩⟩
    simp only [BAcc.bmode] at hi
    simp [BReq.accs, BAcc.bmode, hi]
  | upd m mf g x f =>
    obtain ⟨c, kk⟩ := c
    simp only [BReq.accs] at h0 ⊢
    split at h0
    · rename_i wb _
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h0
      obtain ⟨j', hj', rfl⟩ := h0
      obtain rfl : j' = j := by
        obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hj'; simpa using h.symm
      obtain ⟨hm, rfl⟩ := akey_keyIx hk
      refine ⟨Nat.le_refl _, fun i hi => ⟨.update (x.byte i) (c.getD i (v₀, none)).1 (wb.getD i v₀)
        (BReq.bm m g x i, (c.getD i (v₀, none)).2, some (kk.getD (keyIx m i) 0)), ?_,
        akey_of_untorn g x i kk hm, rfl, rfl⟩⟩
      simp only [BAcc.bmode] at hi
      simp [BAcc.bmode, hi]
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at h0
      obtain ⟨j', -, rfl⟩ := h0
      simp [BAcc.akey] at hk
  | fence m g x =>
    simp only [BReq.accs] at h0
    cases j with
    | zero => cases h0; simp [BAcc.akey] at hk
    | succ j => simp at h0

/-- **In every log the guessing memory reaches, each model thread's labelled entries are a row**:
the run's events behind the thread's events of the log's graph (`evAt`), in order. -/
theorem untornRow_of_greaches {H : BLog Md Blk V E} {m : Unit} (h : (bL).GReaches H m) (t : Nat) :
    UntornRow (((Concurrency.projThr Prod.fst ((bL).mlog H) t).filter
      fun p => ((bL).plab p.2).isSome).map Prod.snd) := by
  induction h with
  | nil => intro j a k h; simp [Binding.mlog, Concurrency.projThr] at h
  | @req H m u β q c v m' _ _ ih =>
    simp only [Binding.mlog, List.map_append, Concurrency.proj_append, List.filter_append,
      List.map_append] at ih ⊢
    refine ih.append ?_
    by_cases ht : u.enc = t
    · simp only [tagAccs, ht, Concurrency.projThr, List.filter_map, Function.comp_def, List.map_map,
        beq_self_eq_true]
      have hf : ∀ as : List (BAcc Md Blk V),
          as.filter (fun x => ((bL).plab (.mem x)).isSome) = as :=
        fun _ => List.filter_eq_self.mpr fun _ _ => rfl
      rw [List.filter_eq_self.mpr fun _ _ => rfl, hf]
      exact untornRow_accs q c
    · apply UntornRow.of_not_mem
      intro x hx
      simp [tagAccs, ht, Concurrency.projThr, List.filter_map, Function.comp_def] at hx
  | pool u e _ hne ih =>
    simp only [Binding.mlog, List.map_append, Concurrency.proj_append, List.filter_append,
      List.map_append] at ih ⊢
    refine ih.append (UntornRow.of_not_mem fun x hx a => ?_)
    simp only [List.map_cons, List.map_nil, Concurrency.projThr, List.mem_map, List.mem_filter,
      List.mem_singleton] at hx
    obtain ⟨_, ⟨⟨rfl, -⟩, -⟩, rfl⟩ := hx
    exact hne a

/-- **The sibling of `keyAt_sibling_of_greaches` is at a known event**: byte `i` of the access of
an untorn write `w` with byte mode `mb` is the event of `w`'s thread at `w`'s index less `mb`'s
byte index plus `i`. The bytes of an untorn request are consecutive events of one thread, so two
writes of one request share their thread and their first event. -/
theorem keyAt_sibling_eid_of_greaches {H : BLog Md Blk V E} {m : Unit} (h : (bL).GReaches H m)
    {w : Eid} {l : BLab Md Blk V O} (hl : ((bL).graph H).lab w = some l) (hW : l.isW = true)
    {mb : ByteMode Md Blk} (hmb : l.mode? = some mb) (ha : ModeClass.untorn mb = true) {i : Nat}
    (hi : i < mb.acc.size) :
    mb.idx ≤ w.idx ∧ ∃ l', ((bL).graph H).lab ⟨w.tid, w.idx - mb.idx + i⟩ = some l' ∧
      l'.isW = true ∧ l'.mode? = some { mb with idx := i } ∧ l'.loc? = some (mb.acc.byte i) ∧
      keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) ⟨w.tid, w.idx - mb.idx + i⟩ =
        keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w := by
  have ht : w.tid < numThr ((bL).mlog H) := by
    refine Classical.byContradiction fun hn => ?_
    have hl' : (poolLabels (bL).plab ((bL).mlog H) (numThr ((bL).mlog H))).lab w = some l := hl
    rw [Graph.lab_getD, thr_poolLabels, ite_eq_right hn] at hl'
    cases hl'
  have hlab : ∀ e : Eid, e.tid = w.tid →
      ((bL).graph H).lab e = (evAt (bL).plab ((bL).mlog H) e).bind (bL).plab := fun e he => by
    show (poolLabels (bL).plab ((bL).mlog H) (numThr ((bL).mlog H))).lab e = _
    exact lab_evAt _ _ _ _ _ e (he ▸ ht)
  rw [hlab w rfl] at hl
  obtain ⟨p, hp, hpl⟩ := Option.bind_eq_some_iff.mp hl
  have hqW : ((bL).plab p).any Lab.isW = true := by rw [hpl]; simpa using hW
  cases p with
  | mem a =>
    change (BAcc Md Blk V) at a
    have hla : (BAcc.lab a : BLab Md Blk V O) = l := by
      simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at hpl
      exact hpl
    have hmode : a.bmode = mb := by
      have := BAcc.lab_mode (O := O) a
      rw [hla, hmb] at this
      exact (Option.some.inj this).symm
    obtain ⟨⟨u, p'⟩, hup, he⟩ := List.mem_map.mp (evAt_mem_tid (bL).plab hp)
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    obtain ⟨k, hk⟩ := key_of_norm (E := E) (norm_of_greaches h _ hup a rfl) (by rw [hla]; exact hW)
    have hak : a.akey = some k :=
      akey_of_key (E := E) (O := O) (by rw [hla]; exact hW) (by rw [hmode]; exact ha) hk
    have hj : (((Concurrency.projThr Prod.fst ((bL).mlog H) w.tid).filter
        fun p => ((bL).plab p.2).isSome).map Prod.snd)[w.idx]? = some (.mem a) := by
      rw [List.getElem?_map]; exact hp
    obtain ⟨h1, h2⟩ := untornRow_of_greaches h w.tid w.idx a k hj hak
    rw [hmode] at h1 h2
    obtain ⟨a', ha', hak', hbm', hloc'⟩ := h2 i hi
    rw [List.getElem?_map] at ha'
    have hp' : evAt (bL).plab ((bL).mlog H) ⟨w.tid, w.idx - mb.idx + i⟩ = some (.mem a') := ha'
    obtain ⟨⟨u', p''⟩, hup', he'⟩ := List.mem_map.mp (evAt_mem_tid (bL).plab hp')
    simp only [Prod.mk.injEq] at he'
    obtain ⟨-, rfl⟩ := he'
    obtain ⟨hW', hk'⟩ := key_of_akey (E := E) (O := O) (norm_of_greaches h _ hup' a' rfl) hak'
    refine ⟨h1, BAcc.lab a', ?_, hW', ?_, ?_, ?_⟩
    · rw [hlab ⟨w.tid, w.idx - mb.idx + i⟩ rfl, hp']
      rfl
    · rw [BAcc.lab_mode, hbm']
    · rw [BAcc.lab_loc, hloc']
    · simp only [keyAt, hp', hp, Option.bind_some]
      exact hk'.trans hk.symm
  | ev e' => cases ho : obs e' <;> simp [Binding.plab, PoolEv.labVia, ho, Lab.isW] at hqW
  | badJoin u' why => cases why <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
  | spawn _ kd => cases kd <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
  | arrive b n kd => cases kd <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
  | rdv r e =>
    cases e with
    | meet n kd => cases kd <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
    | _ => simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
  | test _ _ m => cases m <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW
  | _ => simp [Binding.plab, PoolEv.labVia, Lab.isW] at hqW

/-! ## The answer -/

section Group

variable (H : BLog Md Blk V E) (f : ByteLoc Blk → V × Option Eid) (K0 : Nat)

/-- The source key a byte's read names: the key of the write `f` gives as its source. -/
def srcK (y : ByteLoc Blk) : Option Nat :=
  (f y).2.bind (keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H))

/-- A byte's choice: the value `f` gives and its source's key. -/
def bch (y : ByteLoc Blk) : BCh V :=
  ((f y).1, srcK (sm := sm) (race := race) (π := π) (obs := obs) H f y)

variable {H f}

theorem getD_range_map {γ : Type} (F : Nat → γ) {n i : Nat} (hi : i < n) (d : γ) :
    ((List.range n).map F).getD i d = F i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- **A byte read from `f`'s source names a key exactly when it has a source**, the key of that
source. -/
theorem srcK_facts
    (hf : ∀ y, ReadSrc initAt ((bL).graph H) y (f y).1 (f y).2)
    (hkey : ∀ w, ((bL).graph H).isW w →
      ∃ k, keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w = some k) (y : ByteLoc Blk) :
    (srcK (sm := sm) (race := race) (π := π) (obs := obs) H f y = none → (f y).2 = none) ∧
    ∀ k, srcK (sm := sm) (race := race) (π := π) (obs := obs) H f y = some k →
      ∃ w, (f y).2 = some w ∧ ((bL).graph H).isW w ∧ ((bL).graph H).loc? w = some y ∧
      keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w = some k := by
  refine ⟨fun hn => ?_, fun k hk => ?_⟩
  · rcases hf y with ⟨w, hw, hW, -⟩ | ⟨hn', -⟩
    · obtain ⟨k, hk⟩ := hkey w hW
      simp only [srcK, hw, Option.bind_some, hk] at hn; cases hn
    · exact hn'
  · obtain ⟨w, hw, hwk⟩ := Option.bind_eq_some_iff.mp hk
    rcases hf y with ⟨w', hw', hW, hx, -⟩ | ⟨hn', -⟩
    · rw [hw] at hw'; cases hw'
      exact ⟨w, hw, hW, hx, hwk⟩
    · rw [hw] at hn'; cases hn'

/-- **Every request has a group of byte accesses** extending the log: their labels at pairwise
distinct locations, each extending the log's graph (`ExtOk`), reads naming their sources' keys,
and the write of byte `i` keyed `K0 + keyIx m i`: `K0` for every byte of an untorn request. -/
theorem exists_group
    (hf : ∀ y, ReadSrc initAt ((bL).graph H) y (f y).1 (f y).2)
    (hkey : ∀ w, ((bL).graph H).isW w →
      ∃ k, keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w = some k)
    {β : Type} (q : BReq Md Blk V β) :
    ∃ (c : q.Ch) (n : Nat) (A : Nat → BAcc Md Blk V) (S : Nat → Option Eid),
      q.accs c = (List.range n).map A ∧
      (∀ i < n, ∀ j < n, i ≠ j →
        (BAcc.lab (A i) : BLab Md Blk V O).loc? ≠ (BAcc.lab (A j) : BLab Md Blk V O).loc?) ∧
      (∀ i < n, ∃ y, ExtOk initAt ((bL).graph H) (BAcc.lab (A i)) y (S i)) ∧
      (∀ i < n, PoolEv.src (E := E) (bL).rsrc (.mem (A i)) = none → S i = none) ∧
      (∀ i < n, ∀ k, PoolEv.src (E := E) (bL).rsrc (.mem (A i)) = some k → ∃ w, S i = some w ∧
        ((bL).graph H).isW w ∧ ((bL).graph H).loc? w = (BAcc.lab (A i) : BLab Md Blk V O).loc? ∧
        keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w = some k) ∧
      (∀ i < n, (BAcc.lab (A i) : BLab Md Blk V O).isW = true →
        ∃ j, PoolEv.key (E := E) (bL).wkey (.mem (A i)) = some (K0 + j)) ∧
      (∀ (s₀ : SMem Blk V), (∀ y, (f y).1 = s₀ y) → ∀ v s₁, srun q s₀ = .ok (v, s₁) →
        q.gans c = v) := by
  have hvals : ∀ (x : AccLoc Blk) (s₀ : SMem Blk V), (∀ y, (f y).1 = s₀ y) →
      vals ((List.range x.size).map fun i =>
        bch (sm := sm) (race := race) (π := π) (obs := obs) H f (x.byte i)) x.size = s₀.read x := by
    intro x s₀ hs
    unfold vals SMem.read
    refine List.map_congr_left fun i hi => ?_
    rw [getD_range_map _ (List.mem_range.mp hi)]
    exact hs _
  have hdist : ∀ (x : AccLoc Blk) (i j : Nat), i ≠ j → some (x.byte i) ≠ some (x.byte j) := by
    intro x i j hij h
    simp only [Option.some.injEq, AccLoc.byte, Prod.mk.injEq] at h
    omega
  cases q with
  | read m g x =>
    refine ⟨(List.range x.size).map fun i =>
        bch (sm := sm) (race := race) (π := π) (obs := obs) H f (x.byte i),
      x.size, fun i => .read (x.byte i) (f (x.byte i)).1
        (⟨m, g, x, i⟩, srcK (sm := sm) (race := race) (π := π) (obs := obs) H f (x.byte i), none),
      fun i => (f (x.byte i)).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [BReq.accs]
      refine List.map_congr_left fun i hi => ?_
      rw [getD_range_map _ (List.mem_range.mp hi)]
      rfl
    · intro i _ j _ hij; exact hdist x i j hij
    · intro i _; exact ⟨x.byte i, ExtOk.read (hf _)⟩
    · intro i _; exact (srcK_facts hf hkey (x.byte i)).1
    · intro i _ k hk; exact (srcK_facts hf hkey (x.byte i)).2 k hk
    · intro i _ hW; simp [BAcc.lab, Access.lab, Lab.mapMd, Lab.isW] at hW
    · intro s₀ hs v s₁ hr
      simp only [srun, Except.ok.injEq, Prod.mk.injEq] at hr
      rw [← hr.1]
      exact hvals x s₀ hs
  | write m g x bs =>
    refine ⟨(List.range x.size).map (K0 + ·), x.size,
      fun i => .write (x.byte i) (bs.getD i v₀) (⟨m, g, x, i⟩, none, some (K0 + keyIx m i)),
      fun _ => none, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [BReq.accs]
      refine List.map_congr_left fun i hi => ?_
      rw [getD_range_map _ (Nat.lt_of_le_of_lt (keyIx_le m i) (List.mem_range.mp hi))]
    · intro i _ j _ hij; exact hdist x i j hij
    · intro i _; exact ⟨x.byte i, ExtOk.write _ _ _⟩
    · intro i _ _; rfl
    · intro i _ k hk; cases hk
    · intro i _ _; exact ⟨_, rfl⟩
    · intro _ _ _ _ _; rfl
  | upd m mf g x fn =>
    let c := (List.range x.size).map fun i =>
      bch (sm := sm) (race := race) (π := π) (obs := obs) H f (x.byte i)
    cases hfn : fn (vals c x.size) with
    | some wb =>
      refine ⟨(c, (List.range x.size).map (K0 + ·)), x.size,
        fun i => .update (x.byte i) (f (x.byte i)).1 (wb.getD i v₀)
          (⟨m, g, x, i⟩, srcK (sm := sm) (race := race) (π := π) (obs := obs) H f (x.byte i),
            some (K0 + keyIx m i)),
        fun i => (f (x.byte i)).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [BReq.accs, hfn]
        refine List.map_congr_left fun i hi => ?_
        rw [getD_range_map _ (List.mem_range.mp hi),
          getD_range_map _ (Nat.lt_of_le_of_lt (keyIx_le m i) (List.mem_range.mp hi))]
        rfl
      · intro i _ j _ hij; exact hdist x i j hij
      · intro i _; exact ⟨x.byte i, ExtOk.update (hf _)⟩
      · intro i _; exact (srcK_facts hf hkey (x.byte i)).1
      · intro i _ k hk; exact (srcK_facts hf hkey (x.byte i)).2 k hk
      · intro i _ _; exact ⟨_, rfl⟩
      · intro s₀ hs v s₁ hr
        simp only [srun] at hr
        split at hr <;>
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hr
          rw [← hr.1]
          exact hvals x s₀ hs
    | none =>
      refine ⟨(c, (List.range x.size).map (K0 + ·)), x.size,
        fun i => .read (x.byte i) (f (x.byte i)).1
          (⟨mf, g, x, i⟩,
            srcK (sm := sm) (race := race) (π := π) (obs := obs) H f (x.byte i), none),
        fun i => (f (x.byte i)).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [BReq.accs, hfn]
        refine List.map_congr_left fun i hi => ?_
        rw [getD_range_map _ (List.mem_range.mp hi)]
        rfl
      · intro i _ j _ hij; exact hdist x i j hij
      · intro i _; exact ⟨x.byte i, ExtOk.read (hf _)⟩
      · intro i _; exact (srcK_facts hf hkey (x.byte i)).1
      · intro i _ k hk; exact (srcK_facts hf hkey (x.byte i)).2 k hk
      · intro i _ hW; simp [BAcc.lab, Access.lab, Lab.mapMd, Lab.isW] at hW
      · intro s₀ hs v s₁ hr
        simp only [srun] at hr
        split at hr <;>
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hr
          rw [← hr.1]
          exact hvals x s₀ hs
  | fence m g x =>
    refine ⟨(), 1, fun _ => .fence (⟨m, g, x, 0⟩, none, none), fun _ => none,
      rfl, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ => rfl⟩
    · intro i hi j hj hij; omega
    · intro i _; exact ⟨default, ExtOk.fence _ _⟩
    · intro i _ _; rfl
    · intro i _ k hk; cases hk
    · intro i _ hW; simp [BAcc.lab, Access.lab, Lab.mapMd, Lab.isW] at hW

end Group

/-- **A request has a choice keeping a reached `pre`-consistent log `pre`-consistent**, for a model
extensible by groups of events at the initial value (`hext`), reading at each byte the value
`f` gives with the source it gives, a coherence-maximal write (`ReadSrc`): so a memory whose bytes
are those values (`srun` from them) gives the same answer. -/
theorem exists_keeps
    (hext : ∀ (t : Nat) (G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O)
      (es : List (BLab Md Blk V O × Option Eid)),
      ExtList initAt t G es → G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) →
        (G.snocs t es).Wf ∧ sm.pre (G.snocs t es))
    {H : BLog Md Blk V E} {m : Unit} (hG : (bL).GReaches H m) {t : Tid} (hP : (bL).Pre H)
    (hJ : (bL).NotJoined H t) (f : ByteLoc Blk → V × Option Eid)
    (hf : ∀ y, ReadSrc initAt ((bL).graph H) y (f y).1 (f y).2)
    {β : Type} (q : BReq Md Blk V β) :
    ∃ c, (bL).choose H t q c ∧
      ∀ (s₀ : SMem Blk V), (∀ y, (f y).1 = s₀ y) → ∀ v s₁, srun q s₀ = .ok (v, s₁) →
      q.gans c = v := by
  obtain ⟨c, n, A, S, hacc, hd, hx, hs0, hs, hk, hans⟩ :=
    exists_group (sm := sm) (race := race) (π := π) (obs := obs) (bkmax H + 1) hf
      (fun w hw => keyAt_of_greaches hG hw) q
  refine ⟨c, ?_, hans⟩
  show (byteBase sm race π obs Tid.enc).Pre (H ++ tagAccs t (q.accs c))
  rw [hacc]
  have hE : ExtList initAt ((bL).thr t) ((bL).graph H)
      ((List.range n).map fun i => ((bL).alab (A i), S i)) := by
    refine ExtList.of_distinct ?_ fun e he => ?_
    · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun hi hj hij => ?_)
      exact hd _ (List.mem_range.mp hi) _ (List.mem_range.mp hj) (Nat.ne_of_lt hij)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact hx i (List.mem_range.mp hi)
  exact (bL).pre_append_group (fun k => Nat.lt_irrefl k) (fun _ _ _ => Nat.lt_trans)
    (fun G es hE hw hc hl => hext _ G es hE hw hc hl) hP hJ A S hE hs0 hs
    fun i hi hW => by
      obtain ⟨j, hj⟩ := hk i hi hW
      -- above every key of the log; the group's bytes are at distinct locations
      refine ⟨bkmax H + 1 + j, hj, fun e he heW => ?_,
        fun i' hi' _ hloc => absurd hloc (hd i' (by omega) i hi (Nat.ne_of_lt hi'))⟩
      obtain ⟨k, hk', hle⟩ := keyed_of_greaches hG e he heW
      have hle' : (k : Nat) ≤ bkmax H := hle
      exact ⟨k, hk', Nat.lt_of_le_of_lt hle'
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))⟩

omit [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V] in
/-- A source for every byte of a well-formed graph, chosen. -/
theorem exists_readSrc_fun {G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O} (hW : G.Wf) :
    ∃ f : ByteLoc Blk → V × Option Eid,
      ∀ y, ReadSrc initAt G y (f y).1 (f y).2 :=
  Classical.axiomOfChoice fun y => (fun ⟨v, s, h⟩ => ⟨(v, s), h⟩ :
    (∃ v s, ReadSrc initAt G y v s) →
      ∃ p : V × Option Eid, ReadSrc initAt G y p.1 p.2)
    (exists_readSrc _ hW y)

/-- **The decoder is nonempty** (`Binding.Lawful.choose_nonempty`) for a model extensible by
groups of events at the initial value (`hext`): after a `pre`-consistent log the guessing
memory reaches, every request of a thread no event joins has a choice keeping the log
`pre`-consistent (`exists_keeps`, `Binding.pre_append_group`). -/
theorem byte_choose_nonempty
    (hext : ∀ (t : Nat) (G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O)
      (es : List (BLab Md Blk V O × Option Eid)),
      ExtList initAt t G es → G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) →
        (G.snocs t es).Wf ∧ sm.pre (G.snocs t es))
    (H : BLog Md Blk V E) (m : Unit) (hG : (bL).GReaches H m) (t : Tid) {β : Type}
    (q : BReq Md Blk V β)
    (hP : (bL).Pre H) (hJ : (bL).NotJoined H t) : ∃ c, (bL).choose H t q c := by
  obtain ⟨hW0, -⟩ := hP H.length
  rw [List.take_length] at hW0
  obtain ⟨f, hf⟩ := exists_readSrc_fun hW0
  obtain ⟨c, hc, -⟩ := exists_keeps hext hG hP hJ f hf q
  exact ⟨c, hc⟩

end

/-! ## No tearing among joint sources -/

/-- **An access touches the byte its mode names**: the byte at its index in its whole location,
an index below the location's size; a fence touches none. -/
def BAcc.LocOk (a : BAcc Md Blk V) : Prop :=
  a.loc = none ∨ (a.loc = some (a.bmode.acc.byte a.bmode.idx) ∧ a.bmode.idx < a.bmode.acc.size)

omit [DecidableEq Blk] [Inhabited Blk] [ByteInitAt Blk V] in
/-- The accesses of a request touch the bytes their modes name. -/
theorem locOk_accs {β : Type} (q : BReq Md Blk V β) (c : q.Ch) : ∀ a ∈ q.accs c, a.LocOk := by
  cases q with
  | read m g x =>
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact .inr ⟨rfl, List.mem_range.mp hi⟩
  | write m g x bs =>
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact .inr ⟨rfl, List.mem_range.mp hi⟩
  | upd m mf g x f =>
    obtain ⟨c, k⟩ := c
    intro a ha
    simp only [BReq.accs] at ha
    split at ha <;>
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact .inr ⟨rfl, List.mem_range.mp hi⟩
  | fence m g x =>
    intro a ha
    simp only [BReq.accs, List.mem_singleton] at ha
    subst ha
    exact .inl rfl

theorem eq_of_getElem?_range {n i j : Nat} (h : (List.range n)[i]? = some j) : j = i := by
  obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.mp h
  simpa using hj.symm

omit [DecidableEq Blk] [Inhabited Blk] [ByteInitAt Blk V] in
/-- **The accesses of a request share one whole location and its group, and are its bytes in
order**: the `i`-th has index `i`. -/
theorem accs_bmode {β : Type} (q : BReq Md Blk V β) (c : q.Ch) : ∃ X : (AccLoc Blk),
    ∀ i (a : BAcc Md Blk V), (q.accs c)[i]? = some a →
      a.bmode.acc = X ∧ a.bmode.idx = i ∧ a.bmode.grp = q.grp := by
  cases q with
  | read m g x =>
    refine ⟨x, fun i a h => ?_⟩
    simp only [BReq.accs, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨j, hj, rfl⟩ := h
    obtain rfl := eq_of_getElem?_range hj
    exact ⟨rfl, rfl, rfl⟩
  | write m g x bs =>
    refine ⟨x, fun i a h => ?_⟩
    simp only [BReq.accs, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨j, hj, rfl⟩ := h
    obtain rfl := eq_of_getElem?_range hj
    exact ⟨rfl, rfl, rfl⟩
  | upd m mf g x f =>
    obtain ⟨c, k⟩ := c
    refine ⟨x, fun i a h => ?_⟩
    simp only [BReq.accs] at h
    split at h <;>
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain rfl := eq_of_getElem?_range hj
      exact ⟨rfl, rfl, rfl⟩
  | fence m g x =>
    refine ⟨x, fun i a h => ?_⟩
    simp only [BReq.accs] at h
    cases i with
    | zero => cases h; exact ⟨rfl, rfl, rfl⟩
    | succ i => simp at h

/-- The labels of a pool event other than an access have no mode. -/
theorem mode_plab_of_not_mem {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O}
    {race : BRule Md Blk V O} {π : PoolKinds}
    {obs : E → Option O} {p : PoolEv E (BAcc Md Blk V)} {l : BLab Md Blk V O}
    (h : (byteBinding sm race π obs).plab p = some l) (hn : ∀ a, p ≠ .mem a) : l.mode? = none := by
  cases p with
  | mem a => exact absurd rfl (hn a)
  | ev e' =>
    simp only [Binding.plab, PoolEv.labVia, Option.map_eq_some_iff] at h
    obtain ⟨o, -, rfl⟩ := h
    rfl
  | badJoin u why =>
    cases why <;> simp only [Binding.plab, PoolEv.labVia, Option.some.injEq, reduceCtorEq] at h <;>
      (subst h; rfl)
  | spawn _ kd =>
    cases kd <;> simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at h <;> (subst h; rfl)
  | arrive b n kd =>
    cases kd <;> simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at h <;> (subst h; rfl)
  | rdv r e =>
    cases e with
    | meet n kd =>
      cases kd <;> simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at h <;>
        (subst h; rfl)
    | gathered n => simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at h; subst h; rfl
    | _ => simp [Binding.plab, PoolEv.labVia] at h
  | test _ _ m =>
    cases m <;> simp only [Binding.plab, PoolEv.labVia, Option.some.injEq, reduceCtorEq] at h
    subst h; rfl
  | _ =>
    simp only [Binding.plab, PoolEv.labVia, Option.some.injEq, reduceCtorEq] at h <;> (subst h; rfl)

omit [Inhabited Blk] in
/-- A byte of `x` that is byte `k` of a location `a` not mixed with `x`: `a` is `x`, and `k` the
byte's index. -/
theorem acc_eq_of_byte {x a : AccLoc Blk} {i k : Nat} (hi : i < x.size) (hk : k < a.size)
    (h : x.byte i = a.byte k) (hp : x.mixed a = false) : a = x ∧ k = i := by
  have hov : x.overlaps a = true :=
    AccLoc.overlaps_of_has (x.has_byte hi) (by rw [h]; exact a.has_byte hk)
  have hxa : x = a := by simpa [AccLoc.mixed, hov] using hp
  subst hxa
  refine ⟨rfl, ?_⟩
  simp only [AccLoc.byte, Prod.mk.injEq] at h
  omega

omit [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- The joint access of a label of the guessing memory with a source `w`: the source's access (its
group, its thread, and its index less its byte's), when its mode is untorn and its whole location
not mixed with the access's. -/
theorem jacc_facts {G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O} {a : BAcc Md Blk V} {w : Eid}
    {h' : Nat × Nat × Int}
    (h : (G.lab w).bind
      ((BAcc.lab a : BLab Md Blk V O).jacc ByteMode.group ByteMode.idx w) = some h') :
    ∃ lw mb, G.lab w = some lw ∧ lw.mode? = some mb ∧ ModeClass.untorn mb = true ∧
      h' = (mb.grp, w.tid, (w.idx : Int) - mb.idx) ∧ a.bmode.acc.mixed mb.acc = false := by
  obtain ⟨lw, hlw, hj⟩ := Option.bind_eq_some_iff.mp h
  unfold Lab.jacc at hj
  split at hj
  · cases hj
  · rename_i hap
    unfold Lab.aacc Lab.agrp at hj
    split at hj
    · rename_i hat
      cases hmb : lw.mode? with
      | none => rw [hmb] at hj; cases hj
      | some mb =>
        simp only [hmb, Option.bind_some, ByteMode.group, Option.map_some, Option.some.injEq,
          Lab.apos, Option.getD_some] at hj
        refine ⟨lw, mb, hlw, hmb, ?_, hj.symm, ?_⟩
        · simpa [Lab.md, hmb] using hat
        · have h2 : ModeClass.apart mb a.bmode = false := by
            simpa [Lab.apart, BAcc.lab_mode, hmb] using hap
          rw [ByteMode.apart_def, Bool.or_eq_false_iff, AccLoc.mixed_comm] at h2
          exact h2.2
    · cases hj

omit [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- The access of a label of the guessing memory, at event `e`: its group, `e`'s thread, and `e`'s
index less the byte's. -/
theorem aacc_lab {a : BAcc Md Blk V} {e : Eid} {a' : Nat × Nat × Int}
    (h : (BAcc.lab a : BLab Md Blk V O).aacc ByteMode.group ByteMode.idx e = some a') :
    a' = (a.bmode.grp, e.tid, (e.idx : Int) - a.bmode.idx) := by
  simp only [Lab.aacc, Lab.agrp, Lab.apos, BAcc.lab_mode] at h
  split at h
  · simp only [Option.bind_some, ByteMode.group, Option.map_some, Option.some.injEq,
      Option.map_some, Option.getD_some] at h
    exact h.symm
  · cases h

section NTJ
variable {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
  {π : PoolKinds} {obs : E → Option O}

local notation "bL" => byteBinding sm race π obs

theorem locOk_of_greaches {H : BLog Md Blk V E} {m : Unit} (h : (bL).GReaches H m) {u : Tid}
    {a : BAcc Md Blk V}
    (ha : (u, .mem a) ∈ H) : a.LocOk := by
  induction h with
  | nil => cases ha
  | @req H m t β q c v m' _ _ ih =>
    rcases List.mem_append.mp ha with ha | ha
    · exact ih ha
    · change (u, PoolEv.mem a) ∈ tagAccs t (q.accs c) at ha
      simp only [tagAccs, List.mem_map, Prod.mk.injEq] at ha
      obtain ⟨a0, ha0, rfl, h0⟩ := ha
      cases h0
      exact locOk_accs q c _ ha0
  | pool t e _ hne ih =>
    rcases List.mem_append.mp ha with ha | ha
    · exact ih ha
    · simp only [List.mem_singleton, Prod.mk.injEq] at ha
      exact absurd ha.2.symm (hne a)

/-- **A byte event of a reached log touches the byte its mode names**: its location is the byte
at its index in its access's whole location, an index below its size. -/
theorem loc_of_greaches {H : BLog Md Blk V E} {m : Unit} (h : (bL).GReaches H m) {e : Eid}
    {l : BLab Md Blk V O}
    (hl : ((bL).graph H).lab e = some l) {mb : ByteMode Md Blk} (hmb : l.mode? = some mb)
    {y : ByteLoc Blk}
    (hy : l.loc? = some y) : y = mb.acc.byte mb.idx ∧ mb.idx < mb.acc.size := by
  obtain ⟨p, hp, hpl⟩ :=
    lab_poolGraph_mem (bL).plab (PoolEv.src (bL).rsrc) (PoolEv.key (bL).wkey) hl
  obtain ⟨⟨u, pe⟩, hup, rfl⟩ := List.mem_map.mp hp
  by_cases hm : ∃ a, pe = .mem a
  · obtain ⟨a, rfl⟩ := hm
    have hla : BAcc.lab a = l := by
      simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at hpl
      exact hpl
    subst hla
    rw [BAcc.lab_mode] at hmb
    cases hmb
    rw [BAcc.lab_loc] at hy
    rcases locOk_of_greaches h hup with h0 | ⟨h1, h2⟩
    · rw [h0] at hy; cases hy
    · rw [h1] at hy; cases hy; exact ⟨rfl, h2⟩
  · rw [mode_plab_of_not_mem hpl fun a ha => hm ⟨a, ha⟩] at hmb
    cases hmb

/-- A coherence-maximal write's key bounds every key of a write at its location. -/
theorem key_le_of_max {H : BLog Md Blk V E} {w w' : Eid} (hmax : ∀ b, ¬ ((bL).graph H).co w b)
    (hw : ((bL).graph H).isW w) (hw' : ((bL).graph H).isW w')
    (hs : ((bL).graph H).sameLoc w w') {k k' : Nat}
    (hk : keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w = some k)
    (hk' : keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w' = some k') : k' ≤ k :=
  Nat.le_of_not_lt fun hlt => hmax w' ⟨hw, hw', hs, k, k', hk, hk', hlt⟩

/-- **Under the coherence-maximal write at byte `j` of `x`, an untorn write of an access of `x` has
its sibling at byte `j`**: same mode at index `j`, at that byte, with its key, which is at most the
maximal write's. -/
theorem sib_key_le {H : BLog Md Blk V E} {mm : Unit} (hG : (bL).GReaches H mm) {x : AccLoc Blk}
    {i j : Nat}
    (hi : i < x.size) (hj : j < x.size) {wi wj : Eid} {li lj : BLab Md Blk V O}
    {mi : ByteMode Md Blk}
    (hli : ((bL).graph H).lab wi = some li) (hWi : li.isW = true) (hmi : li.mode? = some mi)
    (hai : ModeClass.untorn mi = true) (hxi : li.loc? = some (x.byte i))
    (hpi : x.mixed mi.acc = false)
    (hlj : ((bL).graph H).lab wj = some lj) (hWj : lj.isW = true) (hxj : lj.loc? = some (x.byte j))
    (hmaxj : ∀ b, ¬ ((bL).graph H).co wj b) :
    ∃ w' l', ((bL).graph H).lab w' = some l' ∧ l'.isW = true ∧
      l'.mode? = some { mi with idx := j } ∧ ((bL).graph H).sameLoc wj w' ∧
      ∃ ki kj, keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w' = some ki ∧
        keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) wi = some ki ∧
        keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) wj = some kj ∧ ki ≤ kj := by
  obtain ⟨hy, hidx⟩ := loc_of_greaches hG hli hmi hxi
  obtain ⟨hacc, -⟩ := acc_eq_of_byte hi hidx hy hpi
  obtain ⟨w', l', -, hl', hW', hm', hloc', hk'⟩ :=
    keyAt_sibling_of_greaches hG hli hWi hmi hai (i := j) (by rw [hacc]; exact hj)
  obtain ⟨ki, hki⟩ := keyAt_of_greaches hG ⟨li, hli, hWi⟩
  obtain ⟨kj, hkj⟩ := keyAt_of_greaches hG ⟨lj, hlj, hWj⟩
  have hs : ((bL).graph H).sameLoc wj w' :=
    ⟨x.byte j, by simp [Graph.loc?, hlj, hxj], by simp [Graph.loc?, hl', hloc', hacc]⟩
  refine ⟨w', l', hl', hW', hm', hs, ki, kj, hk'.trans hki, hki, hkj, ?_⟩
  exact key_le_of_max hmaxj ⟨lj, hlj, hWj⟩ ⟨l', hl', hW'⟩ hs hkj (hk'.trans hki)

/-- **The joint untorn sources of an access's bytes are one write group**: two coherence-maximal
writes at bytes `i` and `j` of `x`, untorn, whose whole locations are not mixed with `x`, belong
to one group. Each has a sibling at the other's byte with its key (`keyAt_sibling_of_greaches`,
one key per untorn request), at most the maximal write's there; so the two keys are equal, and the
sibling at byte `j` is the maximal write there (`key_inj_of_wf`). -/
theorem grp_eq_of_max {H : BLog Md Blk V E} {mm : Unit} (hG : (bL).GReaches H mm)
    (hW : ((bL).graph H).Wf) {x : AccLoc Blk} {i j : Nat} (hi : i < x.size) (hj : j < x.size)
    {wi wj : Eid} {li lj : BLab Md Blk V O} {mi mj : ByteMode Md Blk}
    (hli : ((bL).graph H).lab wi = some li) (hWi : li.isW = true) (hmi : li.mode? = some mi)
    (hai : ModeClass.untorn mi = true) (hxi : li.loc? = some (x.byte i))
    (hpi : x.mixed mi.acc = false) (hmaxi : ∀ b, ¬ ((bL).graph H).co wi b)
    (hlj : ((bL).graph H).lab wj = some lj) (hWj : lj.isW = true) (hmj : lj.mode? = some mj)
    (haj : ModeClass.untorn mj = true) (hxj : lj.loc? = some (x.byte j))
    (hpj : x.mixed mj.acc = false) (hmaxj : ∀ b, ¬ ((bL).graph H).co wj b) :
    mi.grp = mj.grp := by
  obtain ⟨w', l', hl', hW', hm', hs, ki, kj, hk', hki, hkj, hle⟩ :=
    sib_key_le hG hi hj hli hWi hmi hai hxi hpi hlj hWj hxj hmaxj
  obtain ⟨-, -, -, -, -, -, kj', ki', -, hkj', hki', hle'⟩ :=
    sib_key_le hG hj hi hlj hWj hmj haj hxj hpj hli hWi hxi hmaxi
  rw [hkj] at hkj'; cases hkj'
  rw [hki] at hki'; cases hki'
  obtain rfl : ki = kj := Nat.le_antisymm hle hle'
  have := key_inj_of_wf (bL).plab (PoolEv.src (bL).rsrc) (PoolEv.key (bL).wkey)
    (fun k => Nat.lt_irrefl k) hW ⟨lj, hlj, hWj⟩ ⟨l', hl', hW'⟩ hs (hkj.trans hk'.symm)
  subst this
  rw [hlj] at hl'; cases hl'
  rw [hmj] at hm'; cases hm'
  rfl


/-- **The joint untorn sources of an access's bytes are one write access**: under the hypotheses of
`grp_eq_of_max`, the two writes share their group, their thread and their access's first event
(their index less their byte's). The write at byte `j` is the sibling of the write at byte `i`
there (same key, `key_inj_of_wf`), at the event the bytes of one request occupy
(`keyAt_sibling_eid_of_greaches`). -/
theorem acc_eq_of_max {H : BLog Md Blk V E} {mm : Unit} (hG : (bL).GReaches H mm)
    (hW : ((bL).graph H).Wf) {x : AccLoc Blk} {i j : Nat} (hi : i < x.size) (hj : j < x.size)
    {wi wj : Eid} {li lj : BLab Md Blk V O} {mi mj : ByteMode Md Blk}
    (hli : ((bL).graph H).lab wi = some li) (hWi : li.isW = true) (hmi : li.mode? = some mi)
    (hai : ModeClass.untorn mi = true) (hxi : li.loc? = some (x.byte i))
    (hpi : x.mixed mi.acc = false) (hmaxi : ∀ b, ¬ ((bL).graph H).co wi b)
    (hlj : ((bL).graph H).lab wj = some lj) (hWj : lj.isW = true) (hmj : lj.mode? = some mj)
    (haj : ModeClass.untorn mj = true) (hxj : lj.loc? = some (x.byte j))
    (hpj : x.mixed mj.acc = false) (hmaxj : ∀ b, ¬ ((bL).graph H).co wj b) :
    (mi.grp, wi.tid, (wi.idx : Int) - mi.idx) = (mj.grp, wj.tid, (wj.idx : Int) - mj.idx) := by
  obtain ⟨-, -, -, -, -, -, ki, kj, -, hki, hkj, hle⟩ :=
    sib_key_le hG hi hj hli hWi hmi hai hxi hpi hlj hWj hxj hmaxj
  obtain ⟨-, -, -, -, -, -, kj', ki', -, hkj', hki', hle'⟩ :=
    sib_key_le hG hj hi hlj hWj hmj haj hxj hpj hli hWi hxi hmaxi
  rw [hkj] at hkj'; cases hkj'
  rw [hki] at hki'; cases hki'
  obtain rfl : ki = kj := Nat.le_antisymm hle hle'
  obtain ⟨hy, hidx⟩ := loc_of_greaches hG hli hmi hxi
  obtain ⟨hacc, -⟩ := acc_eq_of_byte hi hidx hy hpi
  obtain ⟨hle0, l', hl', hW', hm', hloc', hk'⟩ :=
    keyAt_sibling_eid_of_greaches hG hli hWi hmi hai (i := j) (by rw [hacc]; exact hj)
  have hs : ((bL).graph H).sameLoc wj ⟨wi.tid, wi.idx - mi.idx + j⟩ :=
    ⟨x.byte j, by simp [Graph.loc?, hlj, hxj], by simp [Graph.loc?, hl', hloc', hacc]⟩
  have := key_inj_of_wf (bL).plab (PoolEv.src (bL).rsrc) (PoolEv.key (bL).wkey)
    (fun k => Nat.lt_irrefl k) hW ⟨lj, hlj, hWj⟩ ⟨l', hl', hW'⟩ hs (hkj.trans (hk'.trans hki).symm)
  subst this
  rw [hlj] at hl'; cases hl'
  rw [hmj] at hm'; cases hm'
  simp only [Prod.mk.injEq, true_and]
  omega

end NTJ

section NT2
variable {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
  {π : PoolKinds} {obs : E → Option O}

local notation "bN" => byteBinding (sm.withNoTearJ ByteMode.group ByteMode.idx) race π obs

/-- **A request has a choice keeping a reached log `pre`-consistent under no tearing among joint
sources**, for a model extensible by groups of events at the initial value (`hext`): the choice
of `exists_group` (each byte reads the coherence-maximal write `f` gives), whose access is new
(`accReads_of_next`) and whose joint sources are one write access (`acc_eq_of_max`). -/
theorem exists_keepsNTJ
    (hext : ∀ (t : Nat) (G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O)
      (es : List (BLab Md Blk V O × Option Eid)),
      ExtList initAt t G es → G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) →
        (G.snocs t es).Wf ∧ sm.pre (G.snocs t es))
    {H : BLog Md Blk V E} {m : Unit} (hG : (bN).GReaches H m) {t : Tid} (hP : (bN).Pre H)
    (hJ : (bN).NotJoined H t) (f : ByteLoc Blk → V × Option Eid)
    (hf : ∀ y, ReadSrc initAt ((bN).graph H) y (f y).1 (f y).2)
    {β : Type} (q : BReq Md Blk V β) :
    ∃ c, (bN).choose H t q c ∧
      ∀ (s₀ : SMem Blk V), (∀ y, (f y).1 = s₀ y) → ∀ v s₁, srun q s₀ = .ok (v, s₁) →
      q.gans c = v := by
  obtain ⟨c, n, A, S, hacc, hd, hx, hs0, hs, hk, hans⟩ :=
    exists_group (sm := sm.withNoTearJ ByteMode.group ByteMode.idx) (race := race) (π := π)
      (obs := obs) (bkmax H + 1) hf (fun w hw => keyAt_of_greaches hG hw) q
  obtain ⟨hW0, hc0⟩ := hP H.length
  rw [List.take_length] at hW0 hc0
  have hlive := (bN).graph_notJoined hJ
  -- the accesses: one whole location `X`, the `i`-th at index `i`, in the request's group
  obtain ⟨X, hX⟩ := accs_bmode q c
  have hAm : ∀ i < n, A i ∈ q.accs c := fun i hi => by
    rw [hacc]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hA : ∀ i < n, (A i).bmode.acc = X ∧ (A i).bmode.idx = i ∧ (A i).bmode.grp = q.grp :=
    fun i hi => hX i (A i) (by rw [hacc]; simp [hi])
  -- a source is a coherence-maximal write at the access's byte
  have hsrcF : ∀ i < n, ∀ w, S i = some w → ((bN).graph H).isW w ∧
      ((bN).graph H).loc? w = some (X.byte i) ∧ (∀ b, ¬ ((bN).graph H).co w b) ∧ i < X.size := by
    intro i hi w hw
    obtain ⟨y, hy⟩ := hx i hi
    obtain ⟨hR, hWw, hlocw, hmax, -⟩ := hy.src_some w hw
    have hly : (BAcc.lab (A i) : BLab Md Blk V O).loc? = some y := hy.loc_of_isR hR
    rw [BAcc.lab_loc] at hly
    obtain ⟨hacc', hidx, -⟩ := hA i hi
    rcases locOk_accs q c (A i) (hAm i hi) with h0 | ⟨h1, h2⟩
    · rw [h0] at hly; cases hly
    · rw [hacc', hidx] at h1 h2
      rw [h1] at hly; cases hly
      exact ⟨hWw, hlocw, hmax, h2⟩
  -- the joint groups of the sources agree
  have hpair : ∀ i < n, ∀ j < n, ∀ wi wj hi' hj', S i = some wi → S j = some wj →
      (((bN).graph H).lab wi).bind
      ((BAcc.lab (A i) : BLab Md Blk V O).jacc ByteMode.group ByteMode.idx wi) = some hi' →
      (((bN).graph H).lab wj).bind
      ((BAcc.lab (A j) : BLab Md Blk V O).jacc ByteMode.group ByteMode.idx wj) = some hj' →
      hi' = hj' := by
    intro i hi j hj wi wj hi' hj' hwi hwj hgi hgj
    obtain ⟨li, mi, hli, hmi, hai, rfl, hpi⟩ := jacc_facts hgi
    obtain ⟨lj, mj, hlj, hmj, haj, rfl, hpj⟩ := jacc_facts hgj
    obtain ⟨⟨li', hli', hWi⟩, hxi, hmaxi, hiX⟩ := hsrcF i hi wi hwi
    obtain ⟨⟨lj', hlj', hWj⟩, hxj, hmaxj, hjX⟩ := hsrcF j hj wj hwj
    rw [hli] at hli'; cases hli'
    rw [hlj] at hlj'; cases hlj'
    rw [(hA i hi).1] at hpi; rw [(hA j hj).1] at hpj
    exact acc_eq_of_max hG hW0 hiX hjX hli hWi hmi hai (by simpa [Graph.loc?, hli] using hxi) hpi
      hmaxi hlj hWj hmj haj (by simpa [Graph.loc?, hlj] using hxj) hpj hmaxj
  obtain ⟨h, hh⟩ : ∃ h : Nat × Nat × Int, ∀ i < n, ∀ w, S i = some w → ∀ h',
      (((bN).graph H).lab w).bind
      ((BAcc.lab (A i) : BLab Md Blk V O).jacc ByteMode.group ByteMode.idx w) = some h' →
      h' = h := by
    by_cases hex : ∃ i, i < n ∧ ∃ w h', S i = some w ∧
        (((bN).graph H).lab w).bind
        ((BAcc.lab (A i) : BLab Md Blk V O).jacc ByteMode.group ByteMode.idx w) = some h'
    · obtain ⟨i0, hi0, w0, h0, hw0, hj0⟩ := hex
      exact ⟨h0, fun i hi w hw h' hj => hpair i hi i0 hi0 w w0 h' h0 hw hw0 hj hj0⟩
    · exact ⟨(0, 0, 0), fun i hi w hw h' hj => absurd ⟨i, hi, w, h', hw, hj⟩ hex⟩
  -- the extension
  have hE : ExtList initAt ((bN).thr t) ((bN).graph H)
      ((List.range n).map fun i => ((bN).alab (A i), S i)) := by
    refine ExtList.of_distinct ?_ fun e he => ?_
    · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun hi hj hij => ?_)
      exact hd _ (List.mem_range.mp hi) _ (List.mem_range.mp hj) (Nat.ne_of_lt hij)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact hx i (List.mem_range.mp hi)
  have hpre : ∀ j ≤ n,
      (((bN).graph H).snocs ((bN).thr t) ((List.range j).map fun i => ((bN).alab (A i), S i))).Wf ∧
      (sm.withNoTearJ ByteMode.group ByteMode.idx).pre
        (((bN).graph H).snocs ((bN).thr t) ((List.range j).map fun i => ((bN).alab (A i), S i))) :=
    fun j hj => by
      have hEj := hE.take j
      rw [← List.map_take, List.take_range, Nat.min_eq_left hj] at hEj
      obtain ⟨h1, h2⟩ := hext _ _ _ hEj hW0 hc0.1 hlive
      refine ⟨h1, h2, (noTearJ_snocs hEj hW0 hc0.2
        (accReads_of_next (a := (q.grp, (bN).thr t,
          ((((bN).graph H).len ((bN).thr t) : Nat) : Int))) (Int.le_refl _) h) ?_ ?_).1⟩
      · intro k hk a' ha'
        simp only [List.length_map, List.length_range] at hk
        simp only [List.getElem_map, List.getElem_range] at ha'
        rw [aacc_lab ha']
        obtain ⟨-, hidx, hgrp⟩ := hA k (by omega)
        rw [hidx, hgrp]
        simp
      · intro e he w hew
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
        have hi' : i < n := by have := List.mem_range.mp hi; omega
        exact ⟨Graph.mem_of_isW (hsrcF i hi' w hew).1, fun h' hj' => hh i hi' w hew h' hj'⟩
  have hk' : ∀ i < n, ((bN).alab (A i)).isW = true → ∃ kn,
      PoolEv.key (E := E) (bN).wkey (.mem (A i)) = some kn ∧
      (∀ e ∈ H, ((bN).plab e.2).any Lab.isW = true → ∃ k, PoolEv.key (bN).wkey e.2 = some k ∧
        k < kn) ∧
      ∀ i' < i, ((bN).alab (A i')).isW = true → ((bN).alab (A i')).loc? = ((bN).alab (A i)).loc? →
        ∃ k, PoolEv.key (E := E) (bN).wkey (.mem (A i')) = some k ∧ k < kn :=
    fun i hi hW => by
      obtain ⟨j, hj⟩ := hk i hi hW
      refine ⟨bkmax H + 1 + j, hj, fun e he heW => ?_,
        fun i' hi' _ hloc => absurd hloc (hd i' (by omega) i hi (Nat.ne_of_lt hi'))⟩
      obtain ⟨k, hk', hle⟩ := keyed_of_greaches hG e he heW
      have hle' : (k : Nat) ≤ bkmax H := hle
      exact ⟨k, hk', Nat.lt_of_le_of_lt hle'
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))⟩
  have heq := (bN).graph_append_snocs (fun k => Nat.lt_irrefl k) (fun _ _ _ => Nat.lt_trans) A S
    (fun j hj => (hpre j hj).1) hs0 hs hk'
  have hPre : (bN).Pre (H ++ tagAccs t ((List.range n).map A)) := by
    intro m'
    by_cases hm : m' ≤ H.length
    · rw [List.take_append_of_le_length hm]; exact hP m'
    · rw [List.take_append, List.take_of_length_le (by omega), tagAccs, ← List.map_take,
        ← List.map_take, List.take_range]
      have hj : min (m' - H.length) n ≤ n := Nat.min_le_right _ _
      unfold Binding.CG
      have := heq _ hj
      simp only [tagAccs] at this
      rw [this]
      exact hpre _ hj
  refine ⟨c, ?_, hans⟩
  show (byteBase _ race π obs Tid.enc).Pre (H ++ tagAccs t (q.accs c))
  rw [hacc]
  exact hPre

/-- **The decoder under no tearing among joint sources is nonempty**, for a model extensible by
groups of events at the initial value (`hext`). -/
theorem byteNTJ_choose_nonempty
    (hext : ∀ (t : Nat) (G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O)
      (es : List (BLab Md Blk V O × Option Eid)),
      ExtList initAt t G es → G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) →
        (G.snocs t es).Wf ∧ sm.pre (G.snocs t es))
    (H : BLog Md Blk V E) (m : Unit) (hG : (bN).GReaches H m) (t : Tid) {β : Type}
    (q : BReq Md Blk V β)
    (hP : (bN).Pre H) (hJ : (bN).NotJoined H t) : ∃ c, (bN).choose H t q c := by
  obtain ⟨hW0, -⟩ := hP H.length
  rw [List.take_length] at hW0
  obtain ⟨f, hf⟩ := exists_readSrc_fun hW0
  obtain ⟨c, hc, -⟩ := exists_keepsNTJ hext hG hP hJ f hf q
  exact ⟨c, hc⟩

end NT2

/-! ## No tearing in coherence -/

omit [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- The access of a label of the guessing memory among the modes `untorn`, at event `e`, when it
has one: its group, `e`'s thread, and `e`'s index less the byte's (as `aacc_lab`). -/
theorem aacc_lab_of {a : BAcc Md Blk V} {e : Eid} {a' : Nat × Nat × Int}
    {untorn : ByteMode Md Blk → Bool}
    (h : (BAcc.lab a : BLab Md Blk V O).aacc ByteMode.group ByteMode.idx e untorn = some a') :
    a' = (a.bmode.grp, e.tid, (e.idx : Int) - a.bmode.idx) := by
  simp only [Lab.aacc, Lab.agrp, Lab.apos, BAcc.lab_mode] at h
  split at h
  · simp only [Option.bind_some, ByteMode.group, Option.map_some, Option.some.injEq,
      Option.map_some, Option.getD_some] at h
    exact h.symm
  · cases h

section NTC
variable {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
  {π : PoolKinds} {obs : E → Option O}

local notation "bC" => byteBinding (sm.withNoTearC ByteMode.group ByteMode.idx) race π obs

/-- **A request has a choice keeping a reached log `pre`-consistent under no tearing in
coherence**, for a model extensible by groups of events at the initial value (`hext`): the choice
of `exists_group`, each byte reading the coherence-maximal write `f` gives. Its access is new, and
no write of the log is coherence-after a byte's source (`noTearC_snocs`); unlike no tearing among
joint sources, the sources' groups need not agree. -/
theorem exists_keepsNTC
    (hext : ∀ (t : Nat) (G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O)
      (es : List (BLab Md Blk V O × Option Eid)),
      ExtList initAt t G es → G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) →
        (G.snocs t es).Wf ∧ sm.pre (G.snocs t es))
    {H : BLog Md Blk V E} {m : Unit} (hG : (bC).GReaches H m) {t : Tid} (hP : (bC).Pre H)
    (hJ : (bC).NotJoined H t) (f : ByteLoc Blk → V × Option Eid)
    (hf : ∀ y, ReadSrc initAt ((bC).graph H) y (f y).1 (f y).2)
    {β : Type} (q : BReq Md Blk V β) :
    ∃ c, (bC).choose H t q c ∧
      ∀ (s₀ : SMem Blk V), (∀ y, (f y).1 = s₀ y) → ∀ v s₁, srun q s₀ = .ok (v, s₁) →
      q.gans c = v := by
  obtain ⟨c, n, A, S, hacc, hd, hx, hs0, hs, hk, hans⟩ :=
    exists_group (sm := sm.withNoTearC ByteMode.group ByteMode.idx) (race := race) (π := π)
      (obs := obs) (bkmax H + 1) hf (fun w hw => keyAt_of_greaches hG hw) q
  obtain ⟨hW0, hc0⟩ := hP H.length
  rw [List.take_length] at hW0 hc0
  have hlive := (bC).graph_notJoined hJ
  -- the accesses: one whole location `X`, the `i`-th at index `i`, in the request's group
  obtain ⟨X, hX⟩ := accs_bmode q c
  have hA : ∀ i < n, (A i).bmode.acc = X ∧ (A i).bmode.idx = i ∧ (A i).bmode.grp = q.grp :=
    fun i hi => hX i (A i) (by rw [hacc]; simp [hi])
  -- a source is a coherence-maximal write of the log
  have hsrcF : ∀ i < n, ∀ w, S i = some w → ((bC).graph H).mem w ∧
      ∀ b, ¬ ((bC).graph H).co w b := by
    intro i hi w hw
    obtain ⟨y, hy⟩ := hx i hi
    obtain ⟨-, hWw, -, hmax, -⟩ := hy.src_some w hw
    exact ⟨Graph.mem_of_isW hWw, hmax⟩
  -- the extension
  have hE : ExtList initAt ((bC).thr t) ((bC).graph H)
      ((List.range n).map fun i => ((bC).alab (A i), S i)) := by
    refine ExtList.of_distinct ?_ fun e he => ?_
    · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun hi hj hij => ?_)
      exact hd _ (List.mem_range.mp hi) _ (List.mem_range.mp hj) (Nat.ne_of_lt hij)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact hx i (List.mem_range.mp hi)
  have hpre : ∀ j ≤ n,
      (((bC).graph H).snocs ((bC).thr t) ((List.range j).map fun i => ((bC).alab (A i), S i))).Wf ∧
      (sm.withNoTearC ByteMode.group ByteMode.idx).pre
        (((bC).graph H).snocs ((bC).thr t) ((List.range j).map fun i => ((bC).alab (A i), S i))) :=
    fun j hj => by
      have hEj := hE.take j
      rw [← List.map_take, List.take_range, Nat.min_eq_left hj] at hEj
      obtain ⟨h1, h2⟩ := hext _ _ _ hEj hW0 hc0.1 hlive
      refine ⟨h1, h2, noTearC_snocs (a := (q.grp, (bC).thr t,
          ((((bC).graph H).len ((bC).thr t) : Nat) : Int))) hW0 hc0.2 (Int.le_refl _) ?_ ?_⟩
      · intro k hk a' ha'
        simp only [List.length_map, List.length_range] at hk
        simp only [List.getElem_map, List.getElem_range] at ha'
        rw [aacc_lab_of ha']
        obtain ⟨-, hidx, hgrp⟩ := hA k (by omega)
        rw [hidx, hgrp]
        simp
      · intro e he w hew
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
        have hi' : i < n := by have := List.mem_range.mp hi; omega
        exact hsrcF i hi' w hew
  have hk' : ∀ i < n, ((bC).alab (A i)).isW = true → ∃ kn,
      PoolEv.key (E := E) (bC).wkey (.mem (A i)) = some kn ∧
      (∀ e ∈ H, ((bC).plab e.2).any Lab.isW = true → ∃ k, PoolEv.key (bC).wkey e.2 = some k ∧
        k < kn) ∧
      ∀ i' < i, ((bC).alab (A i')).isW = true → ((bC).alab (A i')).loc? = ((bC).alab (A i)).loc? →
        ∃ k, PoolEv.key (E := E) (bC).wkey (.mem (A i')) = some k ∧ k < kn :=
    fun i hi hW => by
      obtain ⟨j, hj⟩ := hk i hi hW
      refine ⟨bkmax H + 1 + j, hj, fun e he heW => ?_,
        fun i' hi' _ hloc => absurd hloc (hd i' (by omega) i hi (Nat.ne_of_lt hi'))⟩
      obtain ⟨k, hk', hle⟩ := keyed_of_greaches hG e he heW
      have hle' : (k : Nat) ≤ bkmax H := hle
      exact ⟨k, hk', Nat.lt_of_le_of_lt hle'
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))⟩
  have heq := (bC).graph_append_snocs (fun k => Nat.lt_irrefl k) (fun _ _ _ => Nat.lt_trans) A S
    (fun j hj => (hpre j hj).1) hs0 hs hk'
  have hPre : (bC).Pre (H ++ tagAccs t ((List.range n).map A)) := by
    intro m'
    by_cases hm : m' ≤ H.length
    · rw [List.take_append_of_le_length hm]; exact hP m'
    · rw [List.take_append, List.take_of_length_le (by omega), tagAccs, ← List.map_take,
        ← List.map_take, List.take_range]
      have hj : min (m' - H.length) n ≤ n := Nat.min_le_right _ _
      unfold Binding.CG
      have := heq _ hj
      simp only [tagAccs] at this
      rw [this]
      exact hpre _ hj
  refine ⟨c, ?_, hans⟩
  show (byteBase _ race π obs Tid.enc).Pre (H ++ tagAccs t (q.accs c))
  rw [hacc]
  exact hPre

/-- **The decoder under no tearing in coherence is nonempty**, for a model extensible by groups of
events at the initial value (`hext`). -/
theorem byteNTC_choose_nonempty
    (hext : ∀ (t : Nat) (G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O)
      (es : List (BLab Md Blk V O × Option Eid)),
      ExtList initAt t G es → G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) →
        (G.snocs t es).Wf ∧ sm.pre (G.snocs t es))
    (H : BLog Md Blk V E) (m : Unit) (hG : (bC).GReaches H m) (t : Tid) {β : Type}
    (q : BReq Md Blk V β)
    (hP : (bC).Pre H) (hJ : (bC).NotJoined H t) : ∃ c, (bC).choose H t q c := by
  obtain ⟨hW0, -⟩ := hP H.length
  rw [List.take_length] at hW0
  obtain ⟨f, hf⟩ := exists_readSrc_fun hW0
  obtain ⟨c, hc, -⟩ := exists_keepsNTC hext hG hP hJ f hf q
  exact ⟨c, hc⟩

end NTC

/-! ## Over the index -/

omit [Inhabited Blk] [ByteInit V] in
/-- **The model of a fit base and update atomicity is extensible by groups** of events at initial
value: SC, RC11 and coherence-only (`ExtList.snocs_pre`, `ExtList.snocs_pre_rc11`,
`ExtList.snocs_pre_coh`), with update atomicity among the joint sources of a reading bounded at a
sink (`ExtList.snocs_preJ`, `ExtList.snocs_preJ_rc11`, `ExtList.snocs_preJ_coh`). -/
theorem byteCore_ext {b : BBase Md Blk V O} {u : BUpd Md Blk V O} (hb : b.Ok) (hu : u.Ok) :
    ∀ (t : Nat) (G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O)
    (es : List (BLab Md Blk V O × Option Eid)),
      ExtList initAt t G es → G.Wf → (byteCore b u).pre G →
        (∀ a, G.lab a ≠ some (.join t)) →
          (G.snocs t es).Wf ∧ (byteCore b u).pre (G.snocs t es) := by
  cases b <;> cases u
  · exact fun _ _ _ hE hw hc hl => hE.snocs_pre hw hc hl
  · exact fun _ _ _ hE hw hc hl => hE.snocs_preJ hw hc hl hu
  · exact fun _ _ _ hE hw hc hl => hE.snocs_pre_rc11 hb hw hc hl
  · exact fun _ _ _ hE hw hc hl => hE.snocs_preJ_rc11 hb hw hc hl hu
  · exact fun _ _ _ hE hw hc hl => hE.snocs_pre_coh hb hw hc hl
  · exact fun _ _ _ hE hw hc hl => hE.snocs_preJ_coh hb hw hc hl hu

/-- **The decoder of a fit index is nonempty** (`Binding.Lawful.choose_nonempty`): with torn reads
allowed (`byte_choose_nonempty`), no tearing among joint sources
(`byteNTJ_choose_nonempty`) or no tearing in coherence (`byteNTC_choose_nonempty`), from the
extensibility of its base and update atomicity (`byteCore_ext`). -/
theorem byteModel_choose_nonempty {ix : BIx Md Blk V O} (h : ix.Ok) {race : BRule Md Blk V O}
    {π : PoolKinds} {obs : E → Option O} (H : BLog Md Blk V E) (m : Unit)
    (hG : (byteBinding (byteModel ix) race π obs).GReaches H m) (t : Tid) {β : Type}
    (q : BReq Md Blk V β)
    (hP : (byteBinding (byteModel ix) race π obs).Pre H)
    (hJ : (byteBinding (byteModel ix) race π obs).NotJoined H t) :
    ∃ c, (byteBinding (byteModel ix) race π obs).choose H t q c := by
  obtain ⟨b, u, tr⟩ := ix
  cases tr
  · exact byte_choose_nonempty (byteCore_ext h.base h.upd) H m hG t q hP hJ
  · exact absurd rfl h.tear
  · exact byteNTJ_choose_nonempty (byteCore_ext h.base h.upd) H m hG t q hP hJ
  · exact byteNTC_choose_nonempty (byteCore_ext h.base h.upd) H m hG t q hP hJ

end FVM.Memory.Binding
