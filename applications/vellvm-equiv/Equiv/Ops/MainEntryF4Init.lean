import Equiv.Ops.MainEntryF4Alloc
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr Equiv.Ops.MainEntryF4 Vellvm.Utils.ListUtil
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV


/-!
# `@main`'s entry for F4 modules: the globals' initialisers

`GInit g v bs` is the initialiser premise (the `hv` fallback): `g`'s initialiser denotes `v` from any
state without changing it, and `v`
serialises to `bs`, of `g_typ`'s store size. Under it, `globals_init_run` runs
`initialize_globals`, keeps `AInv` (`AInv.writeSt`), leaves the environments unchanged, and ends
with every global's bytes equal to its serialised initialiser (`Holds`, stated as bytes, not as a
load). Earlier contents survive later writes because the table's allocation ids are distinct per
name and each id's bytes lie in its own entry's range.
-/

namespace Equiv.Ops.MainEntryF4
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

abbrev SS (dt : dtyp) : Nat := (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat

/-- **The initialiser premise** (the hv fallback): `g`'s initialiser `e` denotes `v` from any
state without changing it, and `v` serialises at `g_typ` to `bs`, of `g_typ`'s store size. -/
def GInit (g : global dtyp) (v : dvalue) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) : Prop :=
  ∃ e, g.g_exp = some e ∧ (∀ s, TopRet (denote_exp (some g.g_typ) e) s s v) ∧
    Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes g.g_typ v none = .raise_ret bs ∧ bs.length = SS g.g_typ

/-- The state after writing `bs` at `addr` with allocation `aid`. -/
def writeSt (s : FusedS) (addr : Z) (aid : N) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) : FusedS :=
  (Equiv.Ops.VState.setMem s.1 (Equiv.Ops.setRange (Equiv.Ops.memV s.1) aid addr.toInt bs), s.2)

theorem read_writeSt (s : FusedS) (addr aid bs) (z : Z) :
    read_byte_raw_mem (Equiv.Ops.memV (writeSt s addr aid bs).1) z =
      if h : addr.toInt ≤ z.toInt ∧ z.toInt < addr.toInt + bs.length then some (bs[(z.toInt - addr.toInt).toNat]'(by omega), some aid)
      else read_byte_raw_mem (Equiv.Ops.memV s.1) z :=
  Equiv.Ops.find_setRange aid bs _ _ z

/-- A byte in `x`'s written range held a byte of `aid` before the write. -/
theorem own_before {σ : Equiv.Bridge.VState} {addr : Z} {aid : N} {n : Nat} (how : Owns σ addr aid n)
    {z : Z} (h1 : addr.toInt ≤ z.toInt) (h2 : z.toInt < addr.toInt + n) :
    ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) z = some (mb, some aid) := by
  obtain ⟨mb, h⟩ := how (z.toInt - addr.toInt).toNat (by omega)
  have : Z.ofInt (addr.toInt + ((z.toInt - addr.toInt).toNat : Nat)) = z := by
    apply Z.toInt_inj; rw [Z.toInt_ofInt]; omega
  rw [this] at h; exact ⟨mb, h⟩

/-- **Writing within an entry's own range keeps the invariant.** -/
theorem AInv.writeSt {L} {s : FusedS} (h : AInv L s) {x : raw_id} {dt : dtyp} (hx : (x, dt) ∈ L)
    {addr : Z} {aid : N} (hl : Maps.lookup x s.2.2 = some (Equiv.Ops.vptr (addr, some [aid])))
    (bs) (hlen : bs.length ≤ SS dt) : AInv L (writeSt s addr aid bs) := by
  obtain ⟨he, hb, h1, h2, h3, h4⟩ := h
  obtain ⟨a0, aid0, hl0, -, -, haid, how⟩ := h1 _ hx
  rw [hl] at hl0; cases hl0
  refine ⟨he.setMem _, ?_, ?_, h2, h3, ?_⟩
  · intro z mb a hz
    rw [read_writeSt] at hz
    split at hz
    · cases hz; exact haid
    · exact hb z mb a hz
  · intro p hp
    obtain ⟨a', aid', hl', hpos, hal, hle, how'⟩ := h1 p hp
    refine ⟨a', aid', hl', hpos, hal, hle, ?_⟩
    intro i hi
    obtain ⟨mb, hmb⟩ := how' i hi
    rw [read_writeSt]
    split
    · rename_i hin
      obtain ⟨mb2, hmb2⟩ := own_before (n := SS dt) how hin.1 (by have := hin.2; omega)
      rw [hmb] at hmb2; cases hmb2
      exact ⟨_, rfl⟩
    · exact ⟨mb, hmb⟩
  · intro p hp a' aid' hl' z mb hz
    change Maps.lookup _ s.2.2 = _ at hl'
    rw [read_writeSt] at hz
    split at hz
    · rename_i hin
      cases hz
      obtain ⟨mb2, hmb2⟩ := own_before (n := SS dt) how hin.1 (by have := hin.2; omega)
      exact h4 p hp a' aid hl' z mb2 hmb2
    · exact h4 p hp a' aid' hl' z mb hz

/-- **Contents of a global**: `g`'s name is bound to `(addr, some [aid])`, and the bytes from
`addr` are exactly `bs`, owned by `aid`. -/
def Holds (s : FusedS) (g : global dtyp) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) : Prop :=
  ∃ addr aid, Maps.lookup g.g_ident s.2.2 = some (Equiv.Ops.vptr (addr, some [aid])) ∧
    ∀ i (h : i < bs.length), read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (addr.toInt + i)) = some (bs[i], some aid)

/-- **Vellvm's store loop**: successive runs of `store`, each returning, through a pointer
`(a, some [aid])`; the list records each run's type, pointer and value. The `VAllocs` analogue for
`initialize_globals`, each step in `MemInv.init_store`'s run shape. -/
inductive VStores : Equiv.Bridge.VState → List (dtyp × (Z × N) × dvalue) → Equiv.Bridge.VState → Prop
  | nil (σ : Equiv.Bridge.VState) : VStores σ [] σ
  | cons {σ σ1 σ' : Equiv.Bridge.VState} (dt : dtyp) (a : Z) (aid : N) (v : dvalue) {rest}
      (hrun : runMemE (handle_memoryM (Store dt (Equiv.Ops.vptr (a, some [aid])) v)) σ = .raise_ret (σ1, ()))
      (tl : VStores σ1 rest σ') : VStores σ ((dt, (a, aid), v) :: rest) σ'

theorem VStores.append {σ σ1 σ2 : Equiv.Bridge.VState} {xs ys} (h1 : VStores σ xs σ1) (h2 : VStores σ1 ys σ2) :
    VStores σ (xs ++ ys) σ2 := by
  revert h2
  induction h1 with
  | nil => intro h2; simpa using h2
  | cons dt a aid v hrun _ ih => intro h2; exact VStores.cons dt a aid v hrun (ih h2)

/-- The stores of `initialize_globals` against the globals: `ws[i]` is the `i`-th global's store,
at its type, through the pointer its name is bound to in `s`, of its initial value `(ini g).1`. -/
def StoreTab (s : FusedS) (gs : List (global dtyp)) (ini : global dtyp → dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte)
    (ws : List (dtyp × (Z × N) × dvalue)) : Prop :=
  ws.length = gs.length ∧ ∀ gw ∈ gs.zip ws, gw.2.1 = gw.1.g_typ ∧
    Maps.lookup gw.1.g_ident s.2.2 = some (Equiv.Ops.vptr (gw.2.2.1.1, some [gw.2.2.1.2])) ∧ gw.2.2.2 = (ini gw.1).1

/-- **The globals' initialisers**: each global's bytes become its serialised initialiser, the
invariant is kept, and every global's contents hold at the end. -/
theorem globals_init_run (gs : List (global dtyp)) (L : List (raw_id × dtyp)) (s : FusedS) (h : AInv L s)
    (hL : globTab gs ⊆ L) (hal : ∀ g ∈ gs, g.g_alias = false)
    (hnd : (gs.map (·.g_ident)).Nodup)
    (ini : global dtyp → dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hgi : ∀ g ∈ gs, GInit g (ini g).1 (ini g).2) :
    ∃ s', TopRet (initialize_globals gs) s s' () ∧ AInv L s' ∧ s'.2 = s.2 ∧
      (∀ g ∈ gs, Holds s' g (ini g).2) ∧ ∃ ws, StoreTab s gs ini ws ∧ VStores s.1 ws s'.1 := by
  unfold initialize_globals
  refine TopRet.loop_pre initialize_global gs
    (fun pre s' => AInv L s' ∧ s'.2 = s.2 ∧ (∀ g ∈ pre, Holds s' g (ini g).2) ∧
      ∃ ws, StoreTab s pre ini ws ∧ VStores s.1 ws s'.1) ?_ s ⟨h, rfl, by simp, [], ⟨rfl, by simp⟩, VStores.nil _⟩
  intro pre g post he s1 ⟨hs, h2, hc, ws, hwt, hws⟩
  have hg : g ∈ gs := by rw [← he]; simp
  have hgL : (g.g_ident, g.g_typ) ∈ L := hL (List.mem_map.2 ⟨g, hg, rfl⟩)
  obtain ⟨a, aid, hl, -, -, -, how⟩ := hs.2.2.1 _ hgL
  obtain ⟨e, hge, hv, hser, hlen⟩ := hgi g hg
  obtain ⟨s', hrun, -, rfl⟩ := initialize_global_step g s1 hs.1 (hal g hg) a aid hl e hge _ (hv s1) _ hser
    (fun i hi => how i (by dsimp only; simp only [SS] at hlen; omega))
  refine ⟨_, (), hrun, ?_, h2, ?_, ws ++ [(g.g_typ, (a, aid), (ini g).1)], ?_, ?_⟩
  · exact hs.writeSt hgL hl _ (by omega)
  · intro g' hg'
    rcases List.mem_append.1 hg' with hg' | hg'
    · obtain ⟨a', aid', hl', hc'⟩ := hc g' hg'
      refine ⟨a', aid', hl', fun i hi => ?_⟩
      have := read_writeSt s1 a aid (ini g).2 (Z.ofInt (a'.toInt + i))
      change read_byte_raw_mem (Equiv.Ops.memV (writeSt s1 a aid (ini g).2).1) _ = _
      rw [this]
      split
      · rename_i hin
        -- the address held `aid'`'s byte and `aid`'s byte: so `g' = g`, against `Nodup`
        exfalso
        obtain ⟨mb2, hmb2⟩ := own_before (n := SS g.g_typ) how hin.1 (by have := hin.2; omega)
        rw [hc' i hi] at hmb2; cases hmb2
        have hg'L : (g'.g_ident, g'.g_typ) ∈ L := hL (List.mem_map.2 ⟨g', by rw [← he]; simp [hg'], rfl⟩)
        have hid := hs.2.2.2.2.1 _ hg'L _ hgL a' a aid hl' hl
        rw [← he] at hnd
        simp only [List.map_append, List.map_cons] at hnd
        have hm : g'.g_ident ∈ pre.map (·.g_ident) := List.mem_map.2 ⟨g', hg', rfl⟩
        simp only at hid; rw [hid] at hm
        exact (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_cons_self) rfl
      · exact hc' i hi
    · obtain rfl : g' = g := by simpa using hg'
      refine ⟨a, aid, hl, fun i hi => ?_⟩
      change read_byte_raw_mem (Equiv.Ops.memV (writeSt s1 a aid (ini g').2).1) _ = _
      rw [read_writeSt]
      rw [dif_pos (by rw [Z.toInt_ofInt]; omega)]
      congr 3; rw [Z.toInt_ofInt]; omega
  · refine ⟨by simp [hwt.1], ?_⟩
    rw [List.zip_append hwt.1.symm]
    intro gw hgw
    rcases List.mem_append.1 hgw with hgw | hgw
    · exact hwt.2 gw hgw
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hgw
      subst hgw
      exact ⟨rfl, by rw [← h2]; exact hl, rfl⟩
  · refine hws.append (VStores.cons _ a aid _ ?_ (VStores.nil _))
    exact store_run _ a aid _ s1.1 _ hser (fun i hi => how i (by dsimp only; simp only [SS] at hlen; omega))

end Equiv.Ops.MainEntryF4
