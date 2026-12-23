import Equiv.Ops.MemInvInitF4Defs
import Equiv.Ops.GInitF4
import Equiv.Corr.FragmentF5

/-!
# The vocabulary of F6's pointer-typed globals

Definitions shared by the F6 entry glue and its pointer-initialisation variant, which removes
(C)'s scope premise `NoPtrGlob6`.

* `GInit6 genv g v bs`: `MainEntryF4.GInit` with the initialiser run only from states whose global
  environment is `genv`. A pointer-typed initialiser `@h` reads `@h`'s address through `gread`, so
  its value exists only once `build_global_environment` has bound the globals. `GInit` asks for
  every state and so fails there. `ginit_ginit6`: `GInit → GInit6`.
* `OkF4G q g`: the body of `ModF4.ok` at `g`. `okF4G_of_modF4` is `h.ok`, so it holds by
  definition; when the F4 clause changes (the F5 disjunct), that lemma
  stops type-checking and `OkF4G`'s body is the one line to update. The body is that
  disjunction: F4's clause or F5's (`atomD5` at `memTyD5`).
* `OkF6 gl g`: F6's clause, an F5 atom (`atomD5`, which has `null` and `@g`) at an F6 memory type
  (`memTyD6`: `memTyD5` and `ptr` leaves; `FragX.memTyOk 6` after lowering).
* `ModF6 q m`: `ModF4`'s fields with `ok := OkF4G ∨ OkF6`, a separate premise so that F4 and F5
  stay untouched. `modF6_of_modF4`: `ModF4 → ModF6`.
* `iniOf6 genv g` (a chosen `GInit6` witness, like `GInitF4.iniOf`), `GenvBindsG q genv` (every
  global is bound to a pointer) and `GlobInitPtr6 q`: at every such `genv`, every global's
  initialiser meets `GInit6` at `iniOf6`.

**Definitions only.** Their instances and mutations (rule 6) are in `Whole/EntryF6Ptr.lean`,
where `ModF6` holds and `ModF4` does not.
-/

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory

set_option autoImplicit false

namespace Equiv.Whole.EntryF6Defs

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Global Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4
open Equiv.Corr (atomD2 atomD5)

/-- **The initialiser premise at a global environment**: `g`'s initialiser `e` denotes `v`,
without changing the state, from every state whose global environment is `genv`; `v` serialises at
`g_typ` to `bs`, of `g_typ`'s store size. `GInit` with its `∀ s` restricted to `s.2.2 = genv`. -/
def GInit6 (genv : global_env) (g : global dtyp) (v : dvalue)
    (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) : Prop :=
  ∃ e, g.g_exp = some e ∧ (∀ s : FusedS, s.2.2 = genv → TopRet (denote_exp (some g.g_typ) e) s s v) ∧
    Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes g.g_typ v none = .raise_ret bs ∧
    bs.length = SS g.g_typ

/-- `GInit` gives `GInit6` at every global environment. -/
theorem ginit_ginit6 {g : global dtyp} {v : dvalue}
    {bs : List Vellvm.Semantics.MemoryBytes.memory_byte} (h : GInit g v bs) (genv : global_env) :
    GInit6 genv g v bs := by
  obtain ⟨e, he, hr, hb, hl⟩ := h
  exact ⟨e, he, fun s _ => hr s, hb, hl⟩

mutual
/-- The memory types of F6 on `dtyp` (`FragmentX.memTyOk 6` after `typ_to_dtyp`): `memTyD5`'s, and
`ptr`, also inside arrays and structs. -/
def memTyD6 : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I sz) => Equiv.FragX.byteWidth sz
  | .DTYPE_Base .DTYPE_Pointer => true
  | .DTYPE_Base (.DTYPE_FP .FP_float) | .DTYPE_Base (.DTYPE_FP .FP_double) => true
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)) => n.toNat != 0 && Equiv.FragX.byteWidth sz
  | .DTYPE_Array false n t => n.toNat != 0 && memTyD6 t
  | .DTYPE_Struct false ts => !ts.isEmpty && memTyD6L ts
  | _ => false
/-- `memTyD6` on each type of a list. -/
def memTyD6L : List dtyp → Bool
  | [] => true
  | t :: ts => memTyD6 t && memTyD6L ts
end

/-- **`ModF4.ok`'s body at `g`** (tied to it by `okF4G_of_modF4`, which is `h.ok`). -/
def OkF4G (q : mcfg dtyp) (g : global dtyp) : Prop :=
  ((∀ e, g.g_exp = some e → atomD2 e = true) ∧ Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true) ∨
    ((∀ e, g.g_exp = some e → atomD5 (q.m_globals.map (·.g_ident)) e = true) ∧
      Equiv.Corr.memTyD5 g.g_typ = true)

theorem okF4G_of_modF4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (h : ModF4 q m) :
    ∀ g ∈ q.m_globals, OkF4G q g :=
  h.ok

/-- **F6's clause** for a global: an F5 atom over the module's global names `gl` (`null`, `@h`
with `h ∈ gl`, F4's and F5's literals) at an F6 memory type (`ptr` leaves allowed). -/
def OkF6 (gl : List global_id) (g : global dtyp) : Prop :=
  (∀ e, g.g_exp = some e → atomD5 gl e = true) ∧ memTyD6 g.g_typ = true

/-- **The F6 module premise**: `ModF4`'s fields, with each global's clause `OkF4G` or `OkF6` over
the module's global names. A separate predicate: `ModF4` (F4, F5) is unchanged. -/
structure ModF6 (q : mcfg dtyp) (m : LLVM2Lean.IR.Module) : Prop where
  globals : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList
  ok : ∀ g ∈ q.m_globals, OkF4G q g ∨ OkF6 (q.m_globals.map (·.g_ident)) g
  nodup : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
    q.m_globals.map (·.g_ident)).Nodup
  noKernel : m.kernels = []

theorem modF6_of_modF4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (h : ModF4 q m) : ModF6 q m :=
  ⟨h.globals, fun g hg => .inl (okF4G_of_modF4 h g hg), h.nodup, h.noKernel⟩

open Classical in
/-- The initialiser table at `genv`: a chosen `GInit6 genv` witness where one exists. -/
noncomputable def iniOf6 (genv : global_env) (g : global dtyp) :
    dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte :=
  if h : ∃ p : dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte, GInit6 genv g p.1 p.2 then
    Classical.choose h
  else (DVALUE_Base DVALUE_Poison, [])

/-- `iniOf6` is a witness wherever one exists. -/
theorem ginit6_iniOf6 {genv : global_env} {g : global dtyp} {v : dvalue}
    {bs : List Vellvm.Semantics.MemoryBytes.memory_byte} (h : GInit6 genv g v bs) :
    GInit6 genv g (iniOf6 genv g).1 (iniOf6 genv g).2 := by
  have hex : ∃ p : dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte, GInit6 genv g p.1 p.2 :=
    ⟨(v, bs), h⟩
  unfold iniOf6
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- `genv` binds every global of `q` to a pointer with one allocation id (as
`build_global_environment`'s allocation loop leaves it, before the initialisers run). -/
def GenvBindsG (q : mcfg dtyp) (genv : global_env) : Prop :=
  ∀ g ∈ q.m_globals, ∃ a aid, RM.find g.g_ident genv = some (DVALUE_Base (DVALUE_Pointer (a, some [aid])))

/-- **Every initialiser meets `GInit6` at `iniOf6`**, at every global environment binding the
globals. -/
def GlobInitPtr6 (q : mcfg dtyp) : Prop :=
  ∀ genv, GenvBindsG q genv → ∀ g ∈ q.m_globals, GInit6 genv g (iniOf6 genv g).1 (iniOf6 genv g).2

/-- `GlobInitPtr6` from `GInit` witnesses (the pointer-free case). -/
theorem globInitPtr6_of_ginit {q : mcfg dtyp}
    (h : ∀ g ∈ q.m_globals, ∃ p : dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte,
      GInit g p.1 p.2) : GlobInitPtr6 q := by
  intro genv _ g hg
  obtain ⟨p, hp⟩ := h g hg
  exact ginit6_iniOf6 (ginit_ginit6 hp genv)

end Equiv.Whole.EntryF6Defs
