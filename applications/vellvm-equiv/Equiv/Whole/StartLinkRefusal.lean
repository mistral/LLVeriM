import Equiv.Corr.FragmentF4
import Equiv.FragmentXMono
import Equiv.Corr.Literal
import LLVM2Lean

/-!
# The start link's refusal on F4 … F6 (`Start.refusal?`)

LLVM2Lean's public entry `IR.runProgram` and `llvm2lean-run` (`Interp.prepare`) link the module
with the start file first (`Start.link`, ../../llvm2lean/LLVM2Lean/IR/Sem/Libc/Start.lean:399-411),
which refuses a module when `Start.refusal? m = some why` (Start.lean:202-224). The unlinked
entry (`Whole/Defs.lean`, `startL`/`runL`) never calls it, so the start-link correspondence
(`Equiv/Whole/StartLink.lean`) needs `Start.refusal? m = none` as a lemma. This file
states and proves it for F4 … F6 programs (`InF6fr`, so with or without `freeze`) with a
counterpart (`CorrP`), under three Boolean premises:

| `refusal?` clause | Start.lean | discharged by |
|---|---|---|
| a global, declaration or definition named `__llvm2lean.…` | :203-205 | globals, declarations: `reservedGD` (`reservedFree`, `FragmentX`); definitions: `noReservedDefs` |
| `environ`/`__environ` defined in a module that calls `getenv` (`readsEnv`) | :206-208 | F4's `declOk` (no `getenv` declaration) and `DeclRel`: `readsEnv m = false` |
| a non-local definition of `__libc_single_threaded` | :209-211 | `noLibcSingleDef` (D-0058) |
| a declared C-library data symbol; `environ` and `__environ` both declared | :212-223 | `globalOk` and `GlobalRel`: every global has an initialiser, so none is `Global.declared` |

The premises are Booleans on the parsed program, so that a fragment clause can
discharge them from `InF4` … `InF6`.

**The witness for `noLibcSingleDef`** (D-0058): `libc_single_def.ll`
(F4's `global_rw.ll` with `@g` renamed
`@__libc_single_threaded`) is in F4 with `CorrP`, and the start link refuses it
(`witness_refusal`), while the `internal` control `libc_single_def_internal.ll` is accepted
(`control_refusal`). So the premise is not implied by F4 + `CorrP`.
-/

namespace Equiv.Whole.StartLinkRefusal

open Vellvm.Syntax.LLVMAst Equiv.Fragment Equiv.FragX

/-! ## The premises -/

/-- The bytes of `__llvm2lean.`, the start link's reserved prefix (`Start.refusal?`, Start.lean:203),
one `ascii` per UTF-8 byte. The same as `FragX.reservedPrefix`. -/
def resPrefix : List ascii := string.list_ascii_of_string (string% "__llvm2lean.")

/-- A name that starts with `__llvm2lean.` (an `Anon`/`Raw` one does not). The same as
`FragX.reservedName`. -/
def resName : raw_id → Bool
  | Name s => resPrefix.isPrefixOf (string.list_ascii_of_string s)
  | _ => false

/-- **No global and no declaration of `p` is named `__llvm2lean.…`**: the same Boolean as
`FragX.reservedFree`. -/
def reservedGD (p : Prog) : Bool :=
  ((decls p).map (·.dc_name) ++ (globals p).map (·.g_ident)).all fun n => !resName n

/-- **No definition of `p` is named `__llvm2lean.…`** (premise (e1) of the start link). -/
def noReservedDefs (p : Prog) : Bool :=
  (defNames p).all fun n => !resName n

/-- A global of `private` or `internal` linkage, on the parsed program (`Corr.gLocal` before
`typ_to_dtyp`). -/
def localG (g : global typ) : Bool :=
  match Vellvm.Utils.ListUtil.find_option ann_linkage g.g_annotations with
  | some .LINKAGE_Private | some .LINKAGE_Internal => true
  | _ => false

/-- **Every global of `p` named `__libc_single_threaded` is `private` or `internal`** (premise (e2)
of the start link; D-0058). -/
def noLibcSingleDef (p : Prog) : Bool :=
  (globals p).all fun g => g.g_ident != nm "__libc_single_threaded" || localG g

/-! ## The statement -/

/-- **`Start.refusal?` accepts an F4 … F6fr program's counterpart** under the three premises. Stated
over `InF6fr`, which contains F4, F5 and F6 with or without `freeze` (`InF4.inF5`, `InF5.inF6`,
`InF6.inF6fr`; `InF4fr.inF5fr`, `InF5fr.inF6fr`), so that one premise serves every caller. -/
def refusal_none_of_F6fr_stmt : Prop :=
  ∀ (p : Prog) (m : LLVM2Lean.IR.Module), InF6fr p → Equiv.Corr.CorrP p m →
    reservedGD p = true → noReservedDefs p = true → noLibcSingleDef p = true →
    LLVM2Lean.IR.Start.refusal? m = none

/-! ## The proof

One clause of `refusal?` at a time: the names (`GlobalRel`, `DeclRel`, `FuncRel` relate them;
`resName_of_startsWith` turns `String.startsWith` into the byte prefix `resName` checks);
`readsEnv` (`declOk` admits only `libNames`, none of which is an `.env` built-in); the
`__libc_single_threaded` definition (`noLibcSingleDef`, `gLocal_tfmap`, `CorrWith`'s
`localGlobals`); and the declared data symbols (`GlobalRel` gives every global an initialiser,
so none is `Global.declared`). -/

theorem las_ofString (s : String) :
    string.list_ascii_of_string (string.ofString s) =
      s.toUTF8.toList.map (fun b => ascii.ofNat b.toNat) := by
  unfold string.ofString
  generalize s.toUTF8.toList = l
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, string.list_ascii_of_string, List.map_cons, ih]

theorem utf8_prefix {s pat : String} (h : s.startsWith pat = true) :
    pat.toUTF8.toList <+: s.toUTF8.toList := by
  obtain ⟨t, ht⟩ := String.startsWith_string_iff.1 h
  have hs : s = pat ++ String.ofList t := String.ext (by simp [String.toList_append, ht])
  subst hs
  refine ⟨(String.ofList t).toUTF8.toList, ?_⟩
  simp only [String.toUTF8_eq_toByteArray, String.toByteArray_append, Equiv.Corr.ba_toList,
    ByteArray.data_append, Array.toList_append]

theorem resPrefix_eq : resPrefix = string.list_ascii_of_string (string.ofString "__llvm2lean.") := by
  unfold resPrefix; congr 1; decide +kernel

/-- A name the start link reads as its own (`String.startsWith "__llvm2lean."`) is `resName`. -/
theorem resName_of_startsWith {s : String} (h : s.startsWith "__llvm2lean." = true) :
    resName (Name (string.ofString s)) = true := by
  simp only [resName, resPrefix_eq, las_ofString]
  exact List.isPrefixOf_iff_prefix.2 ((utf8_prefix h).map _)

theorem gLocal_tfmap (f : typ → Vellvm.Syntax.DynamicTypes.dtyp) (g : global typ) :
    Equiv.Corr.gLocal (Vellvm.Syntax.Traversal.tfmap (T := global) f g) = localG g := by
  unfold Equiv.Corr.gLocal localG
  obtain ⟨_, _, _, _, _, _, anns⟩ := g
  show (match Vellvm.Utils.ListUtil.find_option ann_linkage (List.map _ anns) with
    | some .LINKAGE_Private | some .LINKAGE_Internal => true | _ => false) = _
  congr 1
  induction anns with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp_all [Vellvm.Utils.ListUtil.find_option, ann_linkage, Vellvm.Syntax.Traversal.tfmap]

theorem forall2_getElem?_right {α β} {R : α → β → Prop} : ∀ {as : List α} {bs : List β},
    Equiv.Corr.Forall2 R as bs → ∀ {i : Nat} {b : β}, bs[i]? = some b → ∃ a, as[i]? = some a ∧ R a b
  | _, _, .nil, _, _, hb => by simp at hb
  | _, _, .cons hr _, 0, _, hb => by simp at hb; subst hb; exact ⟨_, rfl, hr⟩
  | _, _, .cons _ hrs, i + 1, _, hb => by simpa using forall2_getElem?_right hrs (i := i) (by simpa using hb)

/-- The library names F4 … F6 may declare (`libDecls`), as strings. -/
def libNames : List String :=
  ["malloc", "free", "puts", "putchar", "llvm.memcpy.p0.p0.i64", "llvm.memcpy.p0.p0.i32",
   "llvm.memmove.p0.p0.i64", "llvm.memmove.p0.p0.i32", "llvm.memset.p0.i64", "llvm.memset.p0.i32"]

theorem libDecls_names : libDecls.map (·.1) = libNames.map nm := rfl

theorem mem_libNames {s : String} (h : nm s ∈ libDecls.map (·.1)) : s ∈ libNames := by
  rw [libDecls_names, List.mem_map] at h
  obtain ⟨t, ht, he⟩ := h
  simp only [nm, raw_id.Name.injEq] at he
  exact Equiv.Corr.ofString_inj he ▸ ht

/-- `Fn.ofName?` gives no `.env` built-in for a library name of F4 … F6. -/
theorem ofName_not_env : ∀ s ∈ libNames,
    ((LLVM2Lean.IR.Libc.Fn.ofName? s).any fun | .env _ => true | _ => false) = false := by
  decide +kernel

theorem builtin_not_env (dc : LLVM2Lean.IR.Decl) (h : dc.name ∈ libNames) :
    (dc.builtin?.any fun | .env _ => true | _ => false) = false := by
  have := ofName_not_env _ h
  unfold LLVM2Lean.IR.Decl.builtin?
  revert this
  cases LLVM2Lean.IR.Libc.Fn.ofName? dc.name with
  | none => simp
  | some f => intro hf; simp only [Option.filter]; split <;> simp_all

theorem builtin_ne_env (dc : LLVM2Lean.IR.Decl) (h : dc.name ∈ libNames) (op) :
    dc.builtin? ≠ some (.env op) := by
  intro hb
  have := builtin_not_env dc h
  rw [hb] at this
  simp at this

open Equiv.Corr in
/-- **`Start.refusal?` accepts the counterpart of an F4 … F6fr program** under the three premises
(`refusal_none_of_F6fr_stmt`). -/
theorem refusal_none_of_F6fr : refusal_none_of_F6fr_stmt := by
  intro p m hp hc hGD hDefs hSingle
  obtain ⟨ws, hw⟩ := hc.1
  have hLG : m.localGlobals = localGlobalIds (lower p).m_globals := hw.2.2.2.1
  -- the premises, pointwise
  simp only [reservedGD, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true,
    Function.comp_def, Bool.not_eq_true'] at hGD
  simp only [noReservedDefs, List.all_eq_true, Bool.not_eq_true'] at hDefs
  simp only [noLibcSingleDef, List.all_eq_true] at hSingle
  have hdOk : ∀ d ∈ decls p, declOk p d = true := by
    intro d hd
    have h := hp
    unfold InF6fr f6fr? fxfr? at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.1.1.1 _ (LowerF4.mem_decls hd)
    simpa [tleX, tleOk] using this
  -- a global of `m` and its source global
  have hglob : ∀ gl ∈ m.globals.toList, ∃ g ∈ globals p,
      GlobalRel m (Vellvm.Syntax.Traversal.tfmap (T := global)
        (Vellvm.Syntax.TypToDtyp.typ_to_dtyp ((Vellvm.Syntax.ModuleRefs.resolve_module_refs p).flatMap
          Vellvm.Syntax.CFG.type_defs_of)) g) gl := by
    intro gl hgl
    obtain ⟨g', hg', hr⟩ := hw.globals.exists_left hgl
    rw [LowerF4.lower_globals', List.mem_map] at hg'
    obtain ⟨g, hg, rfl⟩ := hg'
    exact ⟨g, hg, hr⟩
  have hdecl : ∀ gl ∈ m.globals.toList, LLVM2Lean.IR.Start.Global.declared gl = false := by
    intro gl hgl
    obtain ⟨g, -, hr⟩ := hglob gl hgl
    obtain ⟨e, c, -, hc, -⟩ := hr.2.2.2.2.2.1
    simp [LLVM2Lean.IR.Start.Global.declared, hc]
  -- a declaration of `m` and its source declaration
  have hdc : ∀ dc ∈ m.decls.toList, ∃ d ∈ decls p, d.dc_name = Name (string.ofString dc.name) := by
    intro dc hdc
    obtain ⟨vd, hvd, hr⟩ := hw.decls.exists_left hdc
    have hvd' := (List.mem_filter.1 hvd).1
    rw [LowerF4.lower_decls', List.mem_map] at hvd'
    obtain ⟨d, hd, rfl⟩ := hvd'
    exact ⟨d, hd, hr.1⟩
  -- clause 1: the reserved prefix
  have h1 : ∀ s : String, s.startsWith "__llvm2lean." = true → resName (Name (string.ofString s)) = true :=
    fun s h => resName_of_startsWith h
  have hc1 : (m.globals.any fun x => x.name.startsWith "__llvm2lean.") = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro gl hgl hs
    obtain ⟨g, hg, hr⟩ := hglob gl hgl
    have := hGD.2 g hg
    rw [show g.g_ident = Name (string.ofString gl.name) from hr.1, h1 _ hs] at this
    exact Bool.noConfusion this
  have hc2 : (m.decls.any fun x => x.name.startsWith "__llvm2lean.") = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro dc hdc' hs
    obtain ⟨d, hd, hn⟩ := hdc dc hdc'
    have := hGD.1 d hd
    rw [hn, h1 _ hs] at this
    exact Bool.noConfusion this
  have hc3 : (m.funcs.any fun x => x.name.startsWith "__llvm2lean.") = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro fn hfn hs
    obtain ⟨d, w, hd, hr⟩ := (forall3_mem hw.funcs).2 fn hfn
    have hn : d.df_prototype.dc_name ∈ defNames p := by
      rw [← Lower.defNamesD_lower]; exact List.mem_map_of_mem hd
    have := hDefs _ hn
    rw [hr.name, h1 _ hs] at this
    exact Bool.noConfusion this
  -- clause 2: `readsEnv`
  have hc4 : LLVM2Lean.IR.Start.readsEnv m = false := by
    unfold LLVM2Lean.IR.Start.readsEnv
    rw [← Array.any_toList, List.any_eq_false]
    intro dc hdc' he
    obtain ⟨d, hd, hn⟩ := hdc dc hdc'
    have hok := hdOk d hd
    simp only [declOk, Bool.and_eq_true] at hok
    have hf := hok.1.1.1.1.1
    split at hf
    · rename_i x ft hx
      have hm : d.dc_name ∈ libDecls.map (·.1) :=
        List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩
      rw [hn] at hm
      have hne := builtin_ne_env dc (mem_libNames hm)
      revert he
      cases hb : dc.builtin? with
      | none => simp
      | some f => cases f <;> simp_all
    · exact Bool.noConfusion hf
  -- clause 3: `__libc_single_threaded`
  have hc5 : (m.globals.toList.zipIdx.any fun x => match x with
      | (g, i) => !LLVM2Lean.IR.Start.Global.declared g && g.name == LLVM2Lean.IR.Start.singleThreadedName &&
          !m.localGlobals.contains i) = false := by
    rw [List.any_eq_false]
    rintro ⟨gl, i⟩ hx hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hs
    obtain ⟨⟨-, hname⟩, hloc⟩ := hs
    have hgi := List.mk_mem_zipIdx_iff_getElem?.1 hx
    obtain ⟨g', hg', hr⟩ := forall2_getElem?_right hw.globals hgi
    rw [LowerF4.lower_globals', List.getElem?_map] at hg'
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hg'
    have hgmem : g ∈ globals p := List.mem_of_getElem? hg
    have hid : g.g_ident = nm "__libc_single_threaded" := by
      rw [show g.g_ident = Name (string.ofString gl.name) from hr.1, hname]; rfl
    have hl := hSingle g hgmem
    rw [hid] at hl
    simp only [bne_self_eq_false, Bool.false_or] at hl
    have hmem : i ∈ m.localGlobals := by
      rw [hLG, localGlobalIds, LowerF4.lower_globals']
      refine List.mem_map.2 ⟨(Vellvm.Syntax.Traversal.tfmap (T := global)
        (Vellvm.Syntax.TypToDtyp.typ_to_dtyp ((Vellvm.Syntax.ModuleRefs.resolve_module_refs p).flatMap
          Vellvm.Syntax.CFG.type_defs_of)) g, i), List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
      · exact List.mk_mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, hg]; rfl)
      · simpa [gLocal_tfmap] using hl
    rw [List.contains_iff_mem.2 hmem] at hloc
    exact Bool.noConfusion hloc
  -- clauses 4 and 5: no global is declared
  have hc7 : (m.globals.any fun g => LLVM2Lean.IR.Start.Global.declared g && g.name == "environ") = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro gl hgl
    simp [hdecl gl hgl]
  unfold LLVM2Lean.IR.Start.refusal?
  simp only [hc1, hc2, hc3, hc4, hc5, hc7, Bool.or_false, Bool.false_and, Bool.false_eq_true,
    ite_false]
  split
  · rename_i g hg
    have hgl := List.mem_of_find?_eq_some hg
    have := List.find?_some hg
    rw [hdecl g hgl] at this
    exact Bool.noConfusion this
  · rfl

/-! ## The witness (D-0058) -/

/-- The witness, Vellvm's parse. -/
def witnessP : Prog := vellvm_ast% "docs/hypotheses/startlink-refusal/libc_single_def.v.ast"
/-- The witness, LLVM2Lean's module. -/
def witnessM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/startlink-refusal/libc_single_def.ll"
/-- The control (`internal`), Vellvm's parse. -/
def controlP : Prog := vellvm_ast% "docs/hypotheses/startlink-refusal/libc_single_def_internal.v.ast"
/-- The control, LLVM2Lean's module. -/
def controlM : LLVM2Lean.IR.Module :=
  ll_file% "docs/hypotheses/startlink-refusal/libc_single_def_internal.ll"

/-- The start link's message for the witness (Start.lean:211). -/
def singleMsg : String := "a definition of __libc_single_threaded, the C library's object"

set_option maxRecDepth 100000

theorem witness_inF4 : InF4 witnessP := by decide +kernel
-- The witness has a counterpart: `corrP?` (which decides `CorrP`, `corrP?_sound`) accepts it.
#guard (Equiv.Corr.corrP? witnessP witnessM).toBool
theorem witness_reservedGD : reservedGD witnessP = true := by decide +kernel
theorem witness_noReservedDefs : noReservedDefs witnessP = true := by decide +kernel
/-- The witness fails only (e2). -/
theorem witness_noLibcSingleDef : noLibcSingleDef witnessP = false := by decide +kernel
/-- **The start link refuses the witness** (Start.lean:209-211). -/
theorem witness_refusal : LLVM2Lean.IR.Start.refusal? witnessM = some singleMsg := by decide +kernel

theorem control_inF4 : InF4 controlP := by decide +kernel
#guard (Equiv.Corr.corrP? controlP controlM).toBool
theorem control_noLibcSingleDef : noLibcSingleDef controlP = true := by decide +kernel
/-- The start link accepts the `internal` control. -/
theorem control_refusal : LLVM2Lean.IR.Start.refusal? controlM = none := by decide +kernel

end Equiv.Whole.StartLinkRefusal
