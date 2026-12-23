import LLVM2Lean.IR.Own.BuiltinErrno
import LLVM2Lean.IR.Own.PtrLoad
import LLVM2Lean.IR.Own.GepSigned

/-!
# `<ctype.h>`'s built-ins, called, over owned memory

The C locale's class tests, case maps and table cells (`Libc.execCtype`, `IR/Sem/Libc/Ctype.lean`)
as a specification states them. None of them accesses memory, so each contract owns nothing
(`emp`), and any owned memory passes the call (the frame rule).

**The class tests** (`ltripleL_call_ctypeIs`: `isalpha` … `isxdigit`, `isblank`): on an argument
of the domain (`Libc.ctypeDom`: `[-1, 255]`, or `[-128, 255]` under the target fact
`ctype-signed-char`), the call returns an `int` that is nonzero exactly when the argument is in
the class (`ctypeIn`: EOF in none, another value in the classes of its `unsigned char` value).
Which nonzero value is the environment's choice (`Libc.truthVal`), so the call advances the
oracle's counters (`MemTicksOnly`). The bit test of the class table that the semantics computes is
the class itself (`classBits_land_bit`, by evaluation over the 256 values and the 12 classes).

**The case maps** (`ltripleL_call_ctypeMap`, `toupper` and `tolower`): on an argument of the
domain, the case map's table entry, the state unchanged. On an `unsigned char` value the entry is
the C locale's map (`upper_entry_of_uchar`, `lower_entry_of_uchar`); on EOF, EOF.

**The cells** (`ltripleL_call_ctypeLoc`: `__ctype_b_loc`, `__ctype_tolower_loc`,
`__ctype_toupper_loc`): from a state whose address table holds the cell's address, the call
returns it, the state unchanged. What the cell and its table hold is the start link's: the cell's
initialiser points to entry `0` of the table (`ctypeCell_init`), and the table holds entry `i` of
the domain at position `i - low` (`ctypeTable_init`).

**The class table's read** (`ltripleL_loadInt_clsTable`): with the table owned as its entries
(`clsEntries`), the `i16` load at entry `c`'s position answers `c`'s entry, and glibc's inline mask
of that entry with a class's bit is `ctypeIn` (`clsEntry_test`).

**The table and its cell after `initModule`**: in a well-formed module (a linked one is,
`link_wf_ok`), the class table is owned in full as its entries (`st_initModule_clsTable`: its
initialiser, an array of `i16` constants, evaluates without the state), and a table's cell holds
the pointer to the table's entry `0` (`ctypeZero`), owned in full (`st_initModule_ctypeCell`: its
`getelementptr` initialiser reads the table's address and block, `st_initModule_global_of`).

**glibc's inline class test, step by step** (`(*__ctype_b_loc())[c] & mask`): the call gives the
cell's address (`ltripleL_call_ctypeLoc`), the load of the cell its pointer
(`ltripleL_loadPtr_ctypeCell`), the signed `getelementptr` by `c` lands on entry `c`
(`ptrAddZ_ctypeZero`), its `i16` load answers `c`'s entry (`ltripleL_loadInt_ctypeEntry`), and the
masked entry, widened to `int`, is nonzero exactly when `ctypeIn` (`clsMask_ne_zero`). A client
proved so is `isal` in `Tests/IR/Own/BuiltinCtype.lean`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## The C locale's classes and case maps -/

/-- **Whether the `int` argument `i` of a class test is in class `c`**: EOF (`-1`) is in no class;
another value of the domain is in the classes of its `unsigned char` value `i % 256` (glibc's
`i + 256` for a negative `signed char`, under the target fact). -/
def ctypeIn (c : Libc.CClass) (i : Int) : Bool := i != -1 && c.holds (i % 256).toNat

/-- **The class table's bit test is the class**, on every `unsigned char` value: the entry of `n`
(`Libc.classBits`) has class `c`'s bit exactly when `n` is in `c` (by evaluation). -/
theorem classBits_land_bit (c : Libc.CClass) :
    ∀ n, n < 256 → (Libc.classBits n &&& c.bit != 0) = c.holds n := by
  cases c <;> decide +kernel

/-- An argument of the domain lies in `[-128, 255]`, under either extent. -/
theorem ctypeDom_bounds {cfg : SemCfg} {i : Int} (h : Libc.ctypeDom cfg i = true) :
    -128 ≤ i ∧ i ≤ 255 := by
  have hl : -128 ≤ Libc.ctypeLow cfg.ctypeSignedChar := by
    unfold Libc.ctypeLow; split <;> omega
  simp only [Libc.ctypeDom, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- **The bit test of the class table's entry is `ctypeIn`**, on `[-128, 255]`. -/
theorem cls_entry_test (c : Libc.CClass) {i : Int} (h0 : -128 ≤ i) (h1 : i ≤ 255) :
    ((Libc.CtypeTab.cls.entry i).toNat &&& c.bit != 0) = ctypeIn c i := by
  unfold Libc.CtypeTab.entry ctypeIn
  by_cases hi : i = -1
  · subst hi; simp
  · have hlt : (i % 256).toNat < 256 := by omega
    simp only [hi, ↓reduceIte, Int.toNat_natCast, classBits_land_bit c _ hlt]
    simp [hi]

/-- On an `unsigned char` value, `ctypeIn` is the C locale's class. -/
theorem ctypeIn_of_uchar (c : Libc.CClass) {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ 255) :
    ctypeIn c i = c.holds i.toNat := by
  have hne : i ≠ -1 := by omega
  simp [ctypeIn, hne, Int.emod_eq_of_lt h0 (by omega : i < 256)]

/-- EOF is in no class. -/
theorem ctypeIn_eof (c : Libc.CClass) : ctypeIn c (-1) = false := rfl

/-- **`toupper` on an `unsigned char` value** is the C locale's upper-case map. -/
theorem upper_entry_of_uchar {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ 255) :
    Libc.CtypeTab.upper.entry i = (Libc.toUpperC i.toNat : Int) := by
  have hne : i ≠ -1 := by omega
  simp [Libc.CtypeTab.entry, hne, Int.emod_eq_of_lt h0 (by omega : i < 256)]

/-- **`tolower` on an `unsigned char` value** is the C locale's lower-case map. -/
theorem lower_entry_of_uchar {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ 255) :
    Libc.CtypeTab.lower.entry i = (Libc.toLowerC i.toNat : Int) := by
  have hne : i ≠ -1 := by omega
  simp [Libc.CtypeTab.entry, hne, Int.emod_eq_of_lt h0 (by omega : i < 256)]

/-- `toupper` of EOF is EOF. -/
theorem upper_entry_eof : Libc.CtypeTab.upper.entry (-1) = -1 := rfl

/-- `tolower` of EOF is EOF. -/
theorem lower_entry_eof : Libc.CtypeTab.lower.entry (-1) = -1 := rfl

/-! ## The tables and their cells -/

/-- **Table `t`'s cell points to its entry `0`**: its initialiser is the table's global `g`
advanced, in bounds, by `-low` entries of the table's width: 1 by default, 128 under the target
fact. -/
theorem ctypeCell_init (sc : Bool) (t : Libc.CtypeTab) (g : GlobalId) :
    (Libc.CtypeTab.cell sc t g).init = some (.gep { inbounds := true } (.int t.width) (.global g)
      [.int 64 (BitVec.ofNat 64 (if sc then 128 else 1))]) := by
  cases sc <;> rfl

/-- **Table `t` holds entry `i` of the domain at position `i - low`**: its initialiser is an array
of `Libc.ctypeSize sc` integers of the table's width, the one at `i - low` being `t.entry i`. -/
theorem ctypeTable_init (sc : Bool) (t : Libc.CtypeTab) :
    ∃ es, (Libc.CtypeTab.table sc t).init = some (.arr (.int t.width) es) ∧
      es.length = Libc.ctypeSize sc ∧
      ∀ i : Int, Libc.ctypeLow sc ≤ i → i ≤ 255 →
        es[(i - Libc.ctypeLow sc).toNat]? =
          some (.int t.width (BitVec.ofInt t.width (t.entry i))) := by
  refine ⟨_, rfl, by simp, fun i h0 h1 => ?_⟩
  have hlt : (i - Libc.ctypeLow sc).toNat < Libc.ctypeSize sc := by
    unfold Libc.ctypeSize; omega
  simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some]
  rw [Int.toNat_of_nonneg (by omega), show Libc.ctypeLow sc + (i - Libc.ctypeLow sc) = i by omega]

/-- **The class table's entries**, in order from `low`, as its initialiser holds them
(`ctypeTable_init`), as an array of `i16`. -/
def clsEntries (sc : Bool) : List (BitVec 16) :=
  (List.range (Libc.ctypeSize sc)).map fun (k : Nat) =>
    BitVec.ofInt 16 (Libc.CtypeTab.cls.entry (Libc.ctypeLow sc + (k : Int)))

/-- `clsEntries` holds entry `i` of the domain at position `i - low`, as the table's initialiser
does (`ctypeTable_init`). -/
theorem clsEntries_getElem? (sc : Bool) {i : Int} (h0 : Libc.ctypeLow sc ≤ i) (h1 : i ≤ 255) :
    (clsEntries sc)[(i - Libc.ctypeLow sc).toNat]? =
      some (BitVec.ofInt 16 (Libc.CtypeTab.cls.entry i)) := by
  have hlt : (i - Libc.ctypeLow sc).toNat < Libc.ctypeSize sc := by
    unfold Libc.ctypeSize; omega
  simp only [clsEntries, List.getElem?_map, List.getElem?_range hlt, Option.map_some]
  rw [Int.toNat_of_nonneg (by omega), show Libc.ctypeLow sc + (i - Libc.ctypeLow sc) = i by omega]

/-- Every entry of the class table fits in 16 bits (by evaluation). -/
theorem classBits_lt : ∀ n, n < 256 → Libc.classBits n < 65536 := by decide +kernel

/-- An entry of the class table, as an `i16`, keeps its value. -/
theorem clsEntry_toNat (i : Int) :
    (BitVec.ofInt 16 (Libc.CtypeTab.cls.entry i)).toNat = (Libc.CtypeTab.cls.entry i).toNat := by
  have hb : 0 ≤ Libc.CtypeTab.cls.entry i ∧ Libc.CtypeTab.cls.entry i < 65536 := by
    unfold Libc.CtypeTab.entry
    by_cases hi : i = -1
    · simp [hi]
    · have := classBits_lt _ (show (i % 256).toNat < 256 by omega)
      simp only [hi, ↓reduceIte]; omega
  rw [BitVec.toNat_ofInt]
  have h2 : (((2 ^ 16 : Nat)) : Int) = 65536 := rfl
  rw [h2, Int.emod_eq_of_lt hb.1 hb.2]

/-- **glibc's inline class test on the loaded entry is `ctypeIn`**: the `i16` entry of `i`, masked
with class `c`'s bit, is nonzero exactly when `i` is in `c`. -/
theorem clsEntry_test (c : Libc.CClass) {i : Int} (h0 : -128 ≤ i) (h1 : i ≤ 255) :
    ((BitVec.ofInt 16 (Libc.CtypeTab.cls.entry i)).toNat &&& c.bit != 0) = ctypeIn c i := by
  rw [clsEntry_toNat]; exact cls_entry_test c h0 h1

/-- **The class table's entry of `c`, read** (glibc's inline class test reads
`(*__ctype_b_loc())[c]`): with the table at `tbl` owned as its entries (`clsEntries`) at any
permission, the `i16` load at entry `c`'s position, `c - low` entries into the table, answers
`c`'s entry; the table, the frame `F` and `Φ` are kept; no error. The address is the one the cell
points to (`ctypeCell_init`: entry `0`, `-low` entries in) advanced by `c` entries. -/
theorem ltripleL_loadInt_clsTable {tbl : Ptr} {π : Perm} {sc : Bool} {c : Int} {a : Nat}
    (h0 : Libc.ctypeLow sc ≤ c) (h1 : c ≤ 255)
    (hnw : tbl.off.toNat + Libc.ctypeSize sc * 2 < 2 ^ 64) (Φ : St → Prop)
    (hG : ∀ s, Φ s →
      AccessOK (globOf s.mem) (tbl.add ((c - Libc.ctypeLow sc).toNat * 2)) 2 a .read)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (loadInt 16 (.val (tbl.add ((c - Libc.ctypeLow sc).toNat * 2))) a)
      (fun _ s _ r => Φ s ∧ (ownInts 16 tbl π (clsEntries sc) ∗ F) r)
      (fun v _ s _ r => v = .int 16 (.val (BitVec.ofInt 16 (Libc.CtypeTab.cls.entry c))) ∧
        Φ s ∧ (ownInts 16 tbl π (clsEntries sc) ∗ F) r) QE D := by
  have hlen : (clsEntries sc).length = Libc.ctypeSize sc := by simp [clsEntries]
  have hi : (c - Libc.ctypeLow sc).toNat < (clsEntries sc).length := by
    rw [hlen]; unfold Libc.ctypeSize; omega
  have he := clsEntries_getElem? sc h0 h1
  rw [List.getElem?_eq_getElem hi, Option.some_inj] at he
  refine (ltripleL_loadInt_ownInts (w := 16) (π := π) (a := a) (by decide) hi
    (by rw [hlen]; exact hnw) Φ hG F QE D).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨by rw [hv, he], hr⟩) (fun _ _ _ _ h => h)

/-! ## The built-ins, called -/

/-- `Libc.sint` of a defined `i32`'s value: its signed value. -/
theorem sint_toNat (x : BitVec 32) : Libc.sint x.toNat = x.toInt := by
  simp [Libc.sint]

/-- **A class test's result is nonzero exactly when the test holds**, whatever the environment's
answer `k` (`Libc.truthVal`). -/
theorem truthVal_ne_zero_iff (b : Bool) (k : Nat) :
    ∃ y : BitVec 32, Libc.truthVal b k = .int 32 (.val y) ∧ (y ≠ 0 ↔ b = true) := by
  refine ⟨_, rfl, ?_⟩
  cases b
  · simp
  · simp only [↓reduceIte, iff_true]
    intro h
    have h2 : (BitVec.ofNat 32 (k % (2 ^ 32 - 1) + 1)).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_ofNat] at h2
    simp only [Nat.reducePow, Nat.reduceSub] at h2
    omega

section
variable {w : Who}

/-- **The argument check of a built-in of one `int` parameter passes** a defined `int` at a
parameter of `intParamOK` attributes, unchanged. -/
theorem run_checkArgs_int32 {dc : Decl} (hp : intParamOK (paramAt dc.paramAttrs 0) = true)
    (x : BitVec 32) (o : Orc) (s : St) :
    (checkArgs "library call argument" Libc.builtinChecks dc.paramAttrs [.int 32 (.val x)] :
      M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s) := by
  refine run_checkArgs_of _ _ _ _ o s fun y hy => ?_
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl
  exact run_checkAttrs_intParam hp _ o s

/-- **A class test, called** (`isalpha` … `isxdigit`, `isblank`), total: for a declaration of the
module that is the built-in class test of `c` (`hd`, `hf`), whose static checks pass at the call
site (`callOK`, the integer parameter's `intParamOK`; both decided on the literal module), on an
`int` argument `x` of the domain (`Libc.ctypeDom`, C17 7.4p1), the call returns an `int` that is
nonzero exactly when `x` is in the class (`ctypeIn`), and changes nothing but the oracle's counters
(`MemTicksOnly`, the memory kept): which nonzero value is the environment's choice (C17 7.4.1 fixes
only "nonzero"). No UB, no divergence. It owns nothing; any owned memory passes the call. -/
theorem ltripleL_call_ctypeIs {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {c : Libc.CClass} (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.ctype (.is c)))
    {site : FnAttrs} (hok : callOK (.ctype (.is c)) dc site = true)
    (hp : intParamOK (paramAt dc.paramAttrs 0) = true) (x : BitVec 32)
    (hx : Libc.ctypeDom cfg x.toInt = true) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.int 32 (.val x)], tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ emp r)
      (fun v _ s _ r => ((∃ y : BitVec 32, v = .ret (.int 32 (.val y)) ∧
          (y ≠ 0 ↔ ctypeIn c x.toInt = true)) ∧ MemTicksOnly s₀ s ∧ s.mem = s₀.mem) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  obtain ⟨h0, h1⟩ := ctypeDom_bounds hx
  refine (ltripleL_call_builtin_of hd hf rfl hok rfl rfl rfl (fun _ => True) emp emp
    (fun w => ∃ y : BitVec 32, w = .int 32 (.val y) ∧ (y ≠ 0 ↔ ctypeIn c x.toInt = true))
    (fun t s => MemTicksOnly t s ∧ s.mem = t.mem)
    (fun _ _ h => ⟨MemTicksOnly.pop _ h.1, h.2⟩) rfl (fun o s _ => run_checkArgs_int32 hp x o s)
    ?_ s₀).conseq (fun _ _ _ _ ⟨hs, hr⟩ => ⟨⟨hs, trivial⟩, hr⟩)
    (fun _ _ _ _ _ ⟨⟨⟨_, hv, y, hw, hy⟩, hK⟩, hr⟩ => ⟨⟨⟨y, by rw [hv, hw], hy⟩, hK⟩, hr⟩)
    (fun _ _ _ _ h => h)
  · intro s₁ _
    let t := pushEnv (envOf d dc [.int 32 (.val x)] tys site) s₁
    simp only [Libc.exec, Libc.execCtype]
    refine ltripleL_bind_run (fun o => run_natArg32 x o t) ?_
    simp only [sint_toNat, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine LTriple.bind ((ltripleL_chooseEnv_mem t emp _ _).pre fun _ s _ _ ⟨hs, hr⟩ =>
      ⟨⟨by rw [hs]; exact MemTicksOnly.refl _, by rw [hs]⟩, hr⟩) fun k => ?_
    refine LTriple.ret fun _ s _ _ ⟨hK, hr⟩ => ⟨⟨⟨_, rfl, ?_⟩, hK⟩, hr⟩
    obtain ⟨y, hy, hiff⟩ := truthVal_ne_zero_iff
      ((Libc.CtypeTab.cls.entry x.toInt).toNat &&& c.bit != 0) k
    exact ⟨y, hy, by rw [hiff, cls_entry_test c h0 h1]⟩

/-- **`toupper` or `tolower`, called**, total: for a declaration of the module that is the built-in
case map `op` of table `t` (`toupper` and the upper-case table, or `tolower` and the lower-case
one), whose static checks pass at the call site, on an `int` argument `x` of the domain
(`Libc.ctypeDom`, C17 7.4p1), the call returns the table's entry of `x` (`Libc.CtypeTab.entry`: on
an `unsigned char` value the C locale's map, `upper_entry_of_uchar`; EOF on EOF) and the state is
`s₀` again. No UB, no divergence. It owns nothing; any owned memory passes the call. -/
theorem ltripleL_call_ctypeMap {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {op : Libc.CtypeFn} {t : Libc.CtypeTab}
    (hop : (op = .toupper ∧ t = .upper) ∨ (op = .tolower ∧ t = .lower))
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.ctype op))
    {site : FnAttrs} (hok : callOK (.ctype op) dc site = true)
    (hp : intParamOK (paramAt dc.paramAttrs 0) = true) (x : BitVec 32)
    (hx : Libc.ctypeDom cfg x.toInt = true) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.int 32 (.val x)], tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ emp r)
      (fun v _ s _ r => (v = .ret (Libc.intVal (t.entry x.toInt)) ∧ s = s₀) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleL_call_builtin_of hd hf rfl hok ?_ ?_ ?_ (fun _ => True) emp emp
    (fun w => w = Libc.intVal (t.entry x.toInt)) (fun t s => MemOnly t s ∧ s.mem = t.mem)
    (fun _ _ h => ⟨MemOnly.pop _ h.1, h.2⟩) rfl (fun o s _ => run_checkArgs_int32 hp x o s)
    ?_ s₀).conseq
    (fun _ _ _ _ ⟨hs, hr⟩ => ⟨⟨hs, trivial⟩, hr⟩)
    (fun _ _ _ _ _ ⟨⟨⟨_, hv, hw⟩, hM, hm⟩, hr⟩ => ⟨⟨by rw [hv, hw], hM.eq hm⟩, hr⟩)
    (fun _ _ _ _ h => h)
  -- The effects' side conditions, decided for each case map.
  iterate 3 (rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)
  · intro s₁ _
    let t' := pushEnv (envOf d dc [.int 32 (.val x)] tys site) s₁
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Libc.exec, Libc.execCtype]
      refine ltripleL_bind_run (fun o => run_natArg32 x o t') ?_
      simp only [sint_toNat, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact LTriple.ret fun _ s _ _ ⟨hs, hr⟩ =>
        ⟨⟨⟨_, rfl, rfl⟩, by rw [hs]; exact MemOnly.refl _, by rw [hs]⟩, hr⟩

/-- **A table's cell, called** (`__ctype_b_loc`, `__ctype_tolower_loc`, `__ctype_toupper_loc`),
total: for a declaration of the module that is the built-in `__ctype_*_loc` of table `t` (`hd`,
`hf`), whose static checks pass at the call site (`callOK`, decided on the literal module), in a
module whose global `g` is the table's cell (`Libc.ctypeCell?`: the start link added it), from a
caller state `s₀` whose address table places `g` at `p`, the call returns `p` and the state is `s₀`
again: the built-in reads the address table, not memory (the libraries' `const` declarations). It
owns nothing; any owned memory passes the call. -/
theorem ltripleL_call_ctypeLoc {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {t : Libc.CtypeTab} (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.ctype (.loc t)))
    {site : FnAttrs} (hok : callOK (.ctype (.loc t)) dc site = true) {g : GlobalId}
    (hg : Libc.ctypeCell? m t = some g) (p : Ptr) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ s.addrs.globals[g]? = some p) ∧ emp r)
      (fun v _ s _ r => (v = .ret (.ptr (.val p)) ∧ s = s₀) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleL_call_builtin_of hd hf rfl hok rfl rfl rfl
    (fun s => s.addrs.globals[g]? = some p) emp emp
    (fun v => v = .ptr (.val p)) (fun t s => MemOnly t s ∧ s.mem = t.mem)
    (fun _ _ h => ⟨MemOnly.pop _ h.1, h.2⟩) rfl
    (fun o s _ => run_checkArgs_of _ _ _ _ o s fun _ hx => by simp at hx) ?_ s₀).conseq
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨⟨_, hv, hw⟩, hM, hm⟩, hr⟩ => ⟨⟨by rw [hv, hw], hM.eq hm⟩, hr⟩)
    (fun _ _ _ _ h => h)
  intro s₁ hG
  simp only [Libc.exec, Libc.execCtype, hg]
  refine ltripleL_of_run (fun s => s = pushEnv (envOf d dc [] tys site) s₁)
    (fun (v : Libc.Res) s => (∃ w : Val, v = .ret w ∧ w = .ptr (.val p)) ∧
      (MemOnly (pushEnv (envOf d dc [] tys site) s₁) s ∧
        s.mem = (pushEnv (envOf d dc [] tys site) s₁).mem))
    (fun o s hs => ⟨_, s, ?_, rfl, ⟨_, rfl, rfl⟩, hs ▸ MemOnly.refl _, by rw [hs]⟩) emp _ _
  subst hs
  have he : (pushEnv (envOf d dc [] tys site) s₁).addrs.globals[g]? = some p := hG
  simp only [getAddrs, bind_assoc, pure_bind]
  rw [FVM.SemM.run_bind, run_get]
  simp only [T.ret_bind, he]
  rfl

end

/-! ## The class table and its cell after `initModule` -/

section
variable {w : Who}
open LLVM2Lean.IR.Sound

/-- A list of `iw` integer constants evaluates to their values, the state unchanged. -/
theorem evalList_ints {wd : Nat} (xs : List (BitVec wd)) :
    (Const.evalList (xs.map (Const.int wd)) : M (List Val)) =
      pure (xs.map fun x => .int wd (.val x)) := by
  induction xs with
  | nil => simp [Const.evalList]
  | cons x xs ih => simp [Const.evalList, ih]

/-- **The class table's initialiser** is the array of its entries (`clsEntries`), as `i16`
constants. -/
theorem clsTable_init (sc : Bool) :
    (Libc.CtypeTab.table sc .cls).init =
      some (.arr (.int 16) ((clsEntries sc).map (Const.int 16))) := by
  simp only [Libc.CtypeTab.table, clsEntries, List.map_map]
  rfl

/-- The class table's initialiser evaluates to its entries, without reading the state. -/
theorem clsTable_eval (sc : Bool) :
    (Const.eval (.arr (.int 16) ((clsEntries sc).map (Const.int 16))) : M Val) =
      pure (.agg ((clsEntries sc).map fun x => .int 16 (.val x))) := by
  simp [Const.eval, evalList_ints]

/-- **The bytes of an `i16` array's initialiser** over a block of its size are its integers'
bytes: an `i16` has no padding, and an array of at least one defined integer is not poison in
every byte. -/
theorem encodeInit_arr_int16 (xs : List (BitVec 16)) (hne : xs ≠ []) :
    encodeInit (.arr xs.length (.int 16)) (.agg (xs.map fun x => .int 16 (.val x)))
      (Ty.arr xs.length (.int 16)).allocSize = intBytes 16 xs := by
  have he : encode (.arr xs.length (.int 16)) (.agg (xs.map fun x => .int 16 (.val x))) =
      intBytes 16 xs := by
    simp [encode, intBytes, List.map_map, Function.comp_def,
      show (Ty.int 16).allocSize = 2 from rfl, show (Ty.int 16).storeSize = 2 from rfl,
      Byte.poisons]
  obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hpz : (intBytes 16 (x :: xs')).all (· == Byte.poison) = false := by
    simp [intBytes, encode, PVal.encode, Bytes.ofRaw, Byte.poison]
  simp only [encodeInit, he, hpz, Bool.false_eq_true, ↓reduceIte, Ty.storeSize_arr,
    Ty.allocSize_arr, Nat.sub_self, List.replicate_zero, List.append_nil]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Ty.isPad, show (Ty.int 16).allocSize = 2 from rfl, show (Ty.int 16).storeSize = 2 from rfl]
    omega

/-- **The class table after `initModule`**: in a well-formed module whose global `i` is the class
table (`Libc.CtypeTab.table`, the start link's), from a state as in `st_initModule_global` whose
memory has `n₀` blocks, the table is block `n₀ + i` at offset 0 in the address table, the table's
block (`BlkAt`: alive, of `Libc.ctypeSize sc` entries of 2 bytes, read-only), owned in full as its
entries (`clsEntries`), which `ltripleL_loadInt_clsTable` reads. -/
theorem st_initModule_clsTable {m : Module} (hm : m.wf = .ok ()) {i : Nat} {sc : Bool}
    (hg : m.globals[i]? = some (Libc.CtypeTab.table sc .cls)) (n₀ : Nat) :
    ST (fun s => InitBase s ∧ s.mem.blocks.size = n₀) (initModule m) (fun _ s =>
      s.addrs.globals[i]? = some ⟨n₀ + i, 0, []⟩ ∧
      BlkAt s.mem (n₀ + i) (Libc.CtypeTab.table sc .cls) ∧
      own (ownInts 16 ⟨n₀ + i, 0, []⟩ Perm.full (clsEntries sc)) s.mem) := by
  have hlen : (clsEntries sc).length = Libc.ctypeSize sc := by simp [clsEntries]
  have hne : clsEntries sc ≠ [] := by
    rw [← List.length_pos_iff, hlen]; unfold Libc.ctypeSize Libc.ctypeLow; split <;> decide
  refine (st_initModule_global hm hg (clsTable_init sc) (clsTable_eval sc) n₀).post
    fun _ s ⟨hgl, _, hB, ho⟩ => ⟨hgl, hB, ?_⟩
  have hty : (Libc.CtypeTab.table sc .cls).ty = .arr (clsEntries sc).length (.int 16) := by
    rw [hlen]; rfl
  rw [hty, encodeInit_arr_int16 _ hne] at ho
  exact ho

/-- **Two state triples of one program, joined**: the run from a `P` state satisfies both
postconditions. -/
theorem st_and {α : Type} {P : St → Prop} {x : M α} {Q₁ Q₂ : α → St → Prop} (h₁ : ST P x Q₁)
    (h₂ : ST P x Q₂) : ST P x (fun a s => Q₁ a s ∧ Q₂ a s) :=
  Sound.ST.of_run fun o s hs => by
    have e₁ := h₁.run (o := o) hs
    have e₂ := h₂.run (o := o) hs
    split
    · rename_i heq; rw [heq] at e₁ e₂; exact ⟨e₁, e₂⟩
    · rename_i heq; rw [heq] at e₁; exact e₁
    · trivial

/-- **Where table `t`'s cell points**, the table at `tbl`: its entry `0`, `-low` entries of the
table's width in (`ctypeCell_init`). -/
def ctypeZero (sc : Bool) (t : Libc.CtypeTab) (tbl : Ptr) : Ptr :=
  tbl.add ((-Libc.ctypeLow sc).toNat * (Ty.int t.width).allocSize)

/-- The cell's index, `-low`, as a 64-bit index: `1`, or `128` under the target fact. -/
theorem ctypeNegLow_toNat (sc : Bool) :
    (BitVec.ofInt 64 (-Libc.ctypeLow sc)).toNat = (-Libc.ctypeLow sc).toNat := by
  cases sc <;> rfl

/-- The bytes of a pointer initialiser are the pointer's: a pointer has no padding, and its
fragments are not poison. -/
theorem encodeInit_ptr (p : Ptr) :
    encodeInit .ptr (.ptr (.val p)) (Ty.ptr).allocSize = encode .ptr (.ptr (.val p)) := by
  have hpz : (encode Ty.ptr (.ptr (.val p))).all (· == Byte.poison) = false := by
    simp [encode, PPtr.encode, Ptr.frags, Byte.poison]
  simp only [encodeInit, hpz, Bool.false_eq_true, ↓reduceIte]
  apply List.ext_getElem
  · simp [length_encode, show (Ty.ptr).allocSize = 8 from rfl, show (Ty.ptr).storeSize = 8 from rfl]
  · intro i h1 h2
    simp [Ty.isPad, show (Ty.ptr).allocSize = 8 from rfl]

/-- **A load of the pointer a cell holds** (`ptrAns` of a pointer's bytes) gives it back. -/
theorem ptrAns_encode (g : Glob) (q p : Ptr) :
    ptrAns g q (arrCells q (encode .ptr (.ptr (.val p)))) = .val p := by
  have h := readOwned_encode .ptr q (.ptr (.val p))
  rw [show (Ty.ptr).storeSize = 8 from rfl] at h
  unfold ptrAns
  rw [show arrCells q (encode .ptr (.ptr (.val p))) =
    fun l => (encode .ptr (.ptr (.val p)))[l.2 - q.off.toNat]? from rfl, h, Mem.loadBytes_encode]
  exact PPtr.decode_frags p 0

/-- **Table `t`'s cell after `initModule`**: in a well-formed module whose global `j` is table `t`
and whose global `i` is its cell (`Libc.CtypeTab.cell`, the start link's), from a state as in
`st_initModule_global` whose memory has `n₀ > 0` blocks (the null block first), the cell is block
`n₀ + i` at offset 0 in the address table, the cell's block (`BlkAt`: alive, of 8 bytes, read-only),
owned in full, holding the pointer to
the table's entry `0` (`ctypeZero`): the `getelementptr` of its initialiser reads the table's
address and its block's size, both set before the initialisers run (`InitAddrs`). -/
theorem st_initModule_ctypeCell {m : Module} (hm : m.wf = .ok ()) {sc : Bool}
    {t : Libc.CtypeTab} {i j : Nat} (hj : m.globals[j]? = some (Libc.CtypeTab.table sc t))
    (hi : m.globals[i]? = some (Libc.CtypeTab.cell sc t j)) {n₀ : Nat} (hn : 0 < n₀) :
    ST (fun s => InitBase s ∧ s.mem.blocks.size = n₀) (initModule m) (fun _ s =>
      s.addrs.globals[i]? = some ⟨n₀ + i, 0, []⟩ ∧
      BlkAt s.mem (n₀ + i) (Libc.CtypeTab.cell sc t j) ∧
      own (ownArr ⟨n₀ + i, 0, []⟩ Perm.full
        (encode .ptr (.ptr (.val (ctypeZero sc t ⟨n₀ + j, 0, []⟩))))) s.mem) := by
  have hjl : j < m.globals.size := by
    rcases Nat.lt_or_ge j m.globals.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  have hd : (BitVec.ofInt 64 (-Libc.ctypeLow sc)).toNat * (Ty.int t.width).allocSize ≤
        (Libc.CtypeTab.table sc t).ty.storeSize ∧
      (BitVec.ofInt 64 (-Libc.ctypeLow sc)).toNat * (Ty.int t.width).allocSize < 2 ^ 63 := by
    cases sc <;> cases t <;> decide +kernel
  have hty : (Libc.CtypeTab.cell sc t j).ty = .ptr := rfl
  refine (st_initModule_global_of hm hi rfl (v := .ptr (.val (ctypeZero sc t ⟨n₀ + j, 0, []⟩))) n₀
    fun o s ⟨hA, hB⟩ => ?_).post fun _ s ⟨hgl, _, hb, ho⟩ => ⟨hgl, hb, ?_⟩
  rotate_left
  · rw [hty, encodeInit_ptr] at ho; exact ho
  obtain ⟨k, hk, hks⟩ := hB j _ hj
  have := Ty.storeSize_le_allocSize (Libc.CtypeTab.table sc t).ty
  have hr : Room s.mem ⟨n₀ + j, 0, []⟩
      ((BitVec.ofInt 64 (-Libc.ctypeLow sc)).toNat * (Ty.int t.width).allocSize) := by
    refine ⟨show n₀ + j ≠ 0 by omega, k, hk, ?_, ?_⟩ <;>
      rw [show (⟨n₀ + j, 0, []⟩ : Ptr).off.toNat = 0 from rfl] <;> omega
  rw [Const.run_gep_global rfl (hA j hjl) hr, ctypeNegLow_toNat]
  rfl

/-! ## glibc's inline class test, step by step -/

/-- **The cell's pointer, loaded** (glibc's `*__ctype_b_loc()`; `llvm_lvcgen`'s form): with the
cell at `cell` owned, at any permission, as the bytes of the pointer `z` (`st_initModule_ctypeCell`),
the 8-byte load at `cell` answers `z`; the cell, the frame `F` and `Φ` are kept; no error. -/
theorem ltripleL_loadPtr_ctypeCell {cell z : Ptr} {π : Perm} {a : Nat}
    (hnw : cell.off.toNat + 8 < 2 ^ 64) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (globOf s.mem) cell 8 a .read) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (loadPtr (.val cell) a)
      (fun _ s _ r => Φ s ∧ (ownArr cell π (encode .ptr (.ptr (.val z))) ∗ F) r)
      (fun v _ s _ r => v = .ptr (.val z) ∧ Φ s ∧
        (ownArr cell π (encode .ptr (.ptr (.val z))) ∗ F) r) QE D := by
  have hl : (encode Ty.ptr (.ptr (.val z))).length = 8 := by
    rw [length_encode]; rfl
  refine (ltripleL_loadPtr_ownArr_base (π := π) (a := a) Φ (globOf default) hG F QE D
    (by rw [hl]; exact Nat.le_refl _) (by rw [hl]; exact hnw)
    (fun _ _ => ⟨_, ptrAns_encode ..⟩)).post ?_
  intro v _ s _ r ⟨hv, h⟩
  exact ⟨by rw [hv, ptrAns_encode], h⟩

/-- **Entry `c` of the class table**, `c` entries of 2 bytes from where the cell points
(`ctypeZero`), as a signed `getelementptr` computes it (`ptrAddZ`), is `c - low` entries into the
table. -/
theorem ptrAddZ_ctypeZero (sc : Bool) (b : BlockId) {c : Int} (h0 : Libc.ctypeLow sc ≤ c)
    (h1 : c ≤ 255) :
    ptrAddZ (ctypeZero sc .cls ⟨b, 0, []⟩) (c * 2) =
      (⟨b, 0, []⟩ : Ptr).add ((c - Libc.ctypeLow sc).toNat * 2) := by
  have hz : (Ty.int Libc.CtypeTab.cls.width).allocSize = 2 := rfl
  simp only [ptrAddZ, ctypeZero, Ptr.add, hz]
  congr 1
  apply BitVec.eq_of_toNat_eq
  cases sc <;> simp [Libc.ctypeLow, BitVec.toNat_ofInt] at h0 ⊢ <;> omega

/-- **The class table's entry of `c`, read through the cell's pointer** (glibc's
`(*__ctype_b_loc())[c]`, after the cell's load, `ltripleL_loadPtr_ctypeCell`, and the signed
`getelementptr` by `c`; `llvm_lvcgen`'s form): with the table at block `b` owned as its entries
(`st_initModule_clsTable`) at any permission, the `i16` load answers `c`'s entry
(`ltripleL_loadInt_clsTable`); the table, the frame `F` and `Φ` are kept; no error. -/
theorem ltripleL_loadInt_ctypeEntry {b : BlockId} {π : Perm} {sc : Bool} {c : Int} {a : Nat}
    (h0 : Libc.ctypeLow sc ≤ c) (h1 : c ≤ 255) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (globOf s.mem)
      ((⟨b, 0, []⟩ : Ptr).add ((c - Libc.ctypeLow sc).toNat * 2)) 2 a .read)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL
      (loadInt 16 (.val (ptrAddZ (ctypeZero sc .cls ⟨b, 0, []⟩) (c * 2))) a)
      (fun _ s _ r => Φ s ∧ (ownInts 16 ⟨b, 0, []⟩ π (clsEntries sc) ∗ F) r)
      (fun v _ s _ r => v = .int 16 (.val (BitVec.ofInt 16 (Libc.CtypeTab.cls.entry c))) ∧
        Φ s ∧ (ownInts 16 ⟨b, 0, []⟩ π (clsEntries sc) ∗ F) r) QE D := by
  rw [ptrAddZ_ctypeZero sc b h0 h1]
  refine ltripleL_loadInt_clsTable h0 h1 ?_ Φ hG F QE D
  rw [show (⟨b, 0, []⟩ : Ptr).off.toNat = 0 from rfl]
  cases sc <;> decide

/-- **glibc's inline mask, as the code computes it**: the `i16` entry of `i`, anded with class
`c`'s bit and widened to `int`, is nonzero exactly when `i` is in `c` (`clsEntry_test`). -/
theorem clsMask_ne_zero (c : Libc.CClass) {i : Int} (h0 : -128 ≤ i) (h1 : i ≤ 255) :
    ((BitVec.ofInt 16 (Libc.CtypeTab.cls.entry i) &&& BitVec.ofNat 16 c.bit).setWidth 32 ≠ 0 ↔
      ctypeIn c i = true) := by
  rw [← clsEntry_test c h0 h1]
  have hb : c.bit < 2 ^ 16 := by cases c <;> decide
  have hx := (BitVec.ofInt 16 (Libc.CtypeTab.cls.entry i)).isLt
  rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb]
  have hlt : (BitVec.ofInt 16 (Libc.CtypeTab.cls.entry i)).toNat &&& c.bit < 2 ^ 32 :=
    Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  rw [Nat.mod_eq_of_lt hlt]
  simp

end

end LLVM2Lean.IR.Own
