import Equiv.Corr.FragmentF4
import Equiv.Corr.Literal

/-!
# Rule-6 pairs for F4's D-level clauses

For each F4-specific clause of `f4frD?`, an instance (a real program, its Vellvm AST dump, in
`InF4D`, with the clause true on it) and a mutation (the clause false, and `InF4D` false):

* `libArgsOkD`: `mallocsmall.ll` (`malloc(i64 4)`), and `malloc(i64 2^64+16)`, whose `i64` value is 16
  (both front ends wrap the literal); mutations `malloc(i64 0)` and `malloc(i64 2^64)`, which
  wraps to 0, `puts` of a local (`mut/puts_gep.ll`), and a memory intrinsic with
  `isvolatile` true.
* `freeOkD` (D-0042): `malloc_free_reuse.ll` frees a `malloc` root; mutation D-0042.ll frees a
  `getelementptr` of one.
* `outputUnusedD` (D-0019): `puts.ll` drops `puts`' result; mutation: the same module returning it.
* `declOkD`: mutations a declaration not in `libDecls` (`@malloc` renamed `@foo`) and a
  non-`immarg` parameter attribute (`noalias`) on `@malloc`.
* The names' `Nodup`: mutation a global named `@main`, the name of a definition.

All are `decide +kernel`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG

namespace Equiv.Corr.FragmentF4DecExamples

open Equiv.Corr

def mallocSmall : VProg := vellvm_prog% "docs/hypotheses/f4-examples/mallocsmall.v.ast"
def mallocFree : VProg := vellvm_prog% "fixtures/f34probe/malloc_free_reuse.v.ast"
def d0042 : VProg := vellvm_prog% "differences/D-0042.v.ast"
def putsV : VProg := vellvm_prog% "data/p3d-programs/F4/puts.ll.v.ast"
def putsGep : VProg := vellvm_prog% "data/p3d-programs/F4/mut/puts_gep.ll.v.ast"

/-- A decimal literal from its digits, most significant first. -/
def digs : List Nat → Decimal.uint
  | [] => .Nil
  | d :: ds => let u := digs ds
    match d with
    | 0 => .D0 u | 1 => .D1 u | 2 => .D2 u | 3 => .D3 u | 4 => .D4 u
    | 5 => .D5 u | 6 => .D6 u | 7 => .D7 u | 8 => .D8 u | _ => .D9 u

def lit (ds : List Nat) : int_syntax := .IntDecimal (.Pos (digs ds))

/-- `2^64 = 18446744073709551616`. -/
def two64 : int_syntax := lit [1,8,4,4,6,7,4,4,0,7,3,7,0,9,5,5,1,6,1,6]

example : Equiv.FragX.litInt two64 = 2 ^ 64 := by decide +kernel

/-- `2^64 + 16 = 18446744073709551632`, whose `i64` value is `16`. -/
def two64p16 : int_syntax := lit [1,8,4,4,6,7,4,4,0,7,3,7,0,9,5,5,1,6,3,2]

example : Equiv.FragX.litInt two64p16 = 2 ^ 64 + 16 := by decide +kernel

/-! ## Instances -/

theorem inF4D_mallocSmall : InF4D mallocSmall := by decide +kernel
theorem inF4D_mallocFree : InF4D mallocFree := by decide +kernel
theorem inF4D_puts : InF4D putsV := by decide +kernel

/-- The instances exercise the clauses: a declared `malloc`, a declared `free`, a declared `puts`. -/
example : (declNamesD mallocSmall).contains (Equiv.FragX.nm "malloc") = true := by decide +kernel
example : (declNamesD mallocFree).contains (Equiv.FragX.nm "free") = true := by decide +kernel
example : (declNamesD putsV).contains (Equiv.FragX.nm "puts") = true := by decide +kernel
example : mallocFree.m_definitions.all (freeOkD (declNamesD mallocFree)) = true := by decide +kernel
example : putsV.m_definitions.all (outputUnusedD (declNamesD putsV)) = true := by decide +kernel

/-! ## `libArgsOkD` -/

def libs : List function_id := Equiv.FragX.libDecls.map (·.1)

example : libArgsOkD libs [] (Equiv.FragX.nm "malloc") [EXP_Integer (lit [4])] = true := by decide +kernel
example : libArgsOkD libs [] (Equiv.FragX.nm "malloc") [EXP_Integer (lit [0])] = false := by decide +kernel
example : libArgsOkD libs [] (Equiv.FragX.nm "malloc") [EXP_Integer two64] = false := by
  decide +kernel
example : libArgsOkD libs [] (Equiv.FragX.nm "malloc") [EXP_Integer two64p16] = true := by
  decide +kernel
example : libArgsOkD libs [] (Equiv.FragX.nm "llvm.memset.p0.i64")
    [EXP_Ident (ID_Local (Name (string.ofString "p"))), EXP_Integer (lit [0]), EXP_Integer (lit [4]),
     EXP_Bool true] = false := by decide +kernel
example : libArgsOkD libs [] (Equiv.FragX.nm "llvm.memset.p0.i64")
    [EXP_Ident (ID_Local (Name (string.ofString "p"))), EXP_Integer (lit [0]), EXP_Integer (lit [4]),
     EXP_Bool false] = true := by decide +kernel

/-- Rewrite every integer literal argument of a `malloc` call. -/
def setMallocArg (n : int_syntax) (q : VProg) : VProg :=
  { q with m_definitions := q.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun
              | ((id, INSTR_Call (t, EXP_Ident (ID_Global f)) [((aty, EXP_Integer k), as)] an ob), md) =>
                  if f == Equiv.FragX.nm "malloc" then
                    ((id, INSTR_Call (t, EXP_Ident (ID_Global f)) [((aty, EXP_Integer n), as)] an ob), md)
                  else ((id, INSTR_Call (t, EXP_Ident (ID_Global f)) [((aty, EXP_Integer k), as)] an ob), md)
              | x => x } } } }

theorem not_inF4D_malloc0 : ¬ InF4D (setMallocArg (lit [0]) mallocSmall) := by decide +kernel
theorem not_inF4D_malloc64 : ¬ InF4D (setMallocArg two64 mallocSmall) := by decide +kernel
/-- A literal above `2^64` whose `i64` value is positive is in F4. -/
theorem inF4D_malloc64p16 : InF4D (setMallocArg two64p16 mallocSmall) := by decide +kernel
/-- Control: the rewrite at the original size keeps the module in F4. -/
theorem inF4D_malloc4 : InF4D (setMallocArg (lit [4]) mallocSmall) := by decide +kernel

/-- `puts` of a `getelementptr` local, not a global of the module. -/
example : putsGep.m_definitions.all (fun d => d.df_instrs.blks.all fun b => b.blk_code.all fun
    | ((_, INSTR_Call (_, EXP_Ident (ID_Global f)) args _ _), _) =>
        libArgsOkD (declNamesD putsGep) (globNamesD putsGep) f (args.map (·.1.2))
    | _ => true) = false := by decide +kernel
theorem not_inF4D_putsGep : ¬ InF4D putsGep := by decide +kernel

/-! ## `freeOkD` (D-0042) -/

example : d0042.m_definitions.all (freeOkD (declNamesD d0042)) = false := by decide +kernel
theorem not_inF4D_d0042 : ¬ InF4D d0042 := by decide +kernel

/-! ## `outputUnusedD` (D-0019) -/

/-- `puts.ll` with `ret i32 %r` (the `puts` result) in place of `ret i32 0`. -/
def putsUsed : VProg :=
  { putsV with m_definitions := putsV.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_term := match b.blk_term with
              | ((tid, TERM_Ret (t, _)), md) =>
                  ((tid, TERM_Ret (t, EXP_Ident (ID_Local (Name (string.ofString "r"))))), md)
              | x => x } } } }

example : putsUsed.m_definitions.all (outputUnusedD (declNamesD putsUsed)) = false := by
  decide +kernel
theorem not_inF4D_putsUsed : ¬ InF4D putsUsed := by decide +kernel

/-! ## `declOkD` -/

def renameDecl (q : VProg) : VProg :=
  { q with m_declarations := q.m_declarations.map fun d =>
      { d with dc_name := Name (string.ofString "foo") } }

example : (renameDecl mallocSmall).m_declarations.all declOkD = false := by decide +kernel
example : mallocSmall.m_declarations.all declOkD = true := by decide +kernel
theorem not_inF4D_declFoo : ¬ InF4D (renameDecl mallocSmall) := by decide +kernel

def noaliasDecl (q : VProg) : VProg :=
  { q with m_declarations := q.m_declarations.map fun d =>
      { d with dc_param_attrs := (d.dc_param_attrs.1, [[PARAMATTR_Noalias]]) } }

example : (noaliasDecl mallocSmall).m_declarations.all declOkD = false := by decide +kernel
theorem not_inF4D_declNoalias : ¬ InF4D (noaliasDecl mallocSmall) := by decide +kernel
/-- Control: `immarg` is admitted. -/
example : declOkD { (mallocSmall.m_declarations.head!) with
    dc_param_attrs := ([], [[PARAMATTR_Immarg]]) } = true := by decide +kernel

/-! ## Names `Nodup` -/

def mainGlobal (q : VProg) : VProg :=
  { q with m_globals := q.m_globals ++
      [{ g_ident := Name (string.ofString "main"), g_typ := DTYPE_I 32, g_constant := true,
         g_exp := some (EXP_Integer (lit [0])), g_externally_initialized := false, g_alias := false,
         g_annotations := [] }] }

/-- The global is itself in F4 (`globalOkD`): only the name clash rejects the module. -/
example : (mainGlobal mallocSmall).m_globals.all (globalOkD (globNamesD (mainGlobal mallocSmall)))
    = true := by decide +kernel
theorem not_inF4D_mainGlobal : ¬ InF4D (mainGlobal mallocSmall) := by decide +kernel

/-! ## `freeze` in F4fr: pointer-free types only

`opOkD4`'s `freeze` arm reads `tyD2 x.1` (`FragmentX.frzNoPtr`), as F3's `opOkD3`, where it read
`tatomD4 gl x` (whose `tyD3` admits `ptr`). Mutation: `mallocsmall.ll` with
`%f = freeze ptr %p` after the `malloc` call is not in `InF4frD`. Its operand
is an F4 typed atom (`tatomD4 … = true`); only the type clause (`tyD2 ptr = false`) rejects it.
Control: the same module with `%f = freeze i32 7` is in `InF4frD`, and neither is in `InF4D`
(no `freeze` at `fr = false`). -/

def ptrD4 : dtyp := .DTYPE_Base .DTYPE_Pointer
def i32D4 : dtyp := .DTYPE_Base (.DTYPE_I 32)
def pLoc : exp dtyp := EXP_Ident (ID_Local (Name (string.ofString "p")))

/-- `mallocSmall` with `i` right after the first instruction of `@main` (the `malloc` call). -/
def afterHead (i : instr_id × instr dtyp) (q : VProg) : VProg :=
  { q with m_definitions := q.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := match b.blk_code with
              | h :: r => h :: (i, []) :: r
              | [] => [(i, [])] } } } }

def frzPtrP : VProg :=
  afterHead (IId (Name (string.ofString "f")), INSTR_Op (OP_Freeze (ptrD4, pLoc))) mallocSmall
def frzI32Lit : VProg :=
  afterHead (IId (Name (string.ofString "f")), INSTR_Op (OP_Freeze (i32D4, EXP_Integer (lit [7]))))
    mallocSmall

/-- The old arm's value on `freeze ptr %p`: a typed F4 atom, but not pointer-free. -/
example : tatomD4 (globNamesD frzPtrP) (ptrD4, pLoc) = true ∧ tyD2 ptrD4 = false := by
  decide +kernel
theorem not_inF4frD_frzPtrP : ¬ InF4frD frzPtrP := by decide +kernel
theorem inF4frD_frzI32Lit : InF4frD frzI32Lit := by decide +kernel
theorem not_inF4D_frzI32Lit : ¬ InF4D frzI32Lit := by decide +kernel

end Equiv.Corr.FragmentF4DecExamples
