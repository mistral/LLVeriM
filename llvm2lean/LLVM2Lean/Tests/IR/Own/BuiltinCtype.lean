import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own.BuiltinCtype
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.WriterCall
import LLVM2Lean.IR.Own.WriterPair

/-!
# The ctype built-ins' contracts at concrete states

`isalpha`, `toupper` and `__ctype_b_loc`, declared at glibc's prototypes: each declaration is its
built-in, each contract applies at a concrete state (`Applies`, by `concrete_applies`), and the
values it states are the C locale's.

`isal`, glibc's inline `isalpha` (`(*__ctype_b_loc())[c] & _ISalpha`), is proved over the class
table and its cell as `initModule` leaves them (`isal_init`): its block answers the masked entry
(`isal_body`), nonzero exactly when the argument is alphabetic (`isal_ret`). The two blocks, owned
together after `initModule` (`isal_init_sep`), are the owned part of the call's precondition
(`isal_call`, `isal_end_to_end`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
  MProp

namespace LLVM2Lean.Tests.IR.Own.BuiltinCtype

ll_def ctypeMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

declare i32 @isalpha(i32 noundef) local_unnamed_addr

declare i32 @toupper(i32 noundef) local_unnamed_addr

declare ptr @__ctype_b_loc() local_unnamed_addr
"

/-- The declaration of `isalpha`. -/
def isalphaDecl : Decl := ctypeMod.decls[0]!

/-- The declaration of `toupper`. -/
def toupperDecl : Decl := ctypeMod.decls[1]!

/-- The declaration of `__ctype_b_loc`. -/
def ctypeBLocDecl : Decl := ctypeMod.decls[2]!

-- Each declaration is its built-in.
example : isalphaDecl.builtin? = some (.ctype (.is .alpha)) := by decide +kernel
example : toupperDecl.builtin? = some (.ctype .toupper) := by decide +kernel
example : ctypeBLocDecl.builtin? = some (.ctype (.loc .cls)) := by decide +kernel

/-- The module as the start link extends it: the class table and its cell appended
(`Libc.ctypeObjects`). -/
def linkedMod : Module :=
  { ctypeMod with
    globals := ctypeMod.globals ++ (Libc.ctypeObjects false ctypeMod ctypeMod.globals.size).toArray }

-- The link appends the class table, then its cell, and nothing else.
example : linkedMod.globals.toList.map (·.name) =
    ["__llvm2lean.ctype_b", "__llvm2lean.ctype_b.cell"] := by decide +kernel
example : Libc.ctypeCell? linkedMod .cls = some 1 := by decide +kernel

/-- A caller's state: no block, no activation. -/
def s0 : St := { mem := globalsMem [] }

/-- A caller's state whose address table places the cell, global 1, at `gptr 1`. -/
def sL : St := { mem := globalsMem [], addrs := { globals := #[gptr 0, gptr 1] } }

theorem sL_cell : sL.addrs.globals[1]? = some (gptr 1) := rfl

/-! ## `isalpha` -/

/-- `isalpha('A')`'s contract from `s0`. -/
example : Applies (ltripleL_call_ctypeIs (w := Who.main) (cfg := {}) (m := ctypeMod) (d := 0) rfl
    rfl (site := {}) (by decide +kernel) (by decide +kernel) 0x41#32 (by decide +kernel) [.int 32]
    s0) s0 := by
  concrete_applies

/-- `isalpha('1')`'s contract from `s0`. -/
example : Applies (ltripleL_call_ctypeIs (w := Who.main) (cfg := {}) (m := ctypeMod) (d := 0) rfl
    rfl (site := {}) (by decide +kernel) (by decide +kernel) 0x31#32 (by decide +kernel) [.int 32]
    s0) s0 := by
  concrete_applies

-- So `isalpha('A')` is nonzero and `isalpha('1')` zero; `isalpha(EOF)` is zero too.
example : ctypeIn .alpha (0x41#32).toInt = true := by decide +kernel
example : ctypeIn .alpha (0x31#32).toInt = false := by decide +kernel
example : ctypeIn .alpha (0xffffffff#32).toInt = false := by decide +kernel

-- The class table's entry of `'A'` (upper, alpha, xdigit, print, graph, alnum: glibc's `0xd508`).
example : Libc.CtypeTab.cls.entry 0x41 = 0xd508 := by decide +kernel

-- An argument outside the domain: `-2` is not in it by default, only under the target fact.
example : Libc.ctypeDom {} (0xfffffffe#32).toInt = false := by decide +kernel

/-! ## `toupper` -/

/-- `toupper('a')`'s contract from `s0`. -/
example : Applies (ltripleL_call_ctypeMap (w := Who.main) (cfg := {}) (m := ctypeMod) (d := 1)
    (Or.inl ⟨rfl, rfl⟩) rfl rfl (site := {}) (by decide +kernel) (by decide +kernel) 0x61#32
    (by decide +kernel) [.int 32] s0) s0 := by
  concrete_applies

-- So `toupper('a')` is `'A'`, `toupper('1')` is `'1'` and `toupper(EOF)` is EOF.
example : Libc.intVal (Libc.CtypeTab.upper.entry (0x61#32).toInt) = .int 32 (.val 0x41#32) := by
  decide +kernel
example : Libc.intVal (Libc.CtypeTab.upper.entry (0x31#32).toInt) = .int 32 (.val 0x31#32) := by
  decide +kernel
example : Libc.intVal (Libc.CtypeTab.upper.entry (0xffffffff#32).toInt) =
    .int 32 (.val 0xffffffff#32) := by
  decide +kernel

/-! ## `__ctype_b_loc` -/

/-- `__ctype_b_loc()`'s contract from `sL`, in the linked module: the cell's address. -/
example : Applies (ltripleL_call_ctypeLoc (w := Who.main) (cfg := {}) (m := linkedMod) (d := 2)
    rfl rfl (site := {}) (by decide +kernel) (g := 1) (by decide +kernel) (gptr 1) [] sL) sL := by
  concrete_applies using sL_cell

/-! ## The class table's entry, read -/

/-- A caller's state whose memory holds the class table's entries, block 1, at `gptr 0`. -/
def sT : St := { mem := globalsMem [.ints 16 (clsEntries false) 2 true] }

/-- The table, owned at `sT`. -/
theorem sT_own : own (ownInts 16 (gptr 0) Perm.full (clsEntries false) ∗ emp) sT.mem := by
  rw [MProp.sep_emp]; exact own_ownArr_of_holds (by decide +kernel)

-- The state's 514 bytes need a deeper recursion than the default.
set_option maxRecDepth 16384 in
/-- The load of `'A'`'s entry from `sT`: glibc's `0xd508`, whose `_ISalpha` bit is set. -/
example : Applies (ltripleL_loadInt_clsTable (tbl := gptr 0) (π := Perm.full)
    (sc := false) (c := 0x41) (a := 2) (by decide) (by decide) (by decide +kernel)
    (fun s => s = sT) (fun s hs => by subst hs; decide +kernel) emp (fun _ _ _ _ => False)
    DivPost.total) sT := by
  concrete_applies using sT_own

example : BitVec.ofInt 16 (Libc.CtypeTab.cls.entry 0x41) = 0xd508#16 := by decide +kernel
example : ((BitVec.ofInt 16 (Libc.CtypeTab.cls.entry 0x41)).toNat &&& Libc.CClass.alpha.bit != 0) =
    true := by decide +kernel

/-! ## glibc's inline class test, in a client

`isal` is `isalpha(c)` as glibc's `<ctype.h>` expands it, `(*__ctype_b_loc())[c] & _ISalpha`. Its
block is walked over the start link's cell and class table, owned as `st_initModule_ctypeCell` and
`st_initModule_clsTable` leave them: the call returns the cell's address (`loc_site`), the load of
the cell its pointer to entry `0` (`ltripleL_loadPtr_ctypeCell`), the signed `getelementptr` by `c`
and the `i16` load `c`'s entry (`ltripleL_loadInt_ctypeEntry`), and the masked entry is nonzero
exactly when `c` is alphabetic (`isal_ret`), on the domain `[-1, 255]`. The call (`isal_call`)
enters the block from a caller state that places the two blocks (`AccC`).
-/

/- `isal.c` (`int isal(int c) { return isalpha(c); }` over glibc's `<ctype.h>`), written by hand
in the form of Clang 23's `-O1` output for x86-64 Linux, not compiled; without metadata. -/
ll_def isalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define dso_local i32 @isal(i32 noundef %0) local_unnamed_addr #0 {
  %2 = tail call ptr @__ctype_b_loc() #2
  %3 = load ptr, ptr %2, align 8
  %4 = sext i32 %0 to i64
  %5 = getelementptr inbounds i16, ptr %3, i64 %4
  %6 = load i16, ptr %5, align 2
  %7 = and i16 %6, 1024
  %8 = zext i16 %7 to i32
  ret i32 %8
}

declare ptr @__ctype_b_loc() local_unnamed_addr #1

attributes #0 = { nounwind uwtable }
attributes #1 = { mustprogress nofree nosync nounwind willreturn memory(none) }
attributes #2 = { nounwind willreturn memory(none) }
"

/-- `isal`'s module as the start link extends it: the class table (global 0), then its cell
(global 1); `isalMod` has no global of its own. -/
def isalLinked : Module :=
  { isalMod with
    globals := #[Libc.CtypeTab.table false .cls, Libc.CtypeTab.cell false .cls 0] }

-- They are the start link's objects for `isalMod` (`Libc.ctypeObjects`), and the cell is found.
example : isalMod.globals.size = 0 := by decide +kernel
example : Libc.ctypeTabs isalMod = [.cls] := by decide +kernel
example : (Libc.ctypeObjects false isalMod 0).map (·.name) = isalLinked.globals.toList.map (·.name) :=
  by decide +kernel
example : Libc.ctypeCell? isalLinked .cls = some 1 := by decide +kernel

theorem isal_table : isalLinked.globals[0]? = some (Libc.CtypeTab.table false .cls) := rfl
theorem isal_cell : isalLinked.globals[1]? = some (Libc.CtypeTab.cell false .cls 0) := rfl

/-- `__ctype_b_loc`'s declaration in `isal`'s module. -/
def locDecl : Decl := isalLinked.decls[0]?.get (by decide +kernel)

theorem locDecl_eq : isalLinked.decls[0]? = some locDecl := (Option.some_get _).symm

/-- The call site of `__ctype_b_loc` (`#2 = { nounwind willreturn memory(none) }`). -/
abbrev siteC : FnAttrs :=
  { mem := { argmem := .none, inaccessiblemem := .none, errnomem := .none, other := .none },
    nounwind := true, willreturn := true }

example : locDecl.builtin? = some (.ctype (.loc .cls)) := by decide +kernel
example : callOK (.ctype (.loc .cls)) locDecl siteC = true := by decide +kernel

section
variable [Who]

/-- The cell's bytes: the pointer to the class table's entry `0`, the table at block `bT`. -/
abbrev cellBytes (bT : BlockId) : List Byte :=
  encode .ptr (.ptr (.val (ctypeZero false .cls ⟨bT, 0, []⟩)))

/-- **What `isal`'s block keeps inside the call from `s₀`**: inside the call with the caller's
records (`InCallG`), no activation restricting an access, the cell (global 1) at block `bC` and
readable, the step by `x` entries from the cell's pointer inside the table at block `bT`, and
entry `x` readable. -/
structure InvC (s₀ : St) (x : BitVec 32) (bT bC : BlockId) (s : St) : Prop where
  inG : InCallG 0 s₀ s
  free : s.accessFree = true
  cell : s.addrs.globals[1]? = some ⟨bC, 0, []⟩
  cellMeta : (s.mem.meta? bC).isSome = true
  cellAcc : AccessOK (globOf s.mem) ⟨bC, 0, []⟩ 8 8 .read
  tblMeta : (s.mem.meta? bT).isSome = true
  room : RoomZ s.mem (ctypeZero false .cls ⟨bT, 0, []⟩) ((x.signExtend 64).toInt * ((2 : Nat) : Int))
  entAcc : AccessOK (globOf s.mem)
    ((⟨bT, 0, []⟩ : Ptr).add ((x.toInt - Libc.ctypeLow false).toNat * 2)) 2 2 .read

/-- The cut map: the one block, from its entry. -/
def cutC (s₀ : St) (x : BitVec 32) (bT bC : BlockId) (π π' : Perm) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 32 (.val x)] ∧ InvC s₀ x bT bC s ∧
      (ownArr ⟨bC, 0, []⟩ π (cellBytes bT) ∗ ownInts 16 ⟨bT, 0, []⟩ π' (clsEntries false)) r
  | _, _, _, _, _ => False

/-- **What a caller of `isal` provides on the two blocks**: `InvC`'s facts on the cell (global 1 at
block `bC`) and the class table (block `bT`) that do not depend on being inside the call: the
address table, the blocks' records, and the guards of the cell's load and of entry `x`'s. -/
structure AccC (x : BitVec 32) (bT bC : BlockId) (s : St) : Prop where
  cell : s.addrs.globals[1]? = some ⟨bC, 0, []⟩
  cellMeta : (s.mem.meta? bC).isSome = true
  cellAcc : AccessOK (globOf s.mem) ⟨bC, 0, []⟩ 8 8 .read
  tblMeta : (s.mem.meta? bT).isSome = true
  room : RoomZ s.mem (ctypeZero false .cls ⟨bT, 0, []⟩) ((x.signExtend 64).toInt * ((2 : Nat) : Int))
  entAcc : AccessOK (globOf s.mem)
    ((⟨bT, 0, []⟩ : Ptr).add ((x.toInt - Libc.ctypeLow false).toNat * 2)) 2 2 .read

end

section
variable {w : Who}

theorem InvC.top {s₀ : St} {x : BitVec 32} {bT bC : BlockId} {s : St} (h : InvC s₀ x bT bC s) :
    TopFrameEmpty s.mem := h.inG.frame

theorem InvC.isFree {s₀ : St} {x : BitVec 32} {bT bC : BlockId} {s : St}
    (h : InvC s₀ x bT bC s) : s.accessFree = true := h.free

theorem InvC.roomZ {s₀ : St} {x : BitVec 32} {bT bC : BlockId} {s : St}
    (h : InvC s₀ x bT bC s) :
    RoomZ s.mem (ctypeZero false .cls ⟨bT, 0, []⟩) ((x.signExtend 64).toInt * ((2 : Nat) : Int)) :=
  h.room

/-- **The call of `__ctype_b_loc` at `isal`'s call site**: the cell's address, the caller's facts
kept. -/
theorem loc_site (s₀ : St) (x : BitVec 32) (bT bC : BlockId) (tys : List Ty) (G : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} isalLinked ⟨.decl 0, [], tys, siteC⟩)
      (fun _ s _ r => InvC s₀ x bT bC s ∧ G r)
      (fun v _ s _ r => v = .ret (.ptr (.val ⟨bC, 0, []⟩)) ∧ InvC s₀ x bT bC s ∧ G r)
      QE DivPost.total :=
  (ltripleL_call_keep (Φ := InvC s₀ x bT bC) (R := fun s₁ s => s = s₁) (fun _ h => h.cell)
    (fun _ _ h hs => hs ▸ h)
    (fun s₁ => ltripleL_call_ctypeLoc (t := .cls) locDecl_eq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ⟨bC, 0, []⟩ tys s₁) G QE).conseq
    (fun _ _ _ _ ⟨h, hr⟩ => ⟨h, by rw [MProp.sep_comm, MProp.sep_emp]; exact hr⟩)
    (fun _ _ _ _ _ ⟨hv, h, hr⟩ => ⟨hv, h, by rwa [MProp.sep_comm, MProp.sep_emp] at hr⟩)
    (fun _ _ _ _ h => h)

/-- **The value `isal` returns** is nonzero exactly when `x` is alphabetic (`clsMask_ne_zero`,
`_ISalpha` being glibc's bit `0x400`). -/
theorem isal_ret {x : BitVec 32} (hx : Libc.ctypeDom {} x.toInt = true) :
    (BitVec.setWidth 32 (BitVec.ofInt 16 (Libc.CtypeTab.cls.entry x.toInt) &&& 1024#16) ≠ 0 ↔
      ctypeIn .alpha x.toInt = true) := by
  obtain ⟨h0, h1⟩ := ctypeDom_bounds hx
  exact clsMask_ne_zero .alpha h0 h1

attribute [local lspec_pres] Spec.checkAttrsAll_ptrArgs in
attribute [-lspec_pres] Spec.gep_val64 in
attribute [local lspec_pres] Spec.gep_sval64 in
/-- **`isal`'s block inside the call from `s₀`**, total: on an argument `x` of the domain, it
returns glibc's masked entry of `x`, the cell and the table kept. -/
theorem isal_body (s₀ : St) (x : BitVec 32) (hx : Libc.ctypeDom {} x.toInt = true)
    (bT bC : BlockId) (π π' : Perm) :
    LTriple stL (runBM (fnBody {} isalLinked (Module.call {} isalLinked) 0 isalMod.f0)
        (0, #[.int 32 (.val x)]))
      (fun _ s _ r => InvC s₀ x bT bC s ∧
        (ownArr ⟨bC, 0, []⟩ π (cellBytes bT) ∗ ownInts 16 ⟨bT, 0, []⟩ π' (clsEntries false)) r)
      (fun w _ s _ r => (w = .ret (.int 32 (.val (BitVec.setWidth 32
          (BitVec.ofInt 16 (Libc.CtypeTab.cls.entry x.toInt) &&& 1024#16)))) ∧ KeptG s₀ s) ∧
        (ownArr ⟨bC, 0, []⟩ π (cellBytes bT) ∗ ownInts 16 ⟨bT, 0, []⟩ π' (clsEntries false)) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have h0 : Libc.ctypeLow false ≤ x.toInt := by
    simp only [Libc.ctypeDom, Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.1
  have h1 : x.toInt ≤ 255 := by
    simp only [Libc.ctypeDom, Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.2
  have hse : (x.signExtend 64).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have h0' : Libc.ctypeLow false ≤ (x.signExtend 64).toInt := hse ▸ h0
  have h1' : (x.signExtend 64).toInt ≤ 255 := hse ▸ h1
  refine (LTriple.runBM_total (cutC s₀ x bT bC π π') (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutC, locDecl_eq] specs [loc_site s₀ x bT bC,
        ltripleL_loadPtr_ctypeCell (cell := ⟨bC, 0, []⟩) (by simp) (InvC s₀ x bT bC) (fun _ h => h.cellAcc),
        ltripleL_loadInt_ctypeEntry (b := bT) (sc := false) h0' h1' (InvC s₀ x bT bC)
          (fun _ h => by rw [hse]; exact h.entAcc),
        ltripleL_popFrame_keptG (f := 0) s₀ (InvC s₀ x bT bC) (fun _ h => h.inG)]
      using InvC.top, InvC.isFree, InvC.roomZ
    -- The result of `__ctype_b_loc`, checked against its declared return attributes.
    · have hI : InvC s₀ x bT bC s := by assumption
      exact ptrArgsOK_of_meta hI.cellMeta (by decide +kernel)
    -- The cell's pointer, loaded: the table's block has an address.
    · have hI : InvC s₀ x bT bC s := by assumption
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hI.tblMeta
      simp [PPtr.addr?, Mem.addrOf, ctypeZero, Ptr.add, hk]
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **After `initModule` of `isal`'s linked module**, from a memory of `n₀ > 0` blocks: the class
table is block `n₀` and its cell block `n₀ + 1`, each owned in full as `isal_body` takes them
(`st_initModule_clsTable`, `st_initModule_ctypeCell`), and the address table places the cell as
`InvC.cell` asks. The module's well-formedness is what `Start.link` gives a linked module
(`link_wf_ok`). -/
theorem isal_init (hm : isalLinked.wf = .ok ()) {n₀ : Nat} (hn : 0 < n₀) :
    Sound.ST (fun s => Sound.InitBase s ∧ s.mem.blocks.size = n₀) (initModule isalLinked)
      (fun _ s => (s.addrs.globals[1]? = some ⟨n₀ + 1, 0, []⟩ ∧
          own (ownArr ⟨n₀ + 1, 0, []⟩ Perm.full (cellBytes (n₀ + 0))) s.mem) ∧
        own (ownInts 16 ⟨n₀ + 0, 0, []⟩ Perm.full (clsEntries false)) s.mem) :=
  (st_and (st_initModule_ctypeCell hm isal_table isal_cell hn)
    (st_initModule_clsTable hm isal_table n₀)).post
    fun _ _ ⟨⟨hg, _, hc⟩, _, _, ht⟩ => ⟨⟨hg, hc⟩, ht⟩

/-- **The cell and the class table owned together**, as `isal_body` takes them: two full owners
of distinct blocks own their separating conjunction (`own_sep_blockPt`). -/
theorem isal_init_sep (hm : isalLinked.wf = .ok ()) {n₀ : Nat} (hn : 0 < n₀) :
    Sound.ST (fun s => Sound.InitBase s ∧ s.mem.blocks.size = n₀) (initModule isalLinked)
      (fun _ s => s.addrs.globals[1]? = some ⟨n₀ + 1, 0, []⟩ ∧
        own (ownArr ⟨n₀ + 1, 0, []⟩ Perm.full (cellBytes (n₀ + 0)) ∗
          ownInts 16 ⟨n₀ + 0, 0, []⟩ Perm.full (clsEntries false)) s.mem) :=
  have hne : n₀ + 1 ≠ n₀ + 0 := by omega
  (isal_init hm hn).post fun _ _ ⟨⟨hg, hc⟩, ht⟩ =>
    ⟨hg, own_sep_blockPt hne (fun _ h₁ h₂ => hne (h₁.1.symm.trans h₂.1)) hc ht⟩

/-- **The caller's facts on the two blocks, from their records** (`AccC`): the cell's block
(`BlkAt`, block `n₀ + 1`) gives the guard of its load, the class table's (block `n₀`) the guard of
entry `x`'s load (`BlkAt.accessOK`), and its size the room of the signed `getelementptr` by `x`,
for every `x` of the domain. -/
theorem accC_of_blkAt {s : St} {n₀ : Nat} (hn : 0 < n₀) {x : BitVec 32}
    (hx : Libc.ctypeDom {} x.toInt = true) (hg : s.addrs.globals[1]? = some ⟨n₀ + 1, 0, []⟩)
    (hC : BlkAt s.mem (n₀ + 1) (Libc.CtypeTab.cell false .cls 0))
    (hT : BlkAt s.mem n₀ (Libc.CtypeTab.table false .cls)) : AccC x n₀ (n₀ + 1) s := by
  have h0 : -1 ≤ x.toInt := by
    simp only [Libc.ctypeDom, Libc.ctypeLow, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hx
    exact hx.1
  have h1 : x.toInt ≤ 255 := by
    simp only [Libc.ctypeDom, Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.2
  have hse : (x.signExtend 64).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have hsz : (Libc.CtypeTab.table false .cls).ty.allocSize = 514 := by decide
  have hz : (ctypeZero false .cls ⟨n₀, 0, []⟩).off.toNat = 2 := rfl
  have hd : ((⟨n₀, 0, []⟩ : Ptr).add ((x.toInt - Libc.ctypeLow false).toNat * 2)).off.toNat =
      (x.toInt + 1).toNat * 2 := by
    simp [Ptr.add, Libc.ctypeLow] <;> omega
  have hCm : (s.mem.meta? (n₀ + 1)).isSome = true := by obtain ⟨k, hk, -⟩ := hC; simp [hk]
  have hTm : (s.mem.meta? n₀).isSome = true := by obtain ⟨k, hk, -⟩ := hT; simp [hk]
  refine ⟨hg, hCm, hC.accessOK rfl (show n₀ + 1 ≠ 0 by omega) (fun h => nomatch h) (Nat.le_refl 8)
    (by decide) (by decide) (Nat.zero_mod 8), hTm, ?_,
    hT.accessOK rfl (show n₀ ≠ 0 by omega) (fun h => nomatch h) (by rw [hd, hsz]; omega) (by decide)
      (by decide) (by rw [hd]; omega)⟩
  obtain ⟨kT, hkT, hsT, -⟩ := hT
  refine ⟨show n₀ ≠ 0 by omega, kT, hkT, ?_⟩
  rw [hz, hsT, hsz, hse]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **After `initModule` of `isal`'s linked module**, from a memory of `n₀ > 0` blocks: the
caller's facts on the cell and the class table (`AccC`), for every argument of the domain, from
the blocks' records (`st_initModule_ctypeCell`, `st_initModule_clsTable`, `accC_of_blkAt`). -/
theorem isal_init_accC (hm : isalLinked.wf = .ok ()) {n₀ : Nat} (hn : 0 < n₀) :
    Sound.ST (fun s => Sound.InitBase s ∧ s.mem.blocks.size = n₀) (initModule isalLinked)
      (fun _ s => ∀ x : BitVec 32, Libc.ctypeDom {} x.toInt = true → AccC x n₀ (n₀ + 1) s) :=
  (st_and (st_initModule_ctypeCell hm isal_table isal_cell hn)
    (st_initModule_clsTable hm isal_table n₀)).post
    fun _ _ ⟨⟨hg, hC, _⟩, _, hT, _⟩ _ hx => accC_of_blkAt hn hx hg hC hT

/-- `isal`'s entry gives `%0` no root: an integer, and no attribute asks for one. -/
theorem isal_rootsNeeded (x : BitVec 32) :
    rootsNeeded {} isalMod.f0 {} [.int 32 (.val x)] = false := by
  root_simp

/-- Entering `isal` keeps `StG.accessFree`: its activation restricts nothing. -/
theorem isal_accessFree_enter (s : St) (h : s.accessFree = true) :
    (enterSt {} 0 (isalMod.f0.attrs.meet {}) s).accessFree = true := by
  have hm : ((isalMod.f0.attrs.meet {}).act s.mem.blocks.size).mem = .readwrite :=
    (rfl : _ = ((isalMod.f0.attrs.meet {}).act 0).mem).trans (by decide +kernel)
  have he : ((isalMod.f0.attrs.meet {}).act s.mem.blocks.size).errnomem = .readwrite :=
    (rfl : _ = ((isalMod.f0.attrs.meet {}).act 0).errnomem).trans (by decide +kernel)
  have hq : ∀ m : Mem, HeapReg.quiet m = true := fun _ => rfl
  simp only [StG.accessFree, hq, Bool.true_and] at h
  show (HeapReg.quiet (pushMem {} 0 s.mem) && (!s.tagged &&
    ((isalMod.f0.attrs.meet {}).act s.mem.blocks.size :: s.acts).all (·.mem == .readwrite) &&
    (s.addrs.errno.isNone ||
      ((isalMod.f0.attrs.meet {}).act s.mem.blocks.size :: s.acts).all
        (·.errnomem == .readwrite)))) = true
  simp only [hq, Bool.true_and, List.all_cons, hm, he, beq_self_eq_true]
  exact h

/-- The entry, run from the caller state `s₀`: inside the call, the caller's facts on the cell and
the table kept (the entry pushes a frame and an activation; it adds no block). -/
theorem isal_enter_invC (x : BitVec 32) (bT bC : BlockId) (s₀ : St) (hf : s₀.accessFree = true)
    (hA : AccC x bT bC s₀) : InvC s₀ x bT bC (enterSt {} 0 (isalMod.f0.attrs.meet {}) s₀) := by
  have hm : (enterSt {} 0 (isalMod.f0.attrs.meet {}) s₀).mem.blocks = s₀.mem.blocks := rfl
  have hmeta : ∀ c, (enterSt {} 0 (isalMod.f0.attrs.meet {}) s₀).mem.meta? c = s₀.mem.meta? c :=
    fun c => by simp only [Mem.meta?, hm]
  have hg : (globOf (enterSt {} 0 (isalMod.f0.attrs.meet {}) s₀).mem).blocks =
      (globOf s₀.mem).blocks := globOf_blocks_congr hm
  have hk : InCallKept 0 s₀ (enterSt {} 0 (isalMod.f0.attrs.meet {}) s₀) := by
    have := InCallR.enter {} 0 isalMod.f0 {} [.int 32 (.val x)] s₀
    rw [enterR_of_unrooted s₀ (isal_rootsNeeded x)] at this
    exact ⟨this, enterSt_topFrameEmpty {} 0 _ s₀, hm, rfl⟩
  refine ⟨LLVM2Lean.IR.Own.InCallKept.inCallG hk, isal_accessFree_enter s₀ hf, hA.cell,
    by rw [hmeta]; exact hA.cellMeta, ?_, by rw [hmeta]; exact hA.tblMeta, ?_, ?_⟩
  · have hc := hA.cellAcc; unfold AccessOK at hc ⊢; rw [hg]; exact hc
  · unfold RoomZ; simp only [hmeta]; exact hA.room
  · have he := hA.entAcc; unfold AccessOK at he ⊢; rw [hg]; exact he

/-- **`isal`, called**, total: from a caller state `s₀` where `isal` is not active and no
activation restricts an access (`StG.accessFree`), with the cell and the class table as `AccC`
places them and owned at any permissions, on an argument `x` of the domain `[-1, 255]`, the call
returns a value nonzero exactly when `x` is alphabetic (`isal_ret`), the caller's stack and blocks
kept (`KeptG`) and the two blocks' bytes unchanged; no run has UB or diverges. -/
theorem isal_call (x : BitVec 32) (hx : Libc.ctypeDom {} x.toInt = true) (bT bC : BlockId)
    (π π' : Perm) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} isalLinked ⟨.fn 0, [.int 32 (.val x)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.accessFree = true ∧ AccC x bT bC s) ∧
        (ownArr ⟨bC, 0, []⟩ π (cellBytes bT) ∗ ownInts 16 ⟨bT, 0, []⟩ π' (clsEntries false)) r)
      (fun w _ s _ r => ((∃ v : BitVec 32, w = .ret (.int 32 (.val v)) ∧
          (v ≠ 0 ↔ ctypeIn .alpha x.toInt = true)) ∧ KeptG s₀ s) ∧
        (ownArr ⟨bC, 0, []⟩ π (cellBytes bT) ∗ ownInts 16 ⟨bT, 0, []⟩ π' (clsEntries false)) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hf0 : isalLinked.funcs[0]? = some isalMod.f0 := isalMod.get_f0
  refine ltripleL_call_fn hf0 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.int 32 (.val x)] ∧ InvC s₀ x bT bC s ∧
        (ownArr ⟨bC, 0, []⟩ π (cellBytes bT) ∗ ownInts 16 ⟨bT, 0, []⟩ π' (clsEntries false)) r)
    ((ltripleL_enterFn {} isalLinked 0 [.int 32 (.val x)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.int 32 (.val x)] ∧ InvC s₀ x bT bC s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
      (ownArr ⟨bC, 0, []⟩ π (cellBytes bT) ∗ ownInts 16 ⟨bT, 0, []⟩ π' (clsEntries false))).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hf, hA⟩ => ?_⟩
    subst hs
    refine (Spec.enterFnR hf0 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (Or.inl rfl) (.nil _ _), trivial, ?_, ?_⟩
    · rw [enterR_of_unrooted s (isal_rootsNeeded x)]
    · rw [enterR_of_unrooted s (isal_rootsNeeded x)]
      exact isal_enter_invC x bT bC s hf hA
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact (isal_body s₀ x hx bT bC π π').post
      fun _ _ _ _ _ ⟨⟨hw, hk⟩, hr⟩ => ⟨⟨⟨_, hw, isal_ret hx⟩, hk⟩, hr⟩

/-- **`isal` end to end, from the linked module's initial state**: `initModule` of the linked
module leaves the cell (block `n₀ + 1`, at global 1) and the class table (block `n₀`) owned in full
together (`isal_init_sep`), which is the owned part of `isal_call`'s precondition at `bT = n₀`,
`bC = n₀ + 1`, and the caller's facts on them (`AccC`, `isal_init_accC`); from a caller state with
those resources and facts, the call answers whether `x` is alphabetic, on `[-1, 255]`. `AccC` at
the caller state stays a hypothesis of the call: no lemma chains `initModule`'s state triple with
the call's, and a step between them may hide a block (`AccessOK`). -/
theorem isal_end_to_end (hm : isalLinked.wf = .ok ()) {n₀ : Nat} (hn : 0 < n₀) :
    Sound.ST (fun s => Sound.InitBase s ∧ s.mem.blocks.size = n₀) (initModule isalLinked)
      (fun _ s => (s.addrs.globals[1]? = some ⟨n₀ + 1, 0, []⟩ ∧
        own (ownArr ⟨n₀ + 1, 0, []⟩ Perm.full (cellBytes n₀) ∗
          ownInts 16 ⟨n₀, 0, []⟩ Perm.full (clsEntries false)) s.mem) ∧
        ∀ x : BitVec 32, Libc.ctypeDom {} x.toInt = true → AccC x n₀ (n₀ + 1) s) ∧
    ∀ (x : BitVec 32), Libc.ctypeDom {} x.toInt = true → ∀ (tys : List Ty) (s₀ : St),
    LTriple stL (Module.call {} isalLinked ⟨.fn 0, [.int 32 (.val x)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.accessFree = true ∧ AccC x n₀ (n₀ + 1) s) ∧
        (ownArr ⟨n₀ + 1, 0, []⟩ Perm.full (cellBytes n₀) ∗
          ownInts 16 ⟨n₀, 0, []⟩ Perm.full (clsEntries false)) r)
      (fun w _ s _ r => ((∃ v : BitVec 32, w = .ret (.int 32 (.val v)) ∧
          (v ≠ 0 ↔ ctypeIn .alpha x.toInt = true)) ∧ KeptG s₀ s) ∧
        (ownArr ⟨n₀ + 1, 0, []⟩ Perm.full (cellBytes n₀) ∗
          ownInts 16 ⟨n₀, 0, []⟩ Perm.full (clsEntries false)) r)
      (fun _ _ _ _ => False) DivPost.total :=
  ⟨st_and (isal_init_sep hm hn) (isal_init_accC hm hn),
    fun x hx tys s₀ => isal_call x hx n₀ (n₀ + 1) Perm.full Perm.full tys s₀⟩

/-- **`isal`'s answer**: on an argument of the domain, nonzero exactly when it is alphabetic
(`isal_body`'s value, `isal_ret`). -/
example {x : BitVec 32} (hx : Libc.ctypeDom {} x.toInt = true) :
    (BitVec.setWidth 32 (BitVec.ofInt 16 (Libc.CtypeTab.cls.entry x.toInt) &&& 1024#16) ≠ 0 ↔
      ctypeIn .alpha x.toInt = true) := isal_ret hx

end

end LLVM2Lean.Tests.IR.Own.BuiltinCtype
