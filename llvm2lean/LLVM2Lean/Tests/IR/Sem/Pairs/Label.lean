import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# UB/control pairs: label addresses

A label address (`blockaddress`) "only has defined behavior when used as an operand to the
`indirectbr` or for comparisons against null. Pointer equality tests between label addresses
results in undefined behavior", and it "may be passed around as an opaque pointer sized value as
long as the bits are not inspected" (LangRef `blockaddress`, `LangRef c46feed:5620-5627`).
LLVM relies on it: `opt -O2` merges unreachable labels into one constant (`inttoptr (i32 1 to
ptr)`), so a comparison of two of them becomes true. llubi compares the addresses and agrees with
the old, defined reading, so the differential corpus cannot see these: only these pairs pin them.

llubi 23.1.3 `--deterministic`: UB sides `label_dead_eq` ret 2, `label_live_eq` ret 4,
`label_global_eq` ret 2, `label_load_int` ret 1; controls ret 2, 3, 2, 2; `label_ptrtoint` ret 1,
`label_gep_eq` ret 2, `label_roundtrip` ret 7: the semantics answers `unsupported`, UB and `unsupported`
(ledger row R38, step 1).
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.Label

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-- Two unreachable label addresses compared; the control compares one with null. -/
def deadEq : Pair := ⟨include_str "label_dead_eq.ub.ll", include_str "label_dead_eq.ok.ll"⟩
#guard ubWith "icmp of a label address (blockaddress) with a pointer other than null" deadEq.ub
#guard verdict deadEq.ok == .ret 2

/-- Two reachable label addresses compared, then `indirectbr`; the control compares with null. -/
def liveEq : Pair := ⟨include_str "label_live_eq.ub.ll", include_str "label_live_eq.ok.ll"⟩
#guard ubWith "icmp of a label address" liveEq.ub
#guard verdict liveEq.ok == .ret 3

/-- A label address loaded from a table and compared with a data pointer; the control branches
through it. -/
def globalEq : Pair := ⟨include_str "label_global_eq.ub.ll", include_str "label_global_eq.ok.ll"⟩
#guard ubWith "icmp of a label address" globalEq.ub
#guard verdict globalEq.ok == .ret 2

/-- A label address's bytes loaded as an integer: their bits are no value the semantics gives (a
label's are not to be inspected, `LangRef c46feed:5620-5627`), so the load is `unsupported`
(`Mem.loadU`, `Mem.addrRead`), no longer poison and a UB branch; the control loads them as a
pointer. -/
def loadInt : Pair := ⟨include_str "label_load_int.ub.ll", include_str "label_load_int.ok.ll"⟩
#guard verdict loadInt.ub == .unsupported (match Mem.addrRead with | .unsupported m => m | _ => "")
#guard verdict loadInt.ok == .ret 2

/-! ## Inspecting a label's bits: `unsupported`

LangRef lists a label address's defined uses, and inspecting its bits is not one, so doing so is UB
(ledger row R38, step 1; llubi converts a label address as any pointer and runs these). The
semantics does not follow the bits to what inspects them: `ptrtoint` and `ptrtoaddr` of a label
address are `unsupported`, the round trip LangRef allows included (docs: readings of LangRef,
"Inspecting a label address"). A pointer computed from a label by `getelementptr` and compared with
a pointer other than null is UB as the label address is (`labelCmpUB`; `-O2` folds it). -/

/-- The verdict is the refusal of a label address's conversion (`castVal`). -/
private def labelBits (m : String) : Bool :=
  match verdict m with
  | .unsupported msg => msg.startsWith "ptrtoint/ptrtoaddr of a label address"
  | _ => false

-- llubi: 1 (it aligns the label's block: the low bit is clear).
#guard labelBits (include_str "label_ptrtoint.ll")
-- llubi: 2; `-O2`: 1.
#guard ubWith "icmp of a label address" (include_str "label_gep_eq.ll")
-- After InstCombine: a comparison of the two label addresses, UB as `label_dead_eq` is.
#guard ubWith "icmp of a label address" (include_str "label_gep_eq.instcombine.ll")
-- The `ptrtoint` → `inttoptr` → `indirectbr` round trip LangRef allows (llubi: 7): `unsupported`
-- until the semantics follows the bits.
#guard labelBits (include_str "label_roundtrip.ll")

end LLVM2Lean.Tests.IR.Sem.Pairs.Label
