import LLVM2Lean.Tests.IR.Sem.EndToEnd

/-!
# Atomics on one thread (docs: memory model and atomic orderings, "Atomic accesses on one thread")

Programs run end to end (`EndToEnd.runText`: parse, elaborate, check, run at the zero oracle):

* an atomic `load` or `store` reads and writes as the plain access does, at every ordering;
* `atomicrmw`: every integer operation, `xchg` on pointers, `fadd`/`fsub` on `double`;
* `cmpxchg`: success and failure (the result pair, the write only on success), `weak` at the zero
  oracle (no spurious failure), pointers into one block, pointers compared as `icmp eq` compares
  them across blocks and with null (lazy initialisation), a label address (UB) and an
  `unnamed_addr` constant (`unsupported`), as `icmp`; `ptrCmpxchgEq` agrees with `ptrIcmp`'s
  checks on every memory (`ptrCmpxchgEq_ub`, `ptrCmpxchgEq_addr`);
* `fence` does nothing;
* the UB and `unsupported` answers: `nosync` with an ordering that may synchronise, a
  read-modify-write on read-only memory, a misaligned `cmpxchg`, a comparison with poison.
-/

namespace LLVM2Lean.Tests.IR.Sem.Atomic

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.EndToEnd

def prog (body : String) (pre : String := "") : String :=
  pre ++ "\ndefine i32 @main() {\n  %p = alloca [4 x i32], align 16\n" ++ body ++ "\n}"

/-! ## Loads and stores -/

#guard result (runText (prog "
  store atomic i32 7, ptr %p seq_cst, align 4
  %a = load atomic i32, ptr %p acquire, align 4
  store atomic i32 %a, ptr %p release, align 4
  %b = load atomic i32, ptr %p syncscope(\"singlethread\") monotonic, align 4
  %c = load atomic i32, ptr %p unordered, align 4
  %s = add i32 %b, %c
  ret i32 %s") "main") == "14"

/-! ## `atomicrmw`: the value read is the result, the operation's value is written -/

/-- `atomicrmw op` from `init` with operand `v`: the old value returned, then the new one. -/
def rmw (op : String) (init v : Int) (ret : String) : String := prog s!"
  store i32 {init}, ptr %p, align 4
  %o = atomicrmw {op} ptr %p, i32 {v} seq_cst
  %n = load i32, ptr %p, align 4
  ret i32 {ret}"

#guard result (runText (rmw "add" 10 5 "%o") "main") == "10"
#guard result (runText (rmw "add" 10 5 "%n") "main") == "15"
#guard result (runText (rmw "sub" 10 3 "%n") "main") == "7"
#guard result (runText (rmw "and" 12 10 "%n") "main") == "8"
#guard result (runText (rmw "nand" 12 10 "%n") "main") == "-9"
#guard result (runText (rmw "or" 12 3 "%n") "main") == "15"
#guard result (runText (rmw "xor" 12 10 "%n") "main") == "6"
#guard result (runText (rmw "xchg" 12 10 "%n") "main") == "10"
#guard result (runText (rmw "max" (-1) 3 "%n") "main") == "3"
#guard result (runText (rmw "min" (-1) 3 "%n") "main") == "-1"
#guard result (runText (rmw "umax" (-1) 3 "%n") "main") == "-1"
#guard result (runText (rmw "umin" (-1) 3 "%n") "main") == "3"
-- `uinc_wrap`: `*p u>= v ? 0 : *p + 1`
#guard result (runText (rmw "uinc_wrap" 5 5 "%n") "main") == "0"
#guard result (runText (rmw "uinc_wrap" 4 5 "%n") "main") == "5"
-- `udec_wrap`: `*p == 0 || *p u> v ? v : *p - 1`
#guard result (runText (rmw "udec_wrap" 0 9 "%n") "main") == "9"
#guard result (runText (rmw "udec_wrap" 10 9 "%n") "main") == "9"
#guard result (runText (rmw "udec_wrap" 4 9 "%n") "main") == "3"
-- `usub_cond`: `*p u>= v ? *p - v : *p`; `usub_sat`: `*p u>= v ? *p - v : 0`
#guard result (runText (rmw "usub_cond" 9 10 "%n") "main") == "9"
#guard result (runText (rmw "usub_cond" 12 10 "%n") "main") == "2"
#guard result (runText (rmw "usub_sat" 9 10 "%n") "main") == "0"
#guard result (runText (rmw "usub_sat" 12 10 "%n") "main") == "2"

/- `fadd` and `fsub` on `double`: `1.5 + 2.25 - 0.75 = 3`. -/
#guard result (runText (prog "
  store double 1.5, ptr %p, align 8
  %a = atomicrmw fadd ptr %p, double 2.25 monotonic
  %b = atomicrmw fsub ptr %p, double 0.75 acq_rel, align 8
  %n = load double, ptr %p, align 8
  %i = fptosi double %n to i32
  %j = fptosi double %b to i32
  %s = mul i32 %i, 10
  %r = add i32 %s, %j
  ret i32 %r") "main") == "33"

/- `xchg` on pointers: the old pointer comes back and the new one is stored. -/
#guard result (runText (prog "
  %q = alloca ptr, align 8
  %e = getelementptr i32, ptr %p, i64 2
  store i32 42, ptr %e, align 4
  store ptr %p, ptr %q, align 8
  %old = atomicrmw xchg ptr %q, ptr %e seq_cst
  %new = load ptr, ptr %q, align 8
  %v = load i32, ptr %new, align 4
  store i32 1, ptr %old, align 4
  %w = load i32, ptr %p, align 4
  %r = add i32 %v, %w
  ret i32 %r") "main") == "43"

/-! ## `cmpxchg` -/

/- Success then failure: `{5, 1}` then `{7, 0}`, memory `7`. -/
#guard result (runText (prog "
  store i32 5, ptr %p, align 4
  %r1 = cmpxchg ptr %p, i32 5, i32 7 seq_cst seq_cst
  %r2 = cmpxchg ptr %p, i32 5, i32 9 acquire monotonic
  %o1 = extractvalue { i32, i1 } %r1, 0
  %k1 = extractvalue { i32, i1 } %r1, 1
  %o2 = extractvalue { i32, i1 } %r2, 0
  %k2 = extractvalue { i32, i1 } %r2, 1
  %n = load i32, ptr %p, align 4
  %z1 = zext i1 %k1 to i32
  %z2 = zext i1 %k2 to i32
  %a = mul i32 %o1, 1000
  %b = mul i32 %o2, 100
  %c = mul i32 %z1, 10
  %s1 = add i32 %a, %b
  %s2 = add i32 %s1, %c
  %s3 = add i32 %s2, %z2
  %s4 = mul i32 %s3, 10
  %s5 = add i32 %s4, %n
  ret i32 %s5") "main") == "57107"

/- A `weak` `cmpxchg` at the zero oracle does not fail spuriously. -/
#guard result (runText (prog "
  store i32 5, ptr %p, align 4
  %r = cmpxchg weak ptr %p, i32 5, i32 6 monotonic monotonic
  %n = load i32, ptr %p, align 4
  ret i32 %n") "main") == "6"

/- Pointers into one block compare by offset. -/
#guard result (runText (prog "
  %q = alloca ptr, align 8
  %e = getelementptr i32, ptr %p, i64 1
  store ptr %p, ptr %q, align 8
  %r1 = cmpxchg ptr %q, ptr %e, ptr null seq_cst seq_cst
  %r2 = cmpxchg ptr %q, ptr %p, ptr %e seq_cst seq_cst
  %k1 = extractvalue { ptr, i1 } %r1, 1
  %k2 = extractvalue { ptr, i1 } %r2, 1
  %n = load ptr, ptr %q, align 8
  %c = icmp eq ptr %n, %e
  %z1 = zext i1 %k1 to i32
  %z2 = zext i1 %k2 to i32
  %z3 = zext i1 %c to i32
  %a = mul i32 %z1, 100
  %b = mul i32 %z2, 10
  %s = add i32 %a, %b
  %t = add i32 %s, %z3
  ret i32 %t") "main") == "11"

/- Pointers into different blocks compare by address, as `icmp eq`: `%p` is not `%o`, so the
`cmpxchg` fails and writes nothing (`k = 0`, `%q` still holds `%p`). -/
#guard result (runText (prog "
  %q = alloca ptr, align 8
  %o = alloca i32, align 4
  store ptr %p, ptr %q, align 8
  %r = cmpxchg ptr %q, ptr %o, ptr null seq_cst seq_cst
  %k = extractvalue { ptr, i1 } %r, 1
  %n = load ptr, ptr %q, align 8
  %c = icmp eq ptr %n, %p
  %z1 = zext i1 %k to i32
  %z2 = zext i1 %c to i32
  %a = mul i32 %z2, 10
  %s = add i32 %a, %z1
  ret i32 %s") "main") == "10"

/- A pointer into a block against null: the addresses differ (native 0). -/
#guard result (runText "
define i32 @main() {
  %x = alloca i32, align 4
  %g = alloca ptr, align 8
  store ptr %x, ptr %g, align 8
  %r = cmpxchg ptr %g, ptr null, ptr %x seq_cst seq_cst, align 8
  %ok = extractvalue { ptr, i1 } %r, 1
  %z = zext i1 %ok to i32
  ret i32 %z
}" "main") == "0"

/- Lazy initialisation (native 7): the first `compare_exchange(nullptr, a)`
succeeds, the second fails, the global points at `%a`. -/
#guard result (runText "
@g = global ptr null, align 8
define i32 @main() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %r1 = cmpxchg ptr @g, ptr null, ptr %a seq_cst seq_cst, align 8
  %r2 = cmpxchg ptr @g, ptr null, ptr %b seq_cst seq_cst, align 8
  %p = load ptr, ptr @g, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}" "main") == "7"

/- A label address compared with a pointer other than null is UB, as for `icmp`. -/
#guard result (runText "
define i32 @main() {
entry:
  %s = alloca ptr, align 8
  store ptr blockaddress(@main, %a), ptr %s, align 8
  %r = cmpxchg ptr %s, ptr blockaddress(@main, %a), ptr blockaddress(@main, %b) seq_cst seq_cst, align 8
  %ok = extractvalue { ptr, i1 } %r, 1
  %t = load ptr, ptr %s, align 8
  indirectbr ptr %t, [label %a, label %b]
a:
  ret i32 1
b:
  %z = zext i1 %ok to i32
  %w = add i32 %z, 10
  ret i32 %w
}" "main") == "ub"

/- The address of an `unnamed_addr` constant compared with a pointer other than null is
`unsupported`, as for `icmp`. -/
#guard (result (runText "
@c = private unnamed_addr constant i32 5, align 4
define i32 @main() {
  %s = alloca ptr, align 8
  store ptr @c, ptr %s, align 8
  %r = cmpxchg ptr %s, ptr @c, ptr null seq_cst seq_cst, align 8
  %ok = extractvalue { ptr, i1 } %r, 1
  %z = zext i1 %ok to i32
  ret i32 %z
}" "main")).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"

/-! ## `cmpxchg`'s pointer comparison is `icmp`'s

On every memory, through the records `Mem.rmw` passes (`Mem.fixedOf`): UB where `ptrIcmp` is UB
(`labelCmpUB`), and where neither throws and both addresses are defined, the comparison is
`icmp eq`'s. -/

theorem recLabelOff?_fixedOf (m : Mem) (a : PPtr) : recLabelOff? m.fixedOf a = a.labelOff? m := by
  cases a <;> simp [recLabelOff?, PPtr.labelOff?, recLabel_fixedOf]

theorem recUnnamedPtr_fixedOf (m : Mem) (a : PPtr) :
    recUnnamedPtr m.fixedOf a = (match a with | .val q => m.unnamedAt q.blk | _ => false) := by
  cases a <;> simp [recUnnamedPtr, recUnnamed_fixedOf]

/-- **UB where `icmp` is UB**: a label address compared with a pointer other than null. -/
theorem ptrCmpxchgEq_ub (m : Mem) (a b : PPtr) (h : labelCmpUB m a b = true) :
    ∃ w, ptrCmpxchgEq m.fixedOf a b = .error (.ub w) := by
  have h' : (((recLabelOff? m.fixedOf a).isSome && !recIsNull m.fixedOf b) ||
      ((recLabelOff? m.fixedOf b).isSome && !recIsNull m.fixedOf a)) = true := by
    simpa only [labelCmpUB, recIsNull, recLabelOff?_fixedOf, recAddr?_fixedOf, bne] using h
  exact ⟨_, by unfold ptrCmpxchgEq; rw [ite_eq_left h']⟩

/-- **`icmp eq`'s answer where both are defined**: with no label address and no `unnamed_addr`
block involved, no `inrange` window, and both addresses defined, `cmpxchg` compares the addresses
`ptrIcmp .eq` compares. -/
theorem ptrCmpxchgEq_addr (m : Mem) (a b : PPtr) (x y : BitVec 64)
    (hl : recLabelOff? m.fixedOf a = none) (hl' : recLabelOff? m.fixedOf b = none)
    (hu : recUnnamedPtr m.fixedOf a = false) (hu' : recUnnamedPtr m.fixedOf b = false)
    (hi : a.inrFree = true) (hi' : b.inrFree = true) (ha : a.addr? m = some x)
    (hb : b.addr? m = some y) :
    ptrCmpxchgEq m.fixedOf a b = .ok (x == y) := by
  rw [← recAddr?_fixedOf] at ha hb
  simp [ptrCmpxchgEq, recIsNull, hl, hl', hu, hu', hi, hi', ha, hb]

/-! ## `fence` -/

#guard result (runText (prog "
  store i32 3, ptr %p, align 4
  fence acquire
  fence release
  fence acq_rel
  fence syncscope(\"singlethread\") seq_cst
  %n = load i32, ptr %p, align 4
  ret i32 %n") "main") == "3"

/-! ## UB and `unsupported` -/

/-- An ordering that may synchronise in a `nosync` function, in a module that cannot run another
thread: defined, since nothing synchronises on one thread; `LLVM2Lean/Tests/IR/Sem/AtomicSync.lean` has the
module that may (`unsupported`). -/
def nosyncProg (inst : String) : String := "
define internal i32 @g(ptr %p) nosync {
  " ++ inst ++ "
  ret i32 0
}
define i32 @main() {
  %p = alloca i32, align 4
  store i32 0, ptr %p, align 4
  %r = call i32 @g(ptr %p)
  ret i32 %r
}"

#guard result (runText (nosyncProg "%x = load atomic i32, ptr %p acquire, align 4") "main") == "0"
#guard result (runText (nosyncProg "store atomic i32 1, ptr %p release, align 4") "main") == "0"
#guard result (runText (nosyncProg "%x = atomicrmw add ptr %p, i32 1 seq_cst") "main") == "0"
#guard result (runText (nosyncProg "%x = cmpxchg ptr %p, i32 0, i32 1 acq_rel monotonic") "main") == "0"
#guard result (runText (nosyncProg "fence seq_cst") "main") == "0"
#guard result (runText (nosyncProg "%x = load atomic i32, ptr %p monotonic, align 4") "main") == "0"
#guard result (runText (nosyncProg "%x = atomicrmw add ptr %p, i32 1 monotonic") "main") == "0"
#guard result (runText (nosyncProg "fence syncscope(\"singlethread\") seq_cst") "main") == "0"

/- A failed `cmpxchg` on read-only memory is a load, defined (`LangRef c46feed:12711-12713`); one
that succeeds writes, and is UB there. -/
#guard result (runText (prog "
  %r = cmpxchg ptr @k, i32 0, i32 1 monotonic monotonic
  ret i32 0" "@k = constant i32 5, align 4") "main") == "0"
#guard result (runText (prog "
  %r = cmpxchg ptr @k, i32 5, i32 1 monotonic monotonic
  ret i32 0" "@k = constant i32 5, align 4") "main") == "ub"
#guard result (runText (prog "
  %r = atomicrmw or ptr @k, i32 0 monotonic
  ret i32 0" "@k = constant i32 5, align 4") "main") == "ub"
/- An atomic load of read-only memory is a load. -/
#guard result (runText (prog "
  %r = load atomic i32, ptr @k seq_cst, align 4
  ret i32 %r" "@k = constant i32 5, align 4") "main") == "5"

/- A `cmpxchg` through a pointer not aligned to the operand's size is UB, whatever its `align`. -/
#guard result (runText (prog "
  %e = getelementptr i8, ptr %p, i64 2
  %r = cmpxchg ptr %e, i32 0, i32 1 monotonic monotonic, align 2
  ret i32 0") "main") == "ub"
/- `atomicrmw` has no such rule: an `align 2` access at offset 2 is defined. -/
#guard result (runText (prog "
  %e = getelementptr i8, ptr %p, i64 2
  store i32 0, ptr %e, align 2
  %r = atomicrmw add ptr %e, i32 1 monotonic, align 2
  %n = load i32, ptr %e, align 2
  ret i32 %n") "main") == "1"

/- A comparison with poison (uninitialised memory) is `unsupported`. -/
#guard (result (runText (prog "
  %r = cmpxchg ptr %p, i32 0, i32 1 monotonic monotonic
  ret i32 0") "main")).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"


/- An integer `atomicrmw` on poison stores poison: the loaded value is poison, so branching on it
is UB. -/
#guard result (runText (prog "
  %o = atomicrmw add ptr %p, i32 1 monotonic
  %n = load i32, ptr %p, align 4
  %c = icmp eq i32 %n, 0
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2") "main") == "ub"

/- A volatile atomic runs as the atomic one (with a `sideeffect` event). -/
#guard result (runText (prog "
  %r = atomicrmw volatile add ptr %p, i32 1 monotonic
  ret i32 0") "main") == "0"

end LLVM2Lean.Tests.IR.Sem.Atomic
