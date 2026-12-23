import Interp

/-!
# Tests of `llvm2lean-run`'s default run, exact (`Interp.lean`; `IR/AliasMd/Tiers.lean`)

* **The litmus files** (`aliasmd/*.ll`, `aliasmd/expected.tsv`: each file's verdict in the
  default run, with every kind but `!tbaa` answering `unsupported` when it runs, its verdict once
  every kind is judged, and in the relaxed run, with the tier and LangRef's lines):
  `runFileExact` gives each file's `exact` column and `runFile` its `relaxed` column. One relaxed
  verdict differs from the file's: `scoped_disjoint_domain.ll` writes its scope domains in the
  format of LangRef's pin, which the front end's verifier rejects as LLVM 23.1.3's does (`elab`),
  where the column records the pin's reading.
* **The UB pairs** (`AACls.ubPair`; LangRef c46feed:7598-7600 read as every pair of memory
  accesses, loads included): two loads or stores whose tags are `noalias` on a common byte are UB,
  whichever wrote last: two stores, two loads, a load of a dead `alloca`, one `alloca` over two
  lifetimes (one object, c46feed:24661-24672), a load after an untagged write or after a loop's
  later store. LICM acts on two stores (`corpus/llvm-readings/c78-tbaa-two-stores.ll`), so C++
  storage reuse that changes the bytes' type is UB too. These files moved from `unsupported` to
  `ub` in this release: `tbaa_store_over_store`, `tbaa_two_loads`, `tbaa_war_loop`,
  `tbaa_dead_read`, `tbaa_lifetime_between`, `tbaa_untagged_store_between`,
  `tbaa_untagged_memcpy_between`, and the `across` runs with a built-in or an untagged store
  between. A pair with a call's access (`tbaa_tagged_memcpy_conflict`) stays `unsupported`.
* **The verdict's order**: a pending or a terminal violation, then a base UB or a UB pair, is UB
  (the run goes on after either); a terminal violation then a return or an `exit` is
  `unsupported`; a UB pair's standard output stops at its step.
* **The last writes**: an environment function between the store and the load keeps the store as
  the last write (its bytes unchanged), and the UB names it; a built-in between them bumps the
  epoch, and the UB is the pair's alone; a store in a callee and a load in the caller is UB.
* **The `alias` object**, the adequacy count (`runExactP`), the exact `noalias` check, the
  threaded and launched modules with a statement to judge (`unsupported`, verdict `module`) and
  without one, `--assumptions`' `alias_table` and note, `prepare` with and without `exact`, and the
  command line: exact by default, `--relaxed` for the relaxed run, `--exact` accepted.
-/

namespace LLVM2Lean.Tests.InterpCli.AliasMd

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Interp

def l_access_group_inert : String := include_str "aliasmd/access_group_inert.ll"
def l_access_group_parallel : String := include_str "aliasmd/access_group_parallel.ll"
def l_base_ub_first : String := include_str "aliasmd/base_ub_first.ll"
def l_errno_tbaa_inert : String := include_str "aliasmd/errno_tbaa_inert.ll"
def l_pending_then_ub : String := include_str "aliasmd/pending_then_ub.ll"
def l_scoped_disjoint_domain : String := include_str "aliasmd/scoped_disjoint_domain.ll"
def l_scoped_ub : String := include_str "aliasmd/scoped_ub.ll"
def l_scoped_vacuous : String := include_str "aliasmd/scoped_vacuous.ll"
def l_tbaa_atomic_ub : String := include_str "aliasmd/tbaa_atomic_ub.ll"
def l_tbaa_atomicrmw : String := include_str "aliasmd/tbaa_atomicrmw.ll"
def l_tbaa_call_other : String := include_str "aliasmd/tbaa_call_other.ll"
def l_tbaa_char_reads_int : String := include_str "aliasmd/tbaa_char_reads_int.ll"
def l_tbaa_char_store_int_load : String := include_str "aliasmd/tbaa_char_store_int_load.ll"
def l_tbaa_const_flag_unwritten : String := include_str "aliasmd/tbaa_const_flag_unwritten.ll"
def l_tbaa_const_flag_written : String := include_str "aliasmd/tbaa_const_flag_written.ll"
def l_tbaa_dead_read : String := include_str "aliasmd/tbaa_dead_read.ll"
def l_tbaa_different_roots : String := include_str "aliasmd/tbaa_different_roots.ll"
def l_tbaa_equal_offsets_choice : String := include_str "aliasmd/tbaa_equal_offsets_choice.ll"
def l_tbaa_interior_char : String := include_str "aliasmd/tbaa_interior_char.ll"
def l_tbaa_lifetime_between : String := include_str "aliasmd/tbaa_lifetime_between.ll"
def l_tbaa_malloc_reuse : String := include_str "aliasmd/tbaa_malloc_reuse.ll"
def l_tbaa_new_format : String := include_str "aliasmd/tbaa_new_format.ll"
def l_tbaa_partial_overlap_ub : String := include_str "aliasmd/tbaa_partial_overlap_ub.ll"
def l_tbaa_rreads_ub : String := include_str "aliasmd/tbaa_rreads_ub.ll"
def l_tbaa_same_type : String := include_str "aliasmd/tbaa_same_type.ll"
def l_tbaa_scalar_format_same_name : String := include_str "aliasmd/tbaa_scalar_format_same_name.ll"
def l_tbaa_scalar_format_ub : String := include_str "aliasmd/tbaa_scalar_format_ub.ll"
def l_tbaa_store_over_store : String := include_str "aliasmd/tbaa_store_over_store.ll"
def l_tbaa_struct_field_ub : String := include_str "aliasmd/tbaa_struct_field_ub.ll"
def l_tbaa_struct_gap_read : String := include_str "aliasmd/tbaa_struct_gap_read.ll"
def l_tbaa_struct_gaps : String := include_str "aliasmd/tbaa_struct_gaps.ll"
def l_tbaa_struct_nogaps : String := include_str "aliasmd/tbaa_struct_nogaps.ll"
def l_tbaa_struct_vs_scalar : String := include_str "aliasmd/tbaa_struct_vs_scalar.ll"
def l_tbaa_tagged_memcpy_clean : String := include_str "aliasmd/tbaa_tagged_memcpy_clean.ll"
def l_tbaa_tagged_memcpy_conflict : String := include_str "aliasmd/tbaa_tagged_memcpy_conflict.ll"
def l_tbaa_two_loads : String := include_str "aliasmd/tbaa_two_loads.ll"
def l_tbaa_untagged_memcpy_between : String := include_str "aliasmd/tbaa_untagged_memcpy_between.ll"
def l_tbaa_untagged_store_between : String := include_str "aliasmd/tbaa_untagged_store_between.ll"
def l_tbaa_vtable_char_ub : String := include_str "aliasmd/tbaa_vtable_char_ub.ll"
def l_tbaa_war_loop : String := include_str "aliasmd/tbaa_war_loop.ll"

/-- Each litmus file, its `exact` and `relaxed` columns. -/
def litmus : List (String × String × String × String) := [
  ("access_group_inert", l_access_group_inert, "ret 4", "ret 4"),
  ("access_group_parallel", l_access_group_parallel, "unsupported", "ret 4"),
  ("base_ub_first", l_base_ub_first, "ub", "ub"),
  ("errno_tbaa_inert", l_errno_tbaa_inert, "ret 8", "ret 8"),
  ("pending_then_ub", l_pending_then_ub, "ub", "ret 7"),
  ("scoped_disjoint_domain", l_scoped_disjoint_domain, "unsupported", "unsupported"),
  ("scoped_ub", l_scoped_ub, "unsupported", "ret 1"),
  ("scoped_vacuous", l_scoped_vacuous, "ret 4", "ret 4"),
  ("tbaa_atomic_ub", l_tbaa_atomic_ub, "ub", "ret 7"),
  ("tbaa_atomicrmw", l_tbaa_atomicrmw, "unsupported", "ret 3"),
  ("tbaa_call_other", l_tbaa_call_other, "unsupported", "ret 3"),
  ("tbaa_char_reads_int", l_tbaa_char_reads_int, "ret 4", "ret 4"),
  ("tbaa_char_store_int_load", l_tbaa_char_store_int_load, "ret 5", "ret 5"),
  ("tbaa_const_flag_unwritten", l_tbaa_const_flag_unwritten, "unsupported", "ret 5"),
  ("tbaa_const_flag_written", l_tbaa_const_flag_written, "unsupported", "ret 6"),
  ("tbaa_dead_read", l_tbaa_dead_read, "ub", "ret 0"),
  ("tbaa_different_roots", l_tbaa_different_roots, "ret 9", "ret 9"),
  ("tbaa_equal_offsets_choice", l_tbaa_equal_offsets_choice, "unsupported", "ret 2"),
  ("tbaa_interior_char", l_tbaa_interior_char, "ub", "ret 1"),
  ("tbaa_lifetime_between", l_tbaa_lifetime_between, "ub", "ret 0"),
  ("tbaa_malloc_reuse", l_tbaa_malloc_reuse, "ret 64", "ret 64"),
  ("tbaa_new_format", l_tbaa_new_format, "unsupported", "ret 7"),
  ("tbaa_partial_overlap_ub", l_tbaa_partial_overlap_ub, "ub", "ret 17"),
  ("tbaa_rreads_ub", l_tbaa_rreads_ub, "ub", "ret 7"),
  ("tbaa_same_type", l_tbaa_same_type, "ret 6", "ret 6"),
  ("tbaa_scalar_format_same_name", l_tbaa_scalar_format_same_name, "ub", "ret 7"),
  ("tbaa_scalar_format_ub", l_tbaa_scalar_format_ub, "ub", "ret 7"),
  ("tbaa_store_over_store", l_tbaa_store_over_store, "ub", "ret 64"),
  ("tbaa_struct_field_ub", l_tbaa_struct_field_ub, "ub", "ret 3"),
  ("tbaa_struct_gap_read", l_tbaa_struct_gap_read, "unsupported", "ret 0"),
  ("tbaa_struct_gaps", l_tbaa_struct_gaps, "unsupported", "ret 2"),
  ("tbaa_struct_nogaps", l_tbaa_struct_nogaps, "unsupported", "ret 2"),
  ("tbaa_struct_vs_scalar", l_tbaa_struct_vs_scalar, "ret 3", "ret 3"),
  ("tbaa_tagged_memcpy_clean", l_tbaa_tagged_memcpy_clean, "ret 5", "ret 5"),
  ("tbaa_tagged_memcpy_conflict", l_tbaa_tagged_memcpy_conflict, "unsupported", "ret 5"),
  ("tbaa_two_loads", l_tbaa_two_loads, "ub", "ret 0"),
  ("tbaa_untagged_memcpy_between", l_tbaa_untagged_memcpy_between, "ub", "ret 9"),
  ("tbaa_untagged_store_between", l_tbaa_untagged_store_between, "ub", "ret 2"),
  ("tbaa_vtable_char_ub", l_tbaa_vtable_char_ub, "ub", "ret 0"),
  ("tbaa_war_loop", l_tbaa_war_loop, "ub", "ret 10")]

/-- A record's verdict as the columns write it: `ret N` for a return, else the verdict. -/
def short (r : Record) : String :=
  match r.verdict, r.value with
  | "ret", .num n => s!"ret {n}"
  | v, _ => v

/-- Run `src` as `llvm2lean-run` would (the default run). -/
def runX (src : String) (mode : Mode := .det) : Record :=
  runFileExact 100000 "t.ll" src.toUTF8 mode

/-- Run `src` as `llvm2lean-run --relaxed` would. -/
def runD (src : String) : Record := runFile 100000 "t.ll" src.toUTF8

/-- A member of a JSON object. -/
def jget (j : JVal) (k : String) : Option JVal :=
  match j with
  | .obj fs => fs.lookup k
  | _ => none

/-- The record's `alias` object. -/
def aliasOf (r : Record) : JVal := (r.extra.lookup "alias").getD .null

/-- A field of the `alias` object, rendered. -/
def af (r : Record) (k : String) : String := ((jget (aliasOf r) k).map JVal.render).getD "absent"

/-! ## The litmus files -/

#guard litmus.length == 40
#guard litmus.all fun (_, src, x, _) => short (runX src) == x
#guard litmus.all fun (_, src, _, d) => short (runD src) == d
-- The front end rejects the pin's domain format, in both runs.
#guard (runX l_scoped_disjoint_domain).stage == .elab
-- Each UB is a pair's, and names the load's tag and the store's, or the two accesses' tags.
#guard (runX l_tbaa_rreads_ub).ubMessage.any (·.startsWith "tbaa: a load (tag !11)")
#guard (runX l_tbaa_two_loads).ubMessage.any (·.startsWith "tbaa: an access (tag ")
-- A pair with a call's access (a tagged `memcpy`) stays `unsupported`, naming why.
#guard (runX l_tbaa_tagged_memcpy_conflict).detail.any fun d =>
  (d.splitOn "one of them a call's").length == 2
#guard litmus.all fun (_, src, x, _) =>
  x != "ub" || (runX src).ubMessage.any (·.startsWith "tbaa:") || (runD src).verdict == "ub"
-- The base UB of a step comes before its pairs: the store to the constant ends the run.
#guard (runX l_base_ub_first).ubMessage == (runD l_base_ub_first).ubMessage
-- Every `unsupported` of a run that went on names the alias metadata.
#guard litmus.all fun (_, src, x, _) =>
  let r := runX src
  x != "unsupported" || r.stage != .run || (r.detail.any (·.startsWith "alias metadata:"))

/-! ## The `alias` object -/

#guard af (runX l_tbaa_rreads_ub) "verdict" == "\"ub\""
#guard af (runX l_tbaa_rreads_ub) "judged" == "2"
#guard af (runX l_tbaa_rreads_ub) "ub" ==
  "{\"tier\": \"ub\", \"at\": {\"function\": \"main\", \"block\": 0, \"index\": 2}, \"kind\": \"pair\", \"block\": 5, \"offset\": 0, \"earlier\": \"!10\", \"later\": \"!11\", \"relation\": \"noalias\", \"last_write\": {\"function\": \"main\", \"block\": 0, \"index\": 1}}"
#guard af (runX l_tbaa_two_loads) "verdict" == "\"ub\""
#guard af (runX l_tbaa_struct_gaps) "verdict" == "\"terminal\""
#guard af (runX l_tbaa_char_reads_int) "verdict" == "\"none\"" &&
  af (runX l_tbaa_char_reads_int) "violations" == "0"
#guard af (runX l_tbaa_rreads_ub) "complete" == "true"
-- A module without alias metadata: nothing judged.
#guard af (runX "define i32 @main() {\n  ret i32 3\n}\n") "judged" == "0"
-- `--outcomes`: each sampled run is judged.
#guard ((runX l_tbaa_rreads_ub (.outcomes 2)).outcomes.getD []).map (·.2) ==
  [["det", "oseed:1", "oseed:2"]]

/-! ## The verdict's order -/

def tbaaMd : String := "!0 = !{!\"Simple C/C++ TBAA\"}
!1 = !{!\"omnipotent char\", !0, i64 0}
!2 = !{!\"int\", !1, i64 0}
!3 = !{!\"float\", !1, i64 0}
!10 = !{!2, !2, i64 0}
!11 = !{!3, !3, i64 0}
"

/-- Two stores with `noalias` tags (a UB pair), then `unreachable` (base UB): UB, the pair's. -/
def pendingThenBaseUB : String := "define i32 @main() {
  %p = alloca i32, align 4
  store i32 1, ptr %p, align 4, !tbaa !10
  store float 1.0, ptr %p, align 4, !tbaa !11
  unreachable
}
" ++ tbaaMd

#guard short (runX pendingThenBaseUB) == "ub" &&
  (runX pendingThenBaseUB).ubMessage.any (·.startsWith "tbaa: an access (tag !11)")
#guard af (runX pendingThenBaseUB) "verdict" == "\"ub\""

/-- A `!tbaa.struct` copy with gaps (terminal), then `unreachable`: the base UB stands, since the
run goes on after the copy. -/
def terminalThenBaseUB : String :=
  (l_tbaa_struct_gaps.replace "  ret i32 %v\n" "  unreachable\n")

#guard short (runD terminalThenBaseUB) == "ub"
#guard short (runX terminalThenBaseUB) == "ub" &&
  (runX terminalThenBaseUB).ubMessage == some "unreachable" &&
  af (runX terminalThenBaseUB) "verdict" == "\"terminal\""

/-- The copy with gaps, then a UB pair: UB. -/
def terminalThenPair : String :=
  (l_tbaa_struct_gaps.replace "  ret i32 %v\n"
    "  %q = alloca i32, align 4\n  store i32 7, ptr %q, align 4, !tbaa !10\n  %f = load float, ptr %q, align 4, !tbaa !11\n  ret i32 %v\n")

#guard short (runD terminalThenPair) == "ret 2"
#guard short (runX terminalThenPair) == "ub" &&
  (runX terminalThenPair).ubMessage.any (·.startsWith "tbaa:") &&
  af (runX terminalThenPair) "verdict" == "\"ub\""

/-- The copy with gaps, then a return (the litmus file itself) or an `exit`: `unsupported`, naming
the copy. -/
def terminalThenExit : String :=
  (l_tbaa_struct_gaps.replace "  ret i32 %v\n" "  call void @exit(i32 %v)\n  unreachable\n").replace
    "define i32 @main()" "declare void @exit(i32)\ndefine i32 @main()"

#guard short (runD l_tbaa_struct_gaps) == "ret 2"
#guard short (runX l_tbaa_struct_gaps) == "unsupported" &&
  (runX l_tbaa_struct_gaps).detail.any (·.startsWith "alias metadata: a !tbaa.struct copy with gaps")
#guard short (runD terminalThenExit) == "ret 2"
#guard short (runX terminalThenExit) == "unsupported" &&
  (runX terminalThenExit).detail.any (·.startsWith "alias metadata: a !tbaa.struct copy with gaps")

/-- A UB pair between two `printf`s: the standard output stops at the pair's step. -/
def ubStdout : String := "@.a = private constant [2 x i8] c\"a\\00\"
@.b = private constant [2 x i8] c\"b\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %p = alloca i32, align 4
  %x = call i32 (ptr, ...) @printf(ptr @.a)
  store i32 7, ptr %p, align 4, !tbaa !10
  %f = load float, ptr %p, align 4, !tbaa !11
  %y = call i32 (ptr, ...) @printf(ptr @.b)
  ret i32 0
}
" ++ tbaaMd

#guard (runD ubStdout).stdout == "ab"
#guard short (runX ubStdout) == "ub" && (runX ubStdout).stdout == "a"

/-! ## The last writes -/

/-- A store and a load with `noalias` tags, with `between` called between them. -/
def across (decl between : String) : String := s!"{decl}
define i32 @main() \{
  %p = alloca i32, align 4
  store i32 7, ptr %p, align 4, !tbaa !10
  {between}
  %f = load float, ptr %p, align 4, !tbaa !11
  ret i32 0
}
" ++ tbaaMd

/-- The run's UB names the store as the load's last write. -/
def lastWriteUB (src : String) : Bool :=
  short (runX src) == "ub" && (runX src).ubMessage.any (·.startsWith "tbaa: a load (tag ")
/-- The run's UB is the pair's alone, with no last write. -/
def pairUB (src : String) : Bool :=
  short (runX src) == "ub" && (runX src).ubMessage.any (·.startsWith "tbaa: an access (tag ")

-- An environment function (its bytes unchanged under the zero oracle): the store stays the last
-- write.
#guard lastWriteUB (across "declare void @ext()" "call void @ext()")
-- A built-in library function: the epoch is bumped; the pair stays UB.
#guard pairUB (across "@.s = private constant [2 x i8] c\"s\\00\"\ndeclare i64 @strlen(ptr)"
  "%n = call i64 @strlen(ptr @.s)")
-- An intrinsic that writes nothing: the store stays the last write.
#guard lastWriteUB (across "declare i32 @llvm.smax.i32(i32, i32)"
  "%m = call i32 @llvm.smax.i32(i32 1, i32 2)")
-- An untagged store of the same value in between: the last write is untagged; the pair stays UB.
#guard pairUB (across "" "store i32 7, ptr %p, align 4")

/-- A store in a callee, a load in its caller: the return writes nothing. -/
def calleeStore : String := "define void @g(ptr %p) {
  store i32 7, ptr %p, align 4, !tbaa !10
  ret void
}
define i32 @main() {
  %p = alloca i32, align 4
  call void @g(ptr %p)
  %f = load float, ptr %p, align 4, !tbaa !11
  ret i32 0
}
" ++ tbaaMd

#guard short (runX calleeStore) == "ub"

/-- `tbaa_new_format.ll` with both accesses under its store's tag, a node LangRef gives no meaning:
one node aliases itself (LLVM's `matchAccessTags`, LangRef's reflexive closure), so the run is
defined; the two distinct unknown nodes of the file are `undecided`. -/
def sameUnknown : String := l_tbaa_new_format.replace "!tbaa !34" "!tbaa !30"

#guard short (runX sameUnknown) == "ret 7" && af (runX sameUnknown) "violations" == "0"
#guard short (runX l_tbaa_new_format) == "unsupported"

/-! ## Adequacy: the count is the judgement's -/

/-- The alias count of the finished exact run of `src` at the zero oracle. -/
def countOf (src : String) : Option Nat :=
  match prepare 100000 "t.ll" src.toUTF8 (exact := true) with
  | .ok p =>
    match runExactP p.opts.cfg p.m p.table p.setup Orc.zero p.opts.fuel with
    | (.done .., (_, a)) => some a.cur.judge.violCount
    | _ => none
  | .error _ => none

#guard countOf l_tbaa_char_reads_int == some 0
#guard countOf l_tbaa_rreads_ub == some 4
#guard countOf l_tbaa_two_loads == some 4
-- The step that ends the run adds no record: the base UB's store is not counted.
#guard countOf l_base_ub_first == some 0

/-! ## The exact `noalias` check -/

/-- A `noalias` parameter's object written through it and read through another pointer during
the call: UB under the exact check only. -/
def noaliasParam : String := "define void @f(ptr noalias %a, ptr %b) {
  store i32 1, ptr %a, align 4
  %v = load i32, ptr %b, align 4
  ret void
}
define i32 @main() {
  %p = alloca i32, align 4
  call void @f(ptr %p, ptr %p)
  ret i32 0
}
"

#guard short (runD noaliasParam) == "ret 0"
#guard short (runX noaliasParam) == "ub"

/-! ## Threads and launches -/

/-- A threaded module (it declares a thread-library function) with a tagged store. -/
def threadedTagged : String := "declare i64 @pthread_self()
define i32 @main() {
  %p = alloca i32, align 4
  store i32 1, ptr %p, align 4, !tbaa !10
  ret i32 0
}
" ++ tbaaMd

#guard let r := runX threadedTagged
  r.verdict == "unsupported" && af r "verdict" == "\"module\"" && af r "judged" == "1"
-- Without the tag it runs, in the pool.
#guard short (runX (threadedTagged.replace ", !tbaa !10" "")) == "ret 0"

/-- A kernel with a tagged store. -/
def kernelTagged : String := "target datalayout = \"e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64\"
target triple = \"nvptx64-nvidia-cuda\"
define ptx_kernel void @k(ptr %out) {
  store i32 1, ptr %out, align 4, !tbaa !10
  ret void
}
" ++ tbaaMd

def launch1 : LaunchSpec := { cfg := (parseLaunchCfg "1:1").toOption.getD default }

#guard let r := runLaunchExact 100000 "k.ll" kernelTagged.toUTF8 launch1 0 "det" { gpu := true }
  r.verdict == "unsupported" && af r "verdict" == "\"module\""
/-- The kernel without its tag. -/
def kernelPlain : String := kernelTagged.replace ", !tbaa !10" ""

#guard let r := runLaunchExact 100000 "k.ll" kernelPlain.toUTF8 launch1 0 "det" { gpu := true }
  r.verdict == "ret" && af r "judged" == "0"

/-! ## `--assumptions`: the alias table's counts -/

/-- The `alias_table` object of `src`'s assumptions report, rendered. -/
def tableOf (src : String) : String :=
  match assumptions "t.ll" src.toUTF8 with
  | .obj fs => ((fs.lookup "alias_table").map JVal.render).getD "absent"
  | _ => "absent"

#guard tableOf l_tbaa_struct_gaps ==
  "{\"statements\": 4, \"check\": \"ok\", \"tags\": 2, \"noalias_pairs\": 1, \"undecided_pairs\": 0, \"unknown_tags\": 0, \"call_tags\": 0, \"constant_tags\": 0, \"unjudged\": {\"tbaa.struct\": 0, \"tbaa.struct_gaps\": 1, \"scoped\": 0, \"access.group\": 0, \"constant\": 0, \"call\": 0}}"
#guard ((tableOf l_tbaa_new_format).splitOn "\"unknown_tags\": 2").length == 2
#guard ((tableOf l_tbaa_atomicrmw).splitOn "\"call\": 1").length == 2

/-- The note on `alias_metadata_dropped` in `src`'s assumptions report. -/
def droppedNote (src : String) : String :=
  match assumptions "t.ll" src.toUTF8 with
  | .obj fs => match fs.lookup "notes" with
    | some (.obj ns) => match ns.lookup "alias_metadata_dropped" with
      | some (.str t) => t
      | _ => "absent"
    | _ => "absent"
  | _ => "absent"

-- The note says the default run judges the metadata, and what drops it.
#guard ((droppedNote l_tbaa_two_loads).splitOn "The default run judges").length == 2
#guard ((droppedNote l_tbaa_two_loads).splitOn "--relaxed").length == 2

/-! ## `prepare`: one pipeline for both runs -/

-- The default run's: the table, checked, and the exact configuration; the relaxed run's: the
-- empty table and the relaxed configuration.
#guard (prepare 100000 "t.ll" l_tbaa_two_loads.toUTF8 (exact := true)).toOption.map
  (fun p => (p.table.stmts.length, p.opts.exact, p.opts.cfg.noaliasExact)) == some (2, true, true)
#guard (prepare 100000 "t.ll" l_tbaa_two_loads.toUTF8).toOption.map
  (fun p => (p.table.stmts.length, p.opts.exact, p.opts.cfg.noaliasExact)) == some (0, false, false)
-- The same module either way.
#guard let src := l_tbaa_two_loads.toUTF8
  (prepare 100000 "t.ll" src (exact := true)).toOption.map (·.m.funcs.size) ==
    (prepare 100000 "t.ll" src).toOption.map (·.m.funcs.size)

/-! ## The command line -/

-- Exact by default; `--relaxed` for the relaxed run; `--exact` accepted; the last of the two wins.
#guard (parseArgs {} ["a.ll"]).toOption.map (·.exact) == some true
#guard (parseArgs {} ["--exact", "a.ll"]).toOption.map (·.exact) == some true
#guard (parseArgs {} ["--relaxed", "a.ll"]).toOption.map (·.exact) == some false
#guard (parseArgs {} ["--relaxed", "--exact", "a.ll"]).toOption.map (·.exact) == some true
#guard (parseArgs {} ["--exact", "--relaxed", "a.ll"]).toOption.map (·.exact) == some false
#guard (parseArgs {} ["--relaxed", "--fuel", "5", "a.ll"]).toOption.map
  (fun c => (c.exact, c.fuel, c.files)) == some (false, 5, #["a.ll"])
#guard (usage.splitOn "--relaxed").length > 1

end LLVM2Lean.Tests.InterpCli.AliasMd
