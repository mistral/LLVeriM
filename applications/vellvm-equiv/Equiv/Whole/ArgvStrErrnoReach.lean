import Equiv.Whole.ArgvStrAvoidKeep
/-!
# The `errno` object is off the argv string block

fd07's failing built-ins (`malloc`, `puts`, `putchar`) store to `errno` (`Libc.errnoSet` →
`errnoStore`, an `initGlobal` on the `errno` object's block). Under `ArgvStrEq sb` that store is
simulated only when the `errno` block is not `sb`, the argv string block (`SS.errnoSet`'s premise
`hE`). This file derives `hE` at every reached configuration of the `"todo"` run
(`errno_offSb_reach`) from the existing binders of `CallArmStmt`/`EnvArmStrStmt` alone (`InF6`,
`CorrP`, `initModule`'s run and `ReachL`):

* `initModule` records `errno` as one of its globals (`kt_initModule_errno`), and every global is
  below its final block count (`kt_initModule_FF`), which is `sb`;
* the argv set-up and every continuing machine step keep the address table (`argvSetupL_inv`,
  `addrs_step`).
-/

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.Keep
open LLVM2Lean.IR.CallKept

/-- The `errno` entry of an address table is one of its globals (or absent). -/
def ErrnoG (a : Addrs) : Prop := ∀ q, a.errno = some q → q ∈ a.globals.toList

theorem kt_akeeps {α : Type} {x : M α} (hx : Fixes StG.addrs x) (J : Addrs → Prop) :
    KT (fun s => J s.addrs) x (fun _ s => J s.addrs) :=
  KT.of_run fun o s hs => by
    split
    · rename_i e; have := hx.run e; rw [this]; exact hs
    · trivial
    · trivial

theorem errnoAddr_mem {m : Module} {gs : Array Ptr} {q : Ptr}
    (h : Start.errnoAddr m gs = some q) : q ∈ gs.toList := by
  unfold Start.errnoAddr at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · exact Array.mem_toList_iff.2 (Array.mem_of_getElem? h)
    · cases h

theorem kt_initModule_errno [Who] (m : Module) :
    KT (fun _ => True) (IR.initModule m : M Unit) (fun _ s => ErrnoG s.addrs) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  refine (UBFreeOracleIndepB.kt_true _).bind fun gs => ?_
  refine (UBFreeOracleIndepB.kt_true _).bind fun funcs => ?_
  refine (UBFreeOracleIndepB.kt_true _).bind fun decls => ?_
  refine (UBFreeOracleIndepB.kt_true _).bind fun bl => ?_
  refine (KT.modify (Q := fun _ s => ErrnoG s.addrs) fun s _ q hq => ?_).bind fun _ => ?_
  · exact errnoAddr_mem hq
  refine KT.bind (kt_akeeps ?_ ErrnoG) fun _ => KT.pure () fun _ h => h
  refine Fixes.forIn_list fun x _ => ?_
  obtain ⟨g, p⟩ := x
  dsimp only
  open Equiv.Ops.AddrsKeep in
  split <;> keeps <;> exact akeeps_constEval _

end Equiv.Whole.ArgvStrEq.Keep

namespace Equiv.Whole.ArgvStrEq
open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Ops.MemInvInitF4
open Equiv.Whole.UBFreeOracleIndepB (FAddrsLt)

/-- **The `errno` object lies below the set-up's argv blocks** at every reached configuration of
the `"todo"` run, under any oracle: `initModule` records it as one of its globals
(`kt_initModule_errno`), all of which are below `s1`'s block count (`kt_initModule_FF`);
`argvSetupL` and every continuing machine step keep the address table (`argvSetupL_inv`,
`addrs_step`). -/
theorem errno_lt_reach {p : Equiv.Fragment.Prog} {m : Module} {f : FnId}
    (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m) {o : Orc} {l : List Event} {s1 : St}
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1))
    {x : MCfg} (hx : ReachL m f (argcArgsL "todo") o x) :
    ∀ q, x.2.addrs.errno = some q → q.blk < s1.mem.blocks.size := by
  letI : Who := Who.main
  have hdb := Equiv.Corr.declsBuiltin_of_corr5 hc.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp)
  induction hx with
  | start hrun =>
    obtain ⟨l1', s1', hi', l2, v, ha⟩ := mainSetupG_split hrun
    rw [hi] at hi'
    cases hi'
    have hk := (Keep.kt_initModule_FF (Equiv.Whole.EntryF6LSet.initFixesId_of_corr hc)).run
      (o := o) (s := St.init) rfl
    rw [hi] at hk
    have he := (Keep.kt_initModule_errno m).run (o := o) (s := St.init) trivial
    rw [hi] at he
    have := (argvSetupL_inv s1.mem s1.addrs).run (o := o) (s := s1) ⟨rfl, rfl⟩
    rw [ha] at this
    intro q hq
    rw [this.1] at hq
    exact hk.2.1 q (he q hq)
  | step _ hm ih =>
    intro q hq
    rw [addrs_step hdb hm] at hq
    exact ih q hq

/-- `errno_lt_reach`, as `SS.errnoSet`'s premise: the `errno` object is not the block `sb`. -/
theorem errno_offSb_reach {p : Equiv.Fragment.Prog} {m : Module} {f : FnId}
    (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m) {o : Orc} {l : List Event} {s1 : St}
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1))
    {x : MCfg} (hx : ReachL m f (argcArgsL "todo") o x) :
    ∀ q, x.2.addrs.errno = some q → q.blk ≠ s1.mem.blocks.size :=
  fun q hq => Nat.ne_of_lt (errno_lt_reach hp hc hi hx q hq)

end Equiv.Whole.ArgvStrEq
