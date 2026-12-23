import Equiv.Whole.ArgvStrLock
import Equiv.Whole.ArgvStrStepOps
import Equiv.Whole.ArgvStrStepMem
import Equiv.Whole.ArgvStrStepAlloc
import Equiv.Whole.ArgvStrStepCall
import Equiv.Ops.MemInvInitF6L
import Equiv.Whole.CallGlue

/-!
# The step pieces' bundles from the lock facts

Each piece of `StepStrSimStmt` (`ArgvStrStepKind`) states what it needs at the `"todo"`
configuration `x` as a bundle. `ArgvStrLock`'s `StrLockFacts m o sb x` is what the link
(`StrLinkStmt`) gives at every `ReachL` configuration. This file proves `bundle_of_facts` for each
piece, so a piece's proof and the link compose without an adapter.

| piece | bundle | from | lemma |
|---|---|---|---|
| `.ops` | `OpsStrHyp sb x` | F1 `regs.env` (the running frame), F6 `addrs` | `opsStrHyp_of_facts` |
| `.mem` | `r.blk ≠ sb` and `SbAbove sb x.2.mem r.blk` at each accessed `r`, or a poison address (undefined behaviour on both sides) | F3 `acc.inst` (`AccOffP`), F5 `low` | `memAcc_of_facts` (`accOffP_sbAbove`, `accOff_sbAbove`) |
| `.alloc` | `AllocStrHyp m sb o x` | F4 `place` (alloca, malloc), F5 `low.sbAddr`, F3 `acc.env` (free) | `allocStrHyp_of_facts` (`allocaStrHyp_of_facts`, `mallocStrHyp_of_facts`, `freeStrHyp_of_facts`) |
| `.call` | `StrHypCall m sb x` | F7 `stack` (frames), F3 `acc.env` and F5 (puts' argument), F8 `shape` (envDecl with `strKind = .call`, noUnwind; retVal is vacuous by `noCallback`) | `strHypCall_of_facts` |

Two premises are not lock facts, because they are not about the configuration; both are proved in
the link's setting `StrCtx`, so `allocStrHyp_of_ctx` and `strHypCall_of_ctx` have none:
* `AllocaPlainM m`: every `alloca`'s count is an `OpdPlain` operand, a static fact of the module
  (`allocaPlainM_of_corrP`: `InstRel.alloca`'s `CountRel`, and every constant `ConstRel` relates
  is `ConstPlain`, `constPlain_of_constRel`);
* `0 < sb`: the string block is not the null block (`sb_pos`, `StrCtx.sb_pos`: `sb =
  s1.mem.blocks.size`, and `initModule` starts from `St.init`'s one block and only adds blocks).

Everything here is proved; nothing is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole.F6 (argvLow)

/-! ## Leaves -/

/-- A pointer leaf off a list containing `sb` is off `sb`. -/
theorem PPtrOff.offSb {A : List BlockId} {sb : BlockId} (hA : sb ∈ A) :
    ∀ {p : PPtr}, PPtrOff A p → PPtrOffSb sb p
  | .val _, h => fun he => h (he ▸ hA)
  | .noprov _ _ _ _, h => fun q hq he => h q hq (he ▸ hA)
  | .poison, _ => trivial

/-- A value off a list containing `sb` is off `sb` (`ValOffSb` does not constrain byte leaves). -/
theorem ValOff.offSb {A : List BlockId} {sb : BlockId} (hA : sb ∈ A) {v : Val}
    (h : ValOff A v) : ValOffSb sb v := by
  induction h with
  | int w v => exact .int w v
  | ptr p hp => exact .ptr p (PPtrOff.offSb hA hp)
  | byte bs _ => exact .byte bs
  | vec vs _ ih => exact .vec vs ih
  | agg vs _ ih => exact .agg vs ih
  | unit => exact .unit

theorem sb_mem_argvBlks (sb : BlockId) : sb ∈ argvBlks sb := by simp [argvBlks]

/-- The address table off both `argv` blocks is off `sb`. -/
theorem StrAddrs.offSb {sb : BlockId} {a : Addrs} (h : StrAddrs sb a) : AddrsOffSb sb a := by
  obtain ⟨hg, hf, hd, hb⟩ := h
  refine ⟨fun q hq he => ?_, fun q hq he => ?_, fun q hq he => ?_, fun e he' he => ?_⟩
  · exact hg q (Array.mem_toList_iff.mp hq) (he ▸ sb_mem_argvBlks sb)
  · exact hf q (Array.mem_toList_iff.mp hq) (he ▸ sb_mem_argvBlks sb)
  · exact hd q (Array.mem_toList_iff.mp hq) (he ▸ sb_mem_argvBlks sb)
  · exact hb e he' (he ▸ sb_mem_argvBlks sb)

/-! ## `.ops` -/

/-- **The `.ops` bundle from the lock facts**: the running frame's registers are F1's `env` at the
frame `x.1` runs (both disjuncts avoid `sb`; `@main`'s `argv` avoids `sb` only), and the address
table is F6. -/
theorem opsStrHyp_of_facts {m : Module} {o : Orc} {sb : BlockId} {x : MCfg}
    (h : StrLockFacts m o sb x) : OpsStrHyp sb x := by
  refine ⟨fun fr st hx v hv => ?_, h.l.addrs.offSb⟩
  obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hv)
  have hfr : CallFrame.fn fr ∈ cfgFrames x.1 := by rw [hx]; simp [cfgFrames]
  rcases h.l.regs.env fr hfr k v hk with hv' | ⟨-, hv'⟩
  · exact hv'.offSb (sb_mem_argvBlks sb)
  · exact hv'.offSb (by simp)

/-! ## `.mem` -/

/-- **F5 gives `SbAbove`** at every block other than the two `argv` blocks: such a block ends at
or below `argvLow`, which is `sb`'s address. (It holds whatever the block's liveness.) -/
theorem StrLow.sbAbove {sb : BlockId} {mem : Mem} (h : StrLow sb mem) {b : BlockId}
    (hb : b ∉ argvBlks sb) : SbAbove sb mem b := by
  intro k ks hk hks _ hpos
  obtain ⟨ks', hks', ha⟩ := h.sbAddr
  rw [hks] at hks'
  cases hks'
  have := h.below b k hb hk hpos
  omega

/-- **An access address from F3 is what the `.mem` piece's `Mem` lemmas take**: a resolved
pointer `r` with `r.blk ≠ sb` and `SbAbove sb mem r.blk` (`MemStrEq.check`, `loadReq`, `store`,
`memset`, `memmove`, `memcpy`). -/
theorem accOff_sbAbove {sb : BlockId} {mem : Mem} (hL : StrLow sb mem) {v : Val}
    (h : AccOff sb v) : ∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb mem r.blk := by
  obtain ⟨r, rfl, hr⟩ := h
  exact ⟨r, rfl, fun he => hr (he ▸ sb_mem_argvBlks sb), hL.sbAbove hr⟩

/-- **An access address from F3 `acc.inst` is a pointer off `sb` or poison** (`AccOffP`). A poison
address is undefined behaviour on both sides, so the `.mem` piece handles it as that; the other
case is what `MemStrEq.check`, `loadReq`, `store` and the rest take. -/
theorem accOffP_sbAbove {sb : BlockId} {mem : Mem} (hL : StrLow sb mem) {v : Val}
    (h : AccOffP sb v) :
    (∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb mem r.blk) ∨
      v = .ptr .poison :=
  h.imp (accOff_sbAbove hL) id

/-- **The `.mem` piece's facts at the head instruction**: every access operand of the running
frame's head instruction that evaluates gives a pointer off `sb` with `SbAbove`, or poison (F3
`acc.inst`, which concludes `AccOffP`, and F5). -/
theorem memAcc_of_facts {m : Module} {o : Orc} {sb : BlockId} {x : MCfg}
    (h : StrLockFacts m o sb x) {fr : FnFrame} {st : List CallFrame} {i : Inst}
    (hx : x.1 = .exec (.fn fr) st) (hi : headInst m fr = some i) {op : Opd} (hop : op ∈ accOpds i)
    {v : Val} (hv : OpdVal o x.2 fr.env op v) :
    (∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb x.2.mem r.blk) ∨
      v = .ptr .poison :=
  accOffP_sbAbove h.l.low (h.v.acc.inst fr st i hx hi op hop v hv)

/-- **Access-freedom at every reached configuration**: the `St` of every `ReachL` configuration of
the `"todo"` run has `accessFree = true` (not tagged, every act `readwrite`). The `.mem` piece's
`MemStrHyp.free` needs it so that `checkInstEffect`/`checkRead` do not read `rootSets`/`acts`.
It is not a field of `StrLockFacts` (`ArgvStrLock.lean`). It is proved in
`ArgvStrAccessFree.lean` (sources: `mainSetupL_accessFree6`, `GlueF6Step`'s `s'.accessFree`,
`AccessFreeF4.keepsFree`), and the assembly consumes it. A `Prop`; nothing assumes it. -/
def AccessFreeStmt : Prop := OnReach fun _ _ _ _ x => x.2.accessFree = true

/-! ## `.alloc` -/

/-- **Every `alloca`'s count is a plain operand** (`OpdPlain`: a register or a constant that reads
no memory). A static fact of the module. -/
def AllocaPlainM (m : Module) : Prop :=
  ∀ (f : FnId) (fn : Func) (bk : Label) (b : Block) (pc : Nat) (t : Ty) (cw : Nat) (count : Opd)
    (al : Nat) (sd : Bool),
    m.funcs[f]? = some fn → fn.blocks[bk]? = some b → b.insts[pc]? = some (.alloca t cw count al sd) →
    OpdPlain count

/-- F4's placement with F5's `sb` address is `.alloc`'s `PlaceStr`. -/
theorem placeStr_of_placeAt {sb : BlockId} {mem : Mem} (hL : StrLow sb mem) {size align c : Nat}
    (h : PlaceAt mem size (max align 1) c) : PlaceStr sb mem size align c := by
  obtain ⟨k, hk, ha⟩ := hL.sbAddr
  exact ⟨h.1, sbClear_of_argvLow hk ha h.2⟩

/-- **The `alloca` field of `.alloc`'s bundle** from F4 `place.alloca` and F5. -/
theorem allocaStrHyp_of_facts {m : Module} {o : Orc} {sb : BlockId} {x : MCfg}
    (hP : AllocaPlainM m) (h : StrLockFacts m o sb x) : AllocaStrHyp m sb o x := by
  intro fr st fn b t cw count al sd hx hfn hb hi
  refine ⟨hP fr.fn fn fr.blk b fr.pc t cw count al sd hfn hb hi, fun l s n hrun hsz _ => ?_⟩
  have hh : headInst m fr = some (.alloca t cw count al sd) := by
    simp [headInst, hfn, hb, hi]
  exact placeStr_of_placeAt h.l.low
    (h.v.place.alloca fr st t cw count al sd hx hh n ⟨l, s, hrun⟩ hsz)

/-- **The `free` field of `.alloc`'s bundle** from F3 `acc.env`: the argument is a pointer off the
`argv` blocks, poison (`FreeArgStr sb .poison` is `True`), null (block `0`, which is not `sb`), or
`noprov` at `0` (`FreeArgStr sb (.noprov 0 ..)` is `0 = 0`). -/
theorem freeStrHyp_of_facts {m : Module} {o : Orc} {sb : BlockId} {x : MCfg} (hsb : 0 < sb)
    (h : StrLockFacts m o sb x) : FreeStrHyp m sb x := by
  intro e st dc hx he hdc hn p hp
  rcases h.v.acc.env e st dc hx he hdc (.inl hn) (.ptr p) hp with
    (⟨r, hr, hoff⟩ | hpois) | hnull | ⟨r, s, st', hnp⟩
  · cases hr
    exact fun he' => hoff (he' ▸ sb_mem_argvBlks sb)
  · cases hpois
    trivial
  · cases hnull
    exact fun he => absurd hsb (by rw [← he]; decide)
  · cases hnp
    rfl

/-- **The `malloc` field of `.alloc`'s bundle** from F4 `place.malloc` (at the acting environment
frame, the placement answer one tick after the success answer) and F5. -/
theorem mallocStrHyp_of_facts {m : Module} {o : Orc} {sb : BlockId} {x : MCfg}
    (h : StrLockFacts m o sb x) : MallocStrHyp m sb o x := by
  intro e st dc hx hex hst hdc hn w hw hsz hok
  exact placeStr_of_placeAt (align := 16) h.l.low
    (h.v.place.malloc e st dc w hx hex hst hdc hn hw hok hsz)

/-- **`.alloc`'s bundle from the lock facts.** -/
theorem allocStrHyp_of_facts {m : Module} {o : Orc} {sb : BlockId} {x : MCfg}
    (hP : AllocaPlainM m) (hsb : 0 < sb) (h : StrLockFacts m o sb x) : AllocStrHyp m sb o x :=
  ⟨allocaStrHyp_of_facts hP h, mallocStrHyp_of_facts h, freeStrHyp_of_facts hsb h⟩

/-! ## `0 < sb` -/

/-- **The string block is not the null block**: `initModule` starts from `St.init`'s one block and
only adds blocks (globals, then functions; the initialisers keep the records). Its `hfix` is
`initFixes_of_globals` from `CorrP`'s global relation. -/
theorem sb_pos {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) {o : Orc}
    {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1)) :
    0 < s1.mem.blocks.size := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ :=
    Equiv.Ops.MemInvInitF6L.initModule_run_inv6
      (Equiv.Ops.MemInvInitF6L.initFixes_of_globals hw.globals) hrun
  obtain ⟨-, hsz, -, -⟩ := hG.blocks
  have h1 := hF.meta?_old.1
  letI : Who := Who.main
  rw [hI.blocks_eq]
  have : St.init.mem.blocks.size = 1 := rfl
  omega

/-- `StrCtx`'s `CorrP` conjunct, by name. -/
theorem StrCtx.corr {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {fn : Func}
    {l : List Event} {s1 : St} (h : StrCtx p m f fn l s1) : Equiv.Corr.CorrP p m :=
  h.2.1

/-- `StrCtx`'s `initModule` run, by name. -/
theorem StrCtx.init {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {fn : Func}
    {l : List Event} {s1 : St} (h : StrCtx p m f fn l s1) :
    (letI : Who := Who.main; (IR.initModule m : M Unit)).run
        (Equiv.Whole.F6.oracleOf6 p m "todo") St.init = .ret l (.ok (), s1) :=
  h.2.2.2.2.2.2

/-- `0 < sb` in the link's setting (`StrCtx`). -/
theorem StrCtx.sb_pos {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {fn : Func}
    {l : List Event} {s1 : St} (h : StrCtx p m f fn l s1) : 0 < s1.mem.blocks.size :=
  ArgvStrEq.sb_pos h.corr h.init

/-! ## `AllocaPlainM` from `CorrP` -/

section Plain
open Equiv.Corr (ConstRel ConstsRel ZeroConst OpdRel CountRel InstRel CodeRel)

/-! `constPlain_of_zero`, `constPlain_of_constRel`, `constsPlain_of_constsRel`, `opdPlain_of_opdRel`
and `codeRel_get_mem` are in `ArgvStrStepTriv` (imported through `ArgvStrStepOps`). -/

/-- An `alloca` count `CountRel` relates is plain. -/
theorem opdPlain_of_countRel {m : Module} {sc ce cw} {o : Opd} (h : CountRel m sc ce cw o) :
    OpdPlain o := by
  cases h with
  | none => exact .inr ⟨_, rfl, .int _ _⟩
  | some ho => exact opdPlain_of_opdRel ho

/-- Every instruction of related straight-line code is related at some scope. -/
theorem codeRel_get {m : Module} : ∀ {sc code} {is : List Inst}, CodeRel m sc code is →
    ∀ {pc : Nat} {i : Inst}, is[pc]? = some i → ∃ sc' id ins md, InstRel m sc' id ins md i
  | _, _, _, hC, _, _, h => by
    obtain ⟨sc', e, -, hI⟩ := codeRel_get_mem hC h
    exact ⟨sc', _, _, _, hI⟩

/-- **`AllocaPlainM` from `CorrP`**: an `alloca` of a related module comes from `InstRel.alloca`,
whose count is `CountRel`'s (an `i32 1` constant or a related operand), and a related operand is
plain. -/
theorem allocaPlainM_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) :
    AllocaPlainM m := by
  intro f fn bk b pc t cw count al sd hfn hb hi
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨d, w, -, -, hR⟩ := Equiv.Whole.CallGlue.Forall3.get hw.funcs (by simpa using hfn)
  obtain ⟨bid, vb, -, -, sc0, -, -, -, hC, -⟩ := hR.blocks bk b hb
  obtain ⟨sc', id, ins, md, hI⟩ := codeRel_get hC hi
  cases hI with
  | op h => nomatch h
  | alloca _ _ hcnt _ => exact opdPlain_of_countRel hcnt

end Plain

/-- **`.alloc`'s bundle in the link's setting**: the two non-lock premises discharged (`CorrP`, the
`initModule` run). -/
theorem allocStrHyp_of_ctx {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {fn : Func}
    {l : List Event} {s1 : St} (hC : StrCtx p m f fn l s1) {o : Orc} {x : MCfg}
    (h : StrLockFacts m o s1.mem.blocks.size x) : AllocStrHyp m s1.mem.blocks.size o x :=
  allocStrHyp_of_facts (allocaPlainM_of_corrP hC.corr) hC.sb_pos h


/-! ## `.call` -/

section Call

/-- **`frames` of `.call`'s bundle** from F7 `StrStack`. -/
theorem framesStr_of_stack {sb : BlockId} {mem : Mem} (h : StrStack sb mem) : FramesStr sb mem :=
  fun fr hfr b hb he => h fr hfr b hb (he ▸ sb_mem_argvBlks sb)

/-- **`envDecl` of `.call`'s bundle** from F8 `StrShape.envDecl`: at a `.call` configuration an
acting environment frame is not `malloc`/`free` (`strKind` sends those to `.alloc`). -/
theorem envDeclStr_of_shape {m : Module} {x : MCfg} (h : StrShape m x)
    (hk : strKind m x.1 = .call) : EnvDeclStr m x := by
  intro e st hx he
  obtain ⟨dc, hdc, hn⟩ := h.envDecl e st hx he
  refine ⟨dc, hdc, ?_⟩
  rw [hx] at hk
  simp only [strKind, he, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hdc] at hk
  have hnm : ¬ (dc.name = "malloc" ∨ dc.name = "free") := by
    intro hmf
    simp only [hmf, ↓reduceIte] at hk
    cases hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
  rcases hn with h1 | h1 | h1 | h1
  · exact .inl h1
  · exact .inr h1
  · exact absurd (.inl h1) hnm
  · exact absurd (.inr h1) hnm

/-- **`retVal` of `.call`'s bundle** from F8 `StrShape.noCallback`: no result reaches an acting
environment frame, so the field is vacuous in F6. -/
theorem retValStr_of_shape {m : Module} {sb : BlockId} {x : MCfg} (h : StrShape m x) :
    RetValStr sb x :=
  fun v e st hx he => absurd he (h.noCallback v e st hx)

/-- **`noUnwind` of `.call`'s bundle** is F8 `StrShape.noUnwind`. -/
theorem noUnwindStr_of_shape {m : Module} {x : MCfg} (h : StrShape m x) : NoUnwindStr x :=
  h.noUnwind

/-- **`puts`'s argument** from F3 `acc.env` and F5: a pointer with provenance is off both `argv`
blocks (or null, block `0`, which is neither since `0 < sb`), so it is off `sb` with `SbAbove`;
`acc.env`'s poison and `noprov` disjuncts contradict `hq`. -/
theorem putsArg_of_facts {m : Module} {o : Orc} {sb : BlockId} {x : MCfg} (hsb : 0 < sb)
    (h : StrLockFacts m o sb x) {e : EnvFrame} {st : List CallFrame} {dc : Decl} {q : Ptr}
    (hx : x.1 = .exec (.env e) st) (he : e.exit = none) (hdc : m.decls[e.decl]? = some dc)
    (hn : dc.name = "puts") (hq : e.args.head? = some (.ptr (.val q))) :
    q.blk ≠ sb ∧ SbAbove sb x.2.mem q.blk := by
  rcases h.v.acc.env e st dc hx he hdc (.inr hn) _ hq with (hoff | hpois) | hnull | ⟨r, s, st', hnp⟩
  · obtain ⟨r, hr, hb, hab⟩ := accOff_sbAbove h.l.low hoff
    cases hr
    exact ⟨hb, hab⟩
  · cases hpois
  · cases hnull
    have hz : (Ptr.null).blk = 0 := rfl
    have h0 : (Ptr.null).blk ∉ argvBlks sb := by
      rw [hz]
      intro hm
      simp only [argvBlks, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1
      · exact Nat.ne_of_lt hsb h1
      · exact Nat.succ_ne_zero sb h1.symm
    exact ⟨fun he' => h0 (he' ▸ sb_mem_argvBlks sb), h.l.low.sbAbove h0⟩
  · cases hnp

/-- **`putsArg` of `.call`'s bundle** (`putsArg_of_facts` at every acting `puts` frame). -/
theorem putsArgStr_of_facts {m : Module} {o : Orc} {sb : BlockId} {x : MCfg} (hsb : 0 < sb)
    (h : StrLockFacts m o sb x) : PutsArgStr m sb x :=
  fun _ _ _ _ hx he hdc hn hq => putsArg_of_facts hsb h hx he hdc hn hq

/-- **`.call`'s bundle from the lock facts**: `frames` is F7, `putsArg` is F3 `acc.env` with F5,
and `retVal`/`envDecl`/`noUnwind` are F8 (`envDecl` with `strKind = .call`, which excludes
`malloc`/`free`). -/
theorem strHypCall_of_facts {m : Module} {o : Orc} {sb : BlockId} {x : MCfg} (hsb : 0 < sb)
    (hk : strKind m x.1 = .call) (h : StrLockFacts m o sb x) : StrHypCall m sb x :=
  ⟨framesStr_of_stack h.l.stack, putsArgStr_of_facts hsb h, retValStr_of_shape h.shape,
    envDeclStr_of_shape h.shape hk, noUnwindStr_of_shape h.shape⟩

/-- **`.call`'s bundle in the link's setting** (`0 < sb` from `StrCtx`). -/
theorem strHypCall_of_ctx {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {fn : Func}
    {l : List Event} {s1 : St} (hC : StrCtx p m f fn l s1) {o : Orc} {x : MCfg}
    (hk : strKind m x.1 = .call) (h : StrLockFacts m o s1.mem.blocks.size x) :
    StrHypCall m s1.mem.blocks.size x :=
  strHypCall_of_facts hC.sb_pos hk h

end Call

end Equiv.Whole.ArgvStrEq
