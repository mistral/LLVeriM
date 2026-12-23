import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.CallKept.WfStep
import LLVM2Lean.IR.CallKept.Layer

/-!
# `Mem.Wf` across a whole call

Every step of the semantics keeps `Mem.Wf`, so a whole call does (`Module.call_wf`), as the call
rule of `IR/CallKept/Logic.lean` needs at a callee's ends.

* **The built-in C library** (`wfK_libcExec`): the heap functions' fresh and freed blocks; a
  copy's read area (`kt_cAreaRead`: its mask in its range, its post-read poison inside its block)
  and its write (`kt_copyWriteG`: the destination the copy checked holds the mask); `realloc`'s
  mask, inside the new block (`wfK_reallocTail`, `realloc_dst`); `printf`'s installed memory, whose
  `%n` stores are stores (`Mem.Wf.formatGo`, `wfK_format_bind`).
* **The environment step** (`wfK_envStep`): exit processing, a built-in under its limits, the C++
  runtime (`wfK_ehExec`), the environment's action (`wfK_envFrameStep`: fresh environment blocks,
  `wfK_freshEnvBlock`; the memory effect, `wfK_envEffects`); its resumption (`wfK_envResume`).
* **The frame invariant** `wfInvL` over the layer semantics `semL` (`IR/CallKept/Layer.lean`), whose
  resumption frees each `byval` copy through the copy mark's guard (`wfK_fnResumeL`). A call runs as
  its layer view from `OwnedLt` (`Module.call_eq_layer`), which `Mem.Wf`'s `owned` clause gives
  (`ownedLt_of_wf`), so a call of the reference semantics keeps `Mem.Wf` (`Module.call_wf`).
* **The reference run**: the machine above the start frame (`runM_rootStack_wf`), the
  whole-program run (`Module.run_wf`) and `runAt` from the empty memory (`runAt_wf`).

Leaf rules of the walks are constants (`exact wfK_x`), never applications with typed arguments: an
application whose argument does not fit elaborates with an error and a `sorry` instead of failing,
which a `first` does not catch.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst Sound SemM

section
variable {w : Who} {α β : Type}

/-! ## The built-in C library -/

theorem viewK_natArg {w' : Nat} {v : Val} : ViewK _ (Libc.natArg w' v : M Nat) := by
  unfold Libc.natArg; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_natArg)

theorem viewK_allocOk {cfg : SemCfg} {size freed : Nat} :
    ViewK _ (Libc.allocOk cfg size freed : M Bool) := by
  unfold Libc.allocOk Libc.allocSucceeds Libc.heapFits; view_walk

theorem viewK_bulkGuard {cfg : SemCfg} {what : String} {n : Nat} :
    ViewK _ (Libc.bulkGuard cfg what n : M Unit) := by
  unfold Libc.bulkGuard; view_walk

theorem viewK_cArea {p : Val} {n : Nat} {acc : Mem.Access} :
    ViewK _ (Libc.cArea p n acc : M _) := by
  unfold Libc.cArea; view_walk

theorem viewK_readCStr {p : PPtr} {max : Option Nat} {ur : List Nat} :
    ViewK _ (LHeap.access w (.readCStr p max ur) : M (List UInt8)) := by
  simp only [access_mem, memAccess_readCStr]; exact ViewK.memRead

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_readCStr)

theorem viewK_cStr {p : PPtr} {max : Option Nat} {defer : Bool} :
    ViewK _ (Libc.cStr p max defer : M _) := by
  unfold Libc.cStr; view_walk

/-! S36: the POSIX entry, output through descriptors 1 and 2 -/
/-- The OS state read at `Mem` (`osReqPlain`'s `get`): a read of the state. -/
theorem viewK_osReqGet : ViewK _ (LHeap.osReq (H := Mem) w .get : M _) := by
  show ViewK _ (osReqPlain .get : M _)
  simp only [osReqPlain]; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_osReqGet)

theorem viewK_outTarget {fd : Nat} : ViewK _ (Libc.outTarget fd : M _) := by
  unfold Libc.outTarget; view_walk

theorem viewK_emitTo {to : Libc.OutTo} {out : List UInt8} :
    ViewK _ (Libc.emitTo to out : M _) := by
  unfold Libc.emitTo; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_outTarget)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_emitTo)
/-! End of S36's output block -/

theorem viewK_writeOrFail {out : Array Char} {fd : Nat} :
    ViewK _ (Libc.writeOrFail out fd : M _) := by
  unfold Libc.writeOrFail Libc.write; view_walk

theorem viewK_outEnd? {e : EnvFrame} : ViewK _ (Libc.outEnd? e : M _) := by
  unfold Libc.outEnd?; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_allocOk)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_bulkGuard)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_cArea)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_cStr)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_writeOrFail)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_outEnd?)

theorem viewK_loadReq {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat} {ur : List Nat}
    {ao : Option Atomic} {bar : List (Nat × Nat)} :
    ViewK _ (LHeap.access w (.load sp t p a ur ao bar) : M Val) := by
  simp only [access_mem, memAccess_loadB]; exact ViewK.memRead

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_loadReq)

theorem viewK_barCheck {p : PPtr} {n : Nat} : ViewK _ (Libc.barCheck p n : M Unit) := by
  unfold Libc.barCheck; view_walk

theorem viewK_scan {stop : UInt8 → UInt8 → Bool} {q : Ptr} {q₂ : Option Ptr} :
    ∀ (fuel i : Nat), ViewK _ (Libc.scan stop q q₂ fuel i : M Nat)
  | 0, _ => by unfold Libc.scan; view_walk
  | fuel + 1, _ => by
    have ih := viewK_scan (stop := stop) (q := q) (q₂ := q₂) fuel
    unfold Libc.scan; repeat' (first | view_struct | with_reducible exact ih _ | view_leaf)

theorem viewK_areaBytes {q : Ptr} {n : Nat} {ur : List Nat} {pz : Option InitPz} :
    ViewK _ (Libc.areaBytes q n ur pz : M _) := by
  unfold Libc.areaBytes
  repeat' (first | view_struct | with_reducible exact viewK_poisonInits | view_leaf)

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_barCheck)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_scan _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_areaBytes)

theorem viewK_derefFirst {a b : Val} {na nb : Nat} :
    ViewK _ (Libc.derefFirst a b na nb : M Unit) := by
  unfold Libc.derefFirst; view_walk

theorem viewK_readArea {cfg : SemCfg} {what : String} {p : Val} {n : Nat} :
    ViewK _ (Libc.readArea cfg what p n : M _) := by
  unfold Libc.readArea; view_walk

theorem viewK_readStr {p : Val} : ViewK _ (Libc.readStr p : M _) := by
  unfold Libc.readStr; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_derefFirst)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_readArea)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_readStr)

theorem viewK_readPair {cfg : SemCfg} {what : String} {a b : Val} {n : Nat} :
    ViewK _ (Libc.readPair cfg what a b n : M _) := by
  unfold Libc.readPair; view_walk

theorem viewK_readStrPair {a b : Val} : ViewK _ (Libc.readStrPair a b : M _) := by
  unfold Libc.readStrPair; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_readPair)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_readStrPair)

/-- **The string readers only read** (`Libc.execStrRead`): bytes, the block records and the
environment's answer. -/
theorem viewK_execStrRead {cfg : SemCfg} {op : Libc.StrReadFn} {args : List Val} :
    ViewK _ (Libc.execStrRead cfg op args : M _) := by
  unfold Libc.execStrRead; view_walk

theorem viewK_loadPtr {q : Ptr} : ViewK _ (Libc.loadPtr q : M _) := by
  unfold Libc.loadPtr
  repeat' (first | view_struct | with_reducible exact viewK_poisonInits | view_leaf)

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_loadPtr)

theorem viewK_envFind {name : List UInt8} {a : Ptr} :
    ∀ (fuel i : Nat), ViewK _ (Libc.envFind name a fuel i : M _)
  | 0, _ => by unfold Libc.envFind; view_walk
  | fuel + 1, _ => by
    have ih := viewK_envFind (name := name) (a := a) fuel
    unfold Libc.envFind; repeat' (first | view_struct | with_reducible exact ih _ | view_leaf)

/-- **The environment's searches only read** (`Libc.execEnv`): pointers, strings and the block
records. -/
theorem viewK_execEnv {m : Module} {op : Libc.EnvFn} {args : List Val} :
    ViewK _ (Libc.execEnv m op args : M _) := by
  unfold Libc.execEnv
  repeat' (first | view_struct | with_reducible exact viewK_envFind _ _ | view_leaf)

/-! The leaves of the built-ins' memory writes. -/

theorem wfK_mallocM {fam : Fam} {size align : Nat} {ok : Bool} {c : Nat} :
    WfK _ (IR.liftMem fun mm => mm.malloc fam size align ok c : M Ptr) :=
  WfK.liftMem fun _ _ _ h hm => h.malloc hm
theorem wfK_callocM {k n : Nat} {ok : Bool} {c : Nat} :
    WfK _ (IR.liftMem fun mm => mm.calloc k n ok c : M Ptr) :=
  WfK.liftMem fun _ _ _ h hm => h.calloc hm
theorem wfK_freeM {fam : Fam} {p : PPtr} : WfK _ (IR.memWrite fun mm => mm.free fam p : M Unit) :=
  WfK.memWrite fun _ _ h hm => h.free hm
theorem wfK_memsetM {d : PPtr} {v : PVal 8} {n : Nat} :
    WfK _ (IR.memWrite fun mm => mm.memset d v n : M Unit) :=
  WfK.memWrite fun _ _ h hm => h.memset hm

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_mallocM)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_callocM)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_freeM)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_memsetM)

theorem wfK_fnNofreeAfter {α : Type} {why : Option String} {v : α} :
    WfK α (fnNofreeAfter why v : M α) := by
  unfold fnNofreeAfter
  split
  · exact KT.unsupported _
  · exact KT.pure _ fun _ h => h

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_fnNofreeAfter)

theorem wfK_checkFree {b : BlockId} {via : Option Ptr} {fam : Option Fam} :
    WfK _ (checkFree b via fam : M Unit) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_checkFree)

theorem wfK_freeGuard {dc : Decl} {pa : ParamAttrs} {p : PPtr} {fam : Option Fam}
    {size : Option Nat} {frees noreturn : Bool} :
    WfK _ (Libc.freeGuard dc pa p fam size frees noreturn : M (Option String)) := by
  unfold Libc.freeGuard
  split
  · split
    · -- The rest after the `nofree` check, a join point: walked once, not once per branch.
      lift_lets; extract_lets jp
      have hjp : ∀ x, WfK _ (jp x) := by intro x; simp only [jp, access_mem, memAccess]; wf_walk
      clear_value jp
      repeat' (first | with_reducible exact hjp _ | wf_struct | wf_leaf)
    · wf_walk
  · wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_freeGuard)

/-- A write of a global's whole contents (`Mem.initGlobal`): `errno`'s (`Libc.errnoSet`). -/
theorem wfK_initGlobalA {b : BlockId} {t : Ty} {v : Val} :
    WfK _ (IR.memWrite fun mm => mm.initGlobal b t v : M Unit) :=
  WfK.memWrite fun _ _ h hm => h.initGlobal hm

theorem wfK_errnoStore {code : Option Nat} : WfK _ (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore
  simp only [checkForeign_mem, pure_bind]
  try simp only [access_mem, memAccess]
  repeat' (first | with_reducible exact wfK_initGlobalA | wf_struct | wf_leaf)

theorem wfK_errnoSet {e : EnvFrame} {dc : Decl} {failed : Bool} {code : Option Nat} :
    WfK _ (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet
  repeat' (first | with_reducible exact wfK_errnoStore | wf_struct | wf_leaf)

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_errnoSet)

theorem wfK_deleteChecked {dc : Decl} {fam : Fam} {p : PPtr} {size : Option Nat}
    {noreturn : Bool} :
    WfK _ (Libc.deleteChecked dc fam p size noreturn : M Unit) := by
  unfold Libc.deleteChecked; simp only [access_mem, memAccess]; wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_deleteChecked)

theorem wfK_freeChecked {dc : Decl} {fam : Fam} {p : PPtr} {noreturn : Bool} :
    WfK _ (Libc.freeChecked dc fam p noreturn : M Unit) := by
  unfold Libc.freeChecked; wf_walk

theorem wfK_heapAlloc {cfg : SemCfg} {fam : Fam} {size : Nat} :
    WfK _ (Libc.heapAlloc cfg fam size : M Val) := by
  unfold Libc.heapAlloc; wf_walk

theorem wfK_newAlloc {cfg : SemCfg} {fam : Fam} {size : Nat} :
    WfK _ (Libc.newAlloc cfg fam size : M Val) := by
  unfold Libc.newAlloc; wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_freeChecked)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_heapAlloc)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_newAlloc)

theorem wfK_fixedOf {b : BlockId} : WfK _ (LHeap.access w (.fixedOf b) : M (Option Fixed)) := by
  simp only [access_mem, memAccess_fixedOf]; exact WfK.memRead

theorem wfK_liveOf {b : BlockId} : WfK _ (LHeap.access w (.liveOf b) : M Mem.Liveness) := by
  simp only [access_mem, memAccess_liveOf]; exact WfK.memRead

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_fixedOf)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_liveOf)

/-- **The read area of a built-in's copy** (`Libc.cArea … .read`): its mask in its range and its
post-read poison inside its block (`kt_checkRead_range`). -/
theorem kt_cAreaRead {p : Val} {n : Nat} :
    KT (fun s => s.mem.Wf) (Libc.cArea p n .read)
      (fun r st => CopyRd (.val r.1) n (r.2.1, r.2.2) st) := by
  unfold Libc.cArea
  repeat' (first
    | (refine KT.bind kt_checkRead_range fun _ => KT.pure _ fun _ h => h)
    | (refine KT.pure _ fun _ h => ⟨⟨h, fun _ hz => nomatch hz⟩, fun _ _ => InRange.nil⟩)
    | with_reducible exact KT.ub _
    | with_reducible refine WfK.ktBind ?_ fun _ => ?_
    | with_reducible refine WfK.discard ?_
    | ((with_reducible change WfK _ _); wf_leaf)
    | split
    | dsimp only)

/-- A step that keeps `Mem.Wf` and `CallKept` keeps a copy's read (`CopyRd`). -/
theorem kt_copyRd_keep {x : M α} (hw : WfK α x) (hk : Keeps x) {s : PPtr} {n : Nat}
    {r : List Nat × Option InitPz} : KT (CopyRd s n r) x (fun _ => CopyRd s n r) :=
  (hw.with hk (R := fun mm => (∀ z, r.2 = some z → z.InBlock mm) ∧
      ∀ s' : Ptr, s = .val s' → InRange s'.off.toNat n r.1)
    fun _ _ h hs => ⟨fun z hz => (h.1 z hz).sizes hs, h.2⟩).conseq
    (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) fun _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- **A copy's write, returning `v`**, its post-read poison `pz'` inside its block wherever the
read's is (`kt_copyWrite` for any result and poison). -/
theorem kt_copyWriteG {d s : PPtr} {n : Nat} {move : Prop} {dec : Decidable move}
    {r : List Nat × Option InitPz} {vol : Bool} (pz' : Option InitPz)
    (hpz : ∀ mm, (∀ z, r.2 = some z → z.InBlock mm) → ∀ z, pz' = some z → z.InBlock mm) (v : β) :
    CopyK s n r
      (LHeap.access w (@CReq.copy move dec d s n vol) >>= fun _ =>
        poisonInits pz' >>= fun _ =>
        if r.1.isEmpty = true then pure v
        else LHeap.access w (.maskCopied d s r.1) >>= fun _ => pure v : M β) := by
  unfold CopyK
  simp only [access_mem, memAccess_copy]
  refine KT.bind (R := fun _ st => st.mem.Wf ∧ (∀ z, r.2 = some z → z.InBlock st.mem) ∧
    MaskIn d s r.1 st.mem) ?_ fun _ => ?_
  · split
    · exact KT.memWrite fun _ ⟨⟨hw, hz⟩, hr⟩ _ hm =>
        ⟨hw.memmove hm, fun z h => (hz z h).sizes (SizesKept.of_blocks (memmove_blocks hm)),
          maskIn_of_dst hr fun hn => (memmove_dst hn hm).1⟩
    · exact KT.memWrite fun _ ⟨⟨hw, hz⟩, hr⟩ _ hm =>
        ⟨hw.memcpy hm, fun z h => (hz z h).sizes (SizesKept.of_blocks (memcpy_blocks hm)),
          maskIn_of_dst hr fun hn => (memcpy_dst hn hm).1⟩
  refine KT.bind (R := fun _ st => st.mem.Wf ∧ MaskIn d s r.1 st.mem) ?_ fun _ => ?_
  · refine KT.and ((kt_poisonInits_wf _).conseq (fun _ h => ⟨h.1,
      hpz _ h.2.1⟩) fun _ _ h => h) ?_
    exact (keeps_poisonInits.sizes (R := MaskIn d s r.1) fun _ _ h hs => h.sizes hs).conseq
      (fun _ h => h.2.2) fun _ _ h => h
  split
  · exact KT.pure _ fun _ h => h.1
  · exact KT.bind ((kt_maskCopied_wf (w := w) d s r.1).conseq (fun _ h => ⟨h.1, h.2⟩)
      fun _ _ h => h) fun _ => KT.pure _ fun _ h => h

/-- `kt_copyWriteG` with the content requests unfolded (`access_mem`, `memAccess`). -/
theorem kt_copyWriteGM {d s : PPtr} {n : Nat} {move : Prop} {dec : Decidable move}
    {r : List Nat × Option InitPz} (pz' : Option InitPz)
    (hpz : ∀ mm, (∀ z, r.2 = some z → z.InBlock mm) → ∀ z, pz' = some z → z.InBlock mm) (v : β) :
    CopyK s n r
      ((@ite (M Unit) move dec (IR.memWrite (·.memmove d s n)) (IR.memWrite (·.memcpy d s n))) >>=
        fun _ => poisonInits pz' >>= fun _ =>
        if r.1.isEmpty = true then pure v
        else IR.memWrite (fun mm => .ok (mm.maskCopied d s r.1)) >>= fun _ => pure v : M β) :=
  kt_copyWriteG (w := Who.main) (d := d) (s := s) (n := n) (move := move) (dec := dec) (r := r)
    (vol := false) pz' hpz v

theorem CopyK.bindK {s : PPtr} {n : Nat} {r : List Nat × Option InitPz} {x : M α}
    {f : α → M β} (hw : WfK α x) (hk : Keeps x) (hf : ∀ a, CopyK s n r (f a)) :
    CopyK s n r (x >>= f) :=
  KT.bind (kt_copyRd_keep hw hk) hf

theorem CopyK.ub_bind {s : PPtr} {n : Nat} {r : List Nat × Option InitPz} (msg : String)
    {f : α → M β} : CopyK s n r ((IR.ub msg : M α) >>= f) :=
  KT.ub_bind _

/-- **A built-in copy's read** (`Libc.cArea … .read`), then the rest of the copy from it. -/
theorem wfK_cAreaRead_bind {p : Val} {n : Nat} {g : Ptr × List Nat × Option InitPz → M β}
    (hg : ∀ r, CopyK (.val r.1) n (r.2.1, r.2.2) (g r)) : WfK β (Libc.cArea p n .read >>= g) :=
  KT.bind kt_cAreaRead hg

/-- The rest of a built-in copy (`CopyK`): the destination's area, the guards and, over the cap, the
read's deferred UB (`poisonInits`) keep the read's bounds (`kt_copyRd_keep`), then the copy's write
(`kt_copyWriteGM`). -/
macro "copyk_close" : tactic => `(tactic| repeat' (first
  | with_reducible refine CopyK.bindK viewK_cArea.wfK keeps_cArea fun _ => ?_
  | with_reducible refine CopyK.bindK viewK_bulkGuard.wfK keeps_bulkGuard fun _ => ?_
  | with_reducible refine CopyK.bindK viewK_poisonInits.wfK keeps_poisonInits fun _ => ?_
  | with_reducible exact CopyK.ub_bind _
  | with_reducible exact kt_copyWriteGM _ (fun _ h => h) _
  | with_reducible exact kt_copyWriteGM _ (fun _ h => InitPz.outside_inBlock h) _
  | ((with_reducible change CopyK _ _ _ _); split)))

theorem malloc_dst {m m' : Mem} {fam : Fam} {n al c : Nat} {r : Ptr} (hn : n < Mem.maxAlloc)
    (h : m.malloc fam n al true c = .ok (r, m')) : DstIn (.val r) n m' ∧ r.blk = m.blocks.size := by
  unfold Mem.malloc at h
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, Nat.not_le.mpr hn, ite_false] at h
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
  refine ⟨fun d' hd => ?_, rfl⟩
  cases hd
  simp [Mem.meta?]

/-- **A successful `realloc`'s block holds `n` bytes from its start**: a fresh block (`malloc`),
never null in a well-formed memory. -/
theorem realloc_dst {m m' : Mem} {p : PPtr} {n c : Nat} {r : Ptr} (hw : m.Wf)
    (hn : n < Mem.maxAlloc) (h : m.realloc p n true c = .ok (r, m')) : DstIn (.val r) n m' := by
  unfold Mem.realloc at h
  by_cases hnull : p = .val Ptr.null ∨ p = .noprov 0
  · simp only [hnull, ite_true, bind, Except.bind] at h
    exact (malloc_dst hn h).1
  simp only [hnull, ite_false, bind, Except.bind] at h
  cases p with
  | poison => simp at h
  | noprov _ => simp at h
  | val q =>
    simp only [pure, Except.pure] at h
    split at h
    · split at h
      · split at h
        · cases h
        split at h
        · cases h
        · rename_i r' hres
          obtain ⟨r₁, m₁⟩ := r'
          obtain ⟨hd, hb⟩ := malloc_dst hn hres
          split at h
          · rename_i hnul
            exfalso
            simp only at hnul
            subst hnul
            have hs : (m.setLive q.blk .freed).blocks.size = m.blocks.size := by
              simp [Mem.setLive, Mem.modifyMeta]
            have h0 : (0 : Nat) = m.blocks.size := by rw [← hs, ← hb]; rfl
            exact absurd h0 (Nat.ne_of_lt hw.nonnull)
          · cases h
            intro d' hd'
            cases hd'
            obtain ⟨k, hk, hb'⟩ := hd r₁ rfl
            exact ⟨k, by rw [Mem.meta?_writeBytes]; exact hk, hb'⟩
      · cases h
    · cases h

/-- **A successful `realloc`'s copy mask** (`Libc.execAlloc`'s `realloc` after its checks): the
read of the old block's `count ≤ n` bytes returns offsets of that range (`kt_checkEffect_range`),
and the new block holds `n` bytes from its start (`realloc_dst`), so the mask lands inside it. The
free's guard `g` (`freeGuard`), then the step's decided UB (`b₁` … `b₄ why`, the last given the
guard's verdict) and the copy's cap (`b₅`, `b₆`), run between the read and the copy (C17
7.22.3.5p2); then any continuation `k` that keeps `Mem.Wf` (the `errno` check, the result). -/
theorem wfK_reallocTail {p : PPtr} {count n : Nat} {ok d : Bool} {g : M (Option String)}
    {b₁ b₂ b₃ b₅ b₆ : M Unit} {b₄ : Option String → M Unit} {k : Option String → Ptr → M β}
    (h : (ok && decide (n < Mem.maxAlloc) && count != 0) = true) (hc : count ≤ n)
    (hg : WfK (Option String) g) (hb₁ : WfK Unit b₁) (hb₂ : WfK Unit b₂) (hb₃ : WfK Unit b₃)
    (hb₄ : ∀ why, WfK Unit (b₄ why)) (hb₅ : WfK Unit b₅) (hb₆ : WfK Unit b₆)
    (hk : ∀ why r, WfK β (k why r)) :
    WfK β (checkEffect p count false d >>= fun ur =>
      g >>= fun why => b₁ >>= fun _ => b₂ >>= fun _ => b₃ >>= fun _ => b₄ why >>= fun _ =>
      b₅ >>= fun _ => b₆ >>= fun _ => chooseInt >>= fun c =>
      IR.liftMem (fun x => x.realloc p n ok c) >>= fun r =>
      if ur.isEmpty = true then k why r
      else IR.memWrite (fun mm => .ok (mm.maskCopied (.val r) p ur)) >>= fun _ => k why r) := by
  obtain ⟨⟨hok, hn⟩, -⟩ : (ok = true ∧ n < Mem.maxAlloc) ∧ count ≠ 0 := by simpa using h
  subst hok
  refine KT.bind (kt_checkEffect_range (p := p) (n := count) (wr := false) (d := d)
    (R := fun mm => mm.Wf)) fun ur => ?_
  refine KT.intro fun s₀ ⟨hw, hr⟩ => ?_
  refine KT.conseq (P := fun s => s.mem.Wf) ?_ (fun _ h => by subst h; exact hw) fun _ _ h => h
  refine KT.bind hg fun why => ?_
  refine KT.bind hb₁ fun _ => ?_
  refine KT.bind hb₂ fun _ => ?_
  refine KT.bind hb₃ fun _ => ?_
  refine KT.bind (hb₄ why) fun _ => ?_
  refine KT.bind hb₅ fun _ => ?_
  refine KT.bind hb₆ fun _ => ?_
  refine KT.bind WfK.chooseInt fun c => ?_
  refine KT.bind (R := fun r s => s.mem.Wf ∧ DstIn (.val r) n s.mem)
    (KT.liftMem fun s h r mm hm => ⟨h.realloc hm, realloc_dst h hn hm⟩) fun r => ?_
  split
  · exact (hk why r).conseq (fun _ h => h.1) fun _ _ h => h
  · refine KT.bind ((kt_maskCopied_wf (w := Who.main) (.val r) p ur).conseq (fun _ h => ⟨h.1, ?_⟩)
      fun _ _ h => h) fun _ => hk why r
    exact maskIn_of_dst (n := n) (fun s' hs' y hy => by
      have := hr s' hs' y hy; omega) fun _ => h.2

theorem _root_.LLVM2Lean.IR.Mem.Wf.storeCount {mm mm' : Mem} {sp : Libc.Spec} {a : Libc.Arg}
    {n : Nat} (hw : mm.Wf) (h : Libc.storeCount mm sp a n = .ok mm') : mm'.Wf := by
  unfold Libc.storeCount at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      exact hw.store h

theorem _root_.LLVM2Lean.IR.Mem.Wf.formatGo (bulk : Option Nat) : ∀ (n : Nat) (fmt : List Char)
    (args : List Libc.Arg) (out : Array Char) (mem : Mem) (acc : List Libc.Acc) (dfr blind : Bool)
    {r : Array Char × Mem × List Libc.Acc}, mem.Wf →
    Libc.format.go bulk n fmt args out mem acc dfr blind = .ok r → r.2.1.Wf
  | 0, _, _, _, _, _, _, _, _, _, h => by unfold Libc.format.go at h; cases h
  | n + 1, fmt, args, out, mem, acc, dfr, blind, r, hw, h => by
    unfold Libc.format.go at h
    split at h
    · cases h
    · cases h; exact hw
    · exact Mem.Wf.formatGo bulk _ _ _ _ _ _ _ _ hw h
    · dsimp only at h
      obtain ⟨⟨sp, cs⟩, -, h⟩ := except_bind_ok h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · obtain ⟨mem', hs, h⟩ := except_bind_ok h
          obtain ⟨_, -, h⟩ := except_bind_ok h
          exact Mem.Wf.formatGo bulk _ _ _ _ _ _ _ _ (hw.storeCount hs) h
        · obtain ⟨_, -, h⟩ := except_bind_ok h
          split at h
          · obtain ⟨_, -, h⟩ := except_bind_ok h
            obtain ⟨_, -, h⟩ := except_bind_ok h
            obtain ⟨_, -, h⟩ := except_bind_ok h
            exact Mem.Wf.formatGo bulk _ _ _ _ _ _ _ _ hw h
          · obtain ⟨_, -, h⟩ := except_bind_ok h
            exact Mem.Wf.formatGo bulk _ _ _ _ _ _ _ _ hw h
    · exact Mem.Wf.formatGo bulk _ _ _ _ _ _ _ _ hw h

/-- **`printf`'s formatting, then its continuation**: the memory `Libc.format` returns is
well-formed (`%n` stores, `Mem.Wf.formatGo`), so the continuation may install it. -/
theorem wfK_format_bind {fmt : List Char} {tys : List Libc.Arg} {b : Option Nat}
    {k : Array Char × Mem × List Libc.Acc → M β}
    (hk : ∀ out mem accs, mem.Wf → WfK β (k (out, mem, accs))) :
    WfK β (getMem >>= fun mm => IR.liftExcept (Libc.format mm fmt tys b) >>= k) := by
  refine KT.bind (R := fun mm s => mm = s.mem ∧ s.mem.Wf) (KT.conseq KT.getMem (fun _ h => h)
    fun _ _ h => h) fun mm => ?_
  refine KT.bind (R := fun r s => s.mem.Wf ∧ r.2.1.Wf) (KT.liftExcept fun s ⟨hm, hs⟩ r hr =>
    ⟨hs, Mem.Wf.formatGo b _ _ _ _ _ _ _ _ (hm ▸ hs) hr⟩) fun r => ?_
  obtain ⟨out, mem, accs⟩ := r
  exact KT.intro fun s₀ ⟨hs, hm⟩ => (hk out mem accs hm).conseq (fun _ h => h ▸ hs)
    fun _ _ h => h

theorem wfK_setMemOf {mm : Mem} (h : mm.Wf) : WfK Unit (IR.setMem mm : M Unit) :=
  KT.modify fun _ _ => h

/-- The walk of a built-in's run: `printf`'s installed memory (`wfK_format_bind`), the other
steps' leaves. -/
macro "libc_wf_walk" : tactic => `(tactic| repeat' (first
  | (with_reducible refine wfK_cAreaRead_bind fun _ => ?_)
  | (with_reducible refine wfK_format_bind fun _ _ _ _ => ?_)
  | (with_reducible refine
      wfK_reallocTail ‹_› (Nat.min_le_right _ _) ?_ ?_ ?_ ?_ (fun _ => ?_) ?_ ?_ fun _ _ => ?_)
  | (with_reducible refine wfK_setMemOf ?_; assumption)
  | ((with_reducible change WfK _ _); wf_struct)
  | wf_leaf))

theorem wfK_maskCopiedNil {d s : PPtr} :
    WfK Unit (IR.memWrite fun mm => .ok (mm.maskCopied d s []) : M Unit) :=
  WfK.memWrite fun _ _ h hm => by cases hm; exact h.maskCopied fun _ _ _ _ _ hy => nomatch hy

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_maskCopiedNil)

theorem wfK_reallocM {p : PPtr} {n : Nat} {ok : Bool} {c : Nat} :
    WfK _ (IR.liftMem fun mm => mm.realloc p n ok c : M Ptr) :=
  WfK.liftMem fun _ _ _ h hm => h.realloc hm

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_reallocM)

theorem wfK_libcRealloc {cfg : SemCfg} {e : EnvFrame} {dc : Decl} {p n : Val} :
    WfK _ (Libc.execAlloc cfg .realloc e dc [p, n] : M _) := by
  delta Libc.execAlloc; dsimp (config := { zeta := false }) only
  refine WfK.bind ?_ fun n => ?_
  · wf_walk
  refine WfK.bind ?_ fun p => ?_
  · wf_walk
  refine WfK.bind ?_ fun p => ?_
  · wf_walk
  -- The fixed fields `deallocArg` reads; the rest holds for any pointer it gives.
  refine WfK.bind ?_ fun k => ?_
  · wf_walk
  extract_lets p jp; clear_value p
  split
  · libc_wf_walk
  · -- The rest after the old block's size, a join point: walked once, not once per case.
    have hjp : ∀ old, WfK _ (jp old) := by
      intro old; simp only [jp, pure_bind, Functor.mapRev, access_mem, memAccess]; libc_wf_walk
    clear_value jp
    repeat' (first | with_reducible exact hjp _ | libc_wf_walk)
/-! The walks below take an `if` whole (`WfK.ite_of`, `ViewK.ite_of`) rather than by `split`, which
rewrites the whole goal, and close a bind after a throw at once (`WfK.throw_bind` …) rather than
walking its continuation, which a `do` block's join point repeats after each throwing branch. -/

theorem WfK.ite_of {α : Type} {c : Prop} [Decidable c] {x y : M α} (hx : WfK α x) (hy : WfK α y) :
    WfK α (if c then x else y) := by
  split <;> assumption

theorem WfK.throw_bind {α β : Type} (e : Outcome) {f : α → M β} :
    WfK β ((MonadExcept.throw e : M α) >>= f) :=
  KT.throw_bind e
theorem WfK.ub_bind {α β : Type} (w : String) {f : α → M β} : WfK β ((IR.ub w : M α) >>= f) :=
  WfK.throw_bind _
theorem WfK.unsupported_bind {α β : Type} (w : String) {f : α → M β} :
    WfK β ((IR.unsupported w : M α) >>= f) :=
  WfK.throw_bind _

theorem ViewK.ite_of {α : Type} {c : Prop} [Decidable c] {x y : M α} (hx : ViewK α x)
    (hy : ViewK α y) : ViewK α (if c then x else y) := by
  split <;> assumption

theorem ViewK.throw_bind {α β : Type} (e : Outcome) {f : α → M β} :
    ViewK β ((MonadExcept.throw e : M α) >>= f) :=
  ViewK.of_run fun _ _ _ hs => hs
theorem ViewK.ub_bind {α β : Type} (w : String) {f : α → M β} :
    ViewK β ((IR.ub w : M α) >>= f) :=
  ViewK.throw_bind _
theorem ViewK.unsupported_bind {α β : Type} (w : String) {f : α → M β} :
    ViewK β ((IR.unsupported w : M α) >>= f) :=
  ViewK.throw_bind _

/-- `wf_struct` with each `if` taken whole (`WfK.ite_of`) and without its `simp only [access_mem,
memAccess]`, for a walk whose goal was normalised once before (`libc_wf_body_ite`). -/
macro "wf_struct_ite" : tactic => `(tactic| first
  | with_reducible refine WfK.forIn_list fun _ _ => ?_
  | with_reducible refine WfK.mapM_list fun _ => ?_
  | with_reducible refine WfK.foldlM_list fun _ _ => ?_
  | with_reducible refine WfK.bind ?_ fun _ => ?_
  | with_reducible refine WfK.map _ ?_
  | with_reducible refine WfK.discard ?_
  | with_reducible refine WfK.ite_of ?_ ?_
  | split
  | dsimp only)

/-- `libc_wf_body` with a bind after a throw closed at once (`WfK.throw_bind` …) and `ifs` taken
whole (`wf_struct_ite`): `printf`'s case (`wfK_libcPrintf`). -/
macro "libc_wf_body_ite " c:ident : tactic => `(tactic| (
  delta $c:ident; dsimp only
  try simp only [pure_bind, Functor.mapRev, access_mem, memAccess, wholeMem_mem]
  repeat' (first
    | with_reducible exact WfK.throw_bind _
    | with_reducible exact WfK.ub_bind _
    | with_reducible exact WfK.unsupported_bind _
    | (with_reducible refine wfK_cAreaRead_bind fun _ => ?_)
    | (with_reducible refine wfK_format_bind fun _ _ _ _ => ?_)
    | (with_reducible refine wfK_setMemOf ?_; assumption)
    | ((with_reducible change WfK _ _); wf_struct_ite)
    | wf_leaf)
  all_goals ((with_reducible change CopyK _ _ _ _); copyk_close)))

/-- The body of a family's case (`Libc.execAlloc` …): the call unfolded, its requests normalised,
the walk. -/
macro "libc_wf_body " c:ident : tactic => `(tactic| (
  delta $c:ident; dsimp only
  try simp only [pure_bind, Functor.mapRev, access_mem, memAccess, wholeMem_mem]
  libc_wf_walk
  all_goals ((with_reducible change CopyK _ _ _ _); copyk_close)))

section Shapes
variable {cfg : SemCfg} {e : EnvFrame} {dc : Decl} {a b : Val}

set_option linter.unusedSimpArgs false

/-! A family's longer cases are their own declarations: `calloc`, the sized `operator delete` and
`delete[]` (`deleteChecked`), `printf` over any arguments; `realloc` is `wfK_libcRealloc`. Each
family is one declaration over every built-in and argument shape (`Libc.exec` dispatches to it,
`wfK_libcExec`). -/

theorem wfK_libcCalloc : WfK _ (Libc.execAlloc cfg .calloc e dc [a, b] : M _) := by
  libc_wf_body Libc.execAlloc
theorem wfK_libcDeleteSized : WfK _ (Libc.execAlloc cfg .deleteSized e dc [a, b] : M _) := by
  libc_wf_body Libc.execAlloc
theorem wfK_libcDeleteArrSized : WfK _ (Libc.execAlloc cfg .deleteArrSized e dc [a, b] : M _) := by
  libc_wf_body Libc.execAlloc

/-- **The heap built-ins keep `Mem.Wf`** (`Libc.execAlloc`): fresh and freed blocks, `realloc`'s
copy mask (`wfK_reallocTail`). One case per built-in, split by its arguments' shape (a function
outside the family reduces to the fall-through at once). -/
theorem wfK_libcAlloc (f : Libc.Fn) (args : List Val) :
    WfK _ (Libc.execAlloc cfg f e dc args : M _) := by
  cases f
  case malloc | free | new | newArr | delete | deleteArr =>
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> libc_wf_body Libc.execAlloc
  case calloc | realloc | deleteSized | deleteArrSized =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> first
      | with_reducible exact wfK_libcCalloc
      | with_reducible exact wfK_libcRealloc
      | with_reducible exact wfK_libcDeleteSized
      | with_reducible exact wfK_libcDeleteArrSized
      | libc_wf_body Libc.execAlloc
  all_goals libc_wf_body Libc.execAlloc

/-- **The built-ins that end the program keep `Mem.Wf`** (`Libc.execEnd`). -/
theorem wfK_libcEnd (f : Libc.Fn) (args : List Val) : WfK _ (Libc.execEnd f args : M _) := by
  cases f
  case exit => rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> libc_wf_body Libc.execEnd
  case abort | terminate => rcases args with _ | ⟨a, rest⟩ <;> libc_wf_body Libc.execEnd
  case assertFail =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨d', rest⟩⟩⟩⟩⟩ <;>
      libc_wf_body Libc.execEnd
  all_goals libc_wf_body Libc.execEnd

/-- `printf` over any arguments (`Libc.execStdio`'s `fmt :: rest` arm). -/
theorem wfK_libcPrintf (args : List Val) : WfK _ (Libc.execStdio cfg .printf e dc args : M _) := by
  rcases args with _ | ⟨a, rest⟩ <;> libc_wf_body_ite Libc.execStdio

/-- **The output built-ins keep `Mem.Wf`** (`Libc.execStdio`): `printf`'s installed memory
(`wfK_format_bind`). -/
theorem wfK_libcStdio (f : Libc.Fn) (args : List Val) :
    WfK _ (Libc.execStdio cfg f e dc args : M _) := by
  cases f
  case printf => exact wfK_libcPrintf args
  case puts | putchar => rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> libc_wf_body Libc.execStdio
  all_goals libc_wf_body Libc.execStdio

/-- **The `<string.h>` built-ins keep `Mem.Wf`** (`Libc.execString`): a copy's read area and its
write (`wfK_cAreaRead_bind`, `kt_copyWriteG`), `memset`. -/
theorem wfK_libcString (f : Libc.Fn) (args : List Val) :
    WfK _ (Libc.execString cfg f args : M _) := by
  cases f
  case memcpy | memmove | memset =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> libc_wf_body Libc.execString
  case strlen => rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> libc_wf_body Libc.execString
  all_goals libc_wf_body Libc.execString

/-- **The string readers keep `Mem.Wf`** (`Libc.execStrRead`): they only read
(`viewK_execStrRead`). -/
theorem wfK_libcStrRead (op : Libc.StrReadFn) (args : List Val) :
    WfK _ (Libc.execStrRead cfg op args : M _) :=
  ViewK.wfK viewK_execStrRead

/-! The string writers' steps (`IR/Sem/Libc/StrWrite.lean`): reads, `memcpy`'s copy (`copyArea`,
`copyNew`, walked as `memcpy`'s), a store (`storeBytes`, `Mem.Wf.storeVia`). -/

theorem viewK_overlapUB {what : String} {d : Ptr} {nd : Nat} {s : Ptr} {ns : Nat} :
    ViewK _ (Libc.overlapUB what d nd s ns : M Unit) := by
  unfold Libc.overlapUB; view_walk

theorem viewK_readStrN {p : Val} {n : Nat} : ViewK _ (Libc.readStrN p n : M _) := by
  unfold Libc.readStrN; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_overlapUB)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_readStrN)

theorem wfK_copyArea {what : String} {dst src : Val} {n : Nat} :
    WfK _ (Libc.copyArea cfg what dst src n : M _) := by
  libc_wf_body Libc.copyArea

theorem wfK_copyNew {what : String} {dst src : Val} {n : Nat} :
    WfK _ (Libc.copyNew cfg what dst src n : M _) := by
  libc_wf_body Libc.copyNew

theorem wfK_storeBytes {d : PPtr} {bs : List UInt8} : WfK Unit (Libc.storeBytes d bs : M Unit) := by
  unfold Libc.storeBytes
  simp only [access_mem, memAccess_store]
  exact WfK.memWrite fun _ _ h hm => h.storeVia hm

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_copyArea)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_copyNew)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_storeBytes)

theorem wfK_putStr {what : String} {dst src : Val} {bs : List UInt8} {m rd : Nat} :
    WfK _ (Libc.putStr cfg what dst src bs m rd : M _) := by
  unfold Libc.putStr; wf_walk

theorem wfK_dupOut {what : String} {src : Val} {sq : Ptr} {bs : List UInt8} {m rd : Nat} :
    WfK _ (Libc.dupOut cfg e dc what src sq bs m rd : M _) := by
  unfold Libc.dupOut; wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_putStr)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_dupOut)

/-- **The string writers keep `Mem.Wf`** (`Libc.execStrWrite`): reads, checks, then one copy
(`wfK_copyArea`, `wfK_copyNew`), store (`wfK_storeBytes`) or `memset`. -/
theorem wfK_libcStrWrite (op : Libc.StrWriteFn) (args : List Val) :
    WfK _ (Libc.execStrWrite cfg op e dc args : M _) := by
  unfold Libc.execStrWrite; wf_walk

/-- **The environment's searches keep `Mem.Wf`** (`Libc.execEnv`): they only read
(`viewK_execEnv`). -/
theorem wfK_libcEnv (m : Module) (op : Libc.EnvFn) (args : List Val) :
    WfK _ (Libc.execEnv m op args : M _) :=
  ViewK.wfK viewK_execEnv

/-- **The `<math.h>` built-ins keep `Mem.Wf`** (`Libc.execMath`): they access no memory. -/
theorem wfK_libcMath (op : LibmFn) (t : FTy) (args : List Val) :
    WfK _ (Libc.execMath cfg op t args : M _) := by
  cases op
  case copysign =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> libc_wf_body Libc.execMath
  all_goals rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> libc_wf_body Libc.execMath

/-! ### The OS library's instance and one system call (`Sem/Sys/Ops.lean`)

Its leaves (`wfK_osReq`, `wfK_onMain`, `wfK_draw`, `wfK_ensureStarted`, …) are in
`IR/CallKept/WfIntrinsic.lean`, whose walk of the raw entry needs them. -/

/-- The caller's bytes read (`Sys.copyIn`, `Libc.readArea`). -/
theorem wfK_copyIn {cfg : SemCfg} {p : Val} {n : Nat} :
    WfK _ (Sys.copyIn cfg p n : M (List UInt8)) := by
  unfold Sys.copyIn; wf_walk
/-- The bytes stored for the caller (`Sys.copyOut`, `Libc.storeBytes`). -/
theorem wfK_copyOut {cfg : SemCfg} {p : Val} {bs : List UInt8} :
    WfK _ (Sys.copyOut cfg p bs : M Unit) := by
  unfold Sys.copyOut; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_copyIn)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_copyOut)
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`). -/
theorem wfK_osRun {cfg : SemCfg} {A R : Type} {sp : OS.Spec PosixExt A Val R} {a : A} :
    WfK _ ((Sys.osOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_osRun)
/-- One section of a call (`Sys.runSection`). -/
theorem wfK_runSection {cfg : SemCfg} {c : OS.Linux.Call Val} :
    WfK _ (Sys.runSection cfg c : M Sys.Ret) := by
  unfold Sys.runSection; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_runSection)
/-- **A call that goes on in a later step** (`Sys.resume`) keeps the memory well formed. -/
theorem wfK_sysResume {cfg : SemCfg} {c : OS.Linux.Call Val} :
    WfK _ (Sys.resume cfg c : M Sys.Ret) := by
  unfold Sys.resume; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_sysResume)
/-- **A system call through the kernel's table** (`Sys.exec`) keeps the memory well formed. -/
theorem wfK_sysExec {cfg : SemCfg} {pointer : Nat → Val} {n : Nat} {args : List Nat} :
    WfK _ (Sys.exec cfg pointer n args : M Sys.Ret) := by
  unfold Sys.exec; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_sysExec)

/-! S36: the POSIX entry (`IR/Sem/Sys/Posix.lean`) -/
theorem wfK_posixWords {op : Libc.PosixFn} {args : List Val} :
    WfK _ (Sys.posixWords op args : M (List Nat)) := by
  unfold Sys.posixWords Sys.posixNat; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_posixWords)
/-- R2, a buffer valid for its declared length (`Sys.checkBuffer`): checks only. -/
theorem wfK_checkBuffer {op : Libc.PosixFn} {dc : Decl} {args : List Val} :
    WfK _ (Sys.checkBuffer op dc args : M Unit) := by
  unfold Sys.checkBuffer Sys.posixNat; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_checkBuffer)
theorem wfK_posixFinish {op : Libc.PosixFn} {e : EnvFrame} {dc : Decl} {r : Sys.Ret} :
    WfK _ (Sys.posixFinish op e dc r : M Libc.Res) := by
  unfold Sys.posixFinish; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_posixFinish)
/-- **A POSIX entry keeps the memory well formed** (`Sys.execPosix`). -/
theorem wfK_execPosix {cfg : SemCfg} {op : Libc.PosixFn} {e : EnvFrame} {dc : Decl}
    {args : List Val} : WfK _ (Sys.execPosix cfg op e dc args : M Libc.Res) := by
  unfold Sys.execPosix; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_execPosix)
/-! End of S36's POSIX block -/
/-! `syscall()` (`IR/Sem/Sys/Posix.lean`) -/
/-- **`syscall()` keeps the memory well formed** (`Sys.execSyscall`): the raw entry's sections
(`wfK_rawSection`, `wfK_rawResume`), then `errno` on an error word. -/
theorem wfK_execSyscall {cfg : SemCfg} {e : EnvFrame} {dc : Decl} {args : List Val} :
    WfK _ (Sys.execSyscall cfg e dc args : M Libc.Res) := by
  unfold Sys.execSyscall Sys.syscallStart Sys.syscallFinish
  repeat' (first
    | with_reducible exact wfK_ensureStarted
    | with_reducible exact wfK_rawSection
    | with_reducible exact wfK_rawResume
    | wf_struct
    | wf_leaf)
/-- A start vector's block (`Mem.allocGlobal`, in the default space, for every thread). -/
theorem wfK_allocGlobalM {size align : Nat} {ro : Bool} {c : Nat} {u : Bool} :
    WfK _ (IR.liftMem fun mm => mm.allocGlobal size align ro c u 0 .all : M Ptr) :=
  WfK.liftMem fun _ _ _ h hm => h.allocGlobal hm
/-- A start vector's contents (`Mem.initGlobal`). -/
theorem wfK_initGlobalM {b : BlockId} {t : Ty} {v : Val} :
    WfK _ (IR.memWrite fun mm => mm.initGlobal b t v : M Unit) :=
  WfK.memWrite fun _ _ h hm => h.initGlobal hm
/-- **A start vector keeps `Mem.Wf`** (`Libc.startVec`): two fresh global blocks, then their
contents. -/
theorem wfK_startVec (n : Nat) (ro : Bool) : WfK _ (Libc.startVec n ro : M _) := by
  unfold Libc.startVec
  repeat' (first
    | with_reducible exact WfK.chooseEnvs _
    | with_reducible exact wfK_allocGlobalM
    | with_reducible exact wfK_initGlobalM
    | libc_wf_walk)

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_startVec _ _)

/-- **The start built-ins keep `Mem.Wf`** (`Libc.execStart`): fresh global blocks, then their
initial contents (`wfK_startVec`). -/
theorem wfK_libcStart (op : Libc.StartFn) (args : List Val) :
    WfK _ (Libc.execStart op args : M _) := by
  cases op <;> rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> libc_wf_body Libc.execStart

/-- **The ctype built-ins keep `Mem.Wf`** (`Libc.execCtype`): they access no memory. -/
theorem wfK_libcCtype (m : Module) (op : Libc.CtypeFn) (args : List Val) :
    WfK _ (Libc.execCtype cfg m op args : M _) := by
  cases op <;> rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> libc_wf_body Libc.execCtype
/-- The end of a `strto*` call (`Libc.convEnd`): the store into `*endptr` (`Mem.Wf.storeVia`), then
`errno` (`wfK_errnoSet`). -/
theorem wfK_convEnd {q : Ptr} {len k : Nat} {ep : Val} {code : Option Nat} :
    WfK _ (Libc.convEnd e dc q len k ep code : M Unit) := by
  unfold Libc.convEnd
  try simp only [access_mem, memAccess_store]
  repeat' (first
    | (exact WfK.memWrite fun _ _ h hm => h.storeVia hm)
    | with_reducible exact wfK_errnoSet
    | libc_wf_walk)

/-- **The conversions keep `Mem.Wf`** (`Libc.execConv`): their reads, then `*endptr` and `errno`
(`wfK_convEnd`). The walk is `libc_wf_body_ite`'s: a bind after a throw closed at once, each `if`
taken whole (`wf_struct_ite`), without a `simp` at each step. -/
theorem wfK_libcConv (op : Libc.ConvFn) (args : List Val) :
    WfK _ (Libc.execConv e dc op args : M _) := by
  unfold Libc.execConv
  repeat' (first
    | with_reducible exact wfK_convEnd
    | with_reducible exact WfK.throw_bind _
    | with_reducible exact WfK.ub_bind _
    | with_reducible exact WfK.unsupported_bind _
    | (with_reducible refine wfK_cAreaRead_bind fun _ => ?_)
    | ((with_reducible change WfK _ _); wf_struct_ite)
    | wf_leaf)
/-! The fortified names (`IR/Sem/Libc/Fortify.lean`): reads, then the base built-in's run. -/

theorem viewK_chkReach {op : Libc.ChkFn} {args : List Val} :
    ViewK _ (Libc.chkReach op args : M _) := by
  unfold Libc.chkReach; view_walk

theorem viewK_chkBound {op : Libc.ChkFn} {args : List Val} :
    ViewK _ (Libc.chkBound op args : M _) := by
  unfold Libc.chkBound; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_chkReach)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_chkBound)

/-- The base built-in of a fortified name (`Libc.execChkBase`): `wfK_libcString` or
`wfK_libcStrWrite`. -/
theorem wfK_execChkBase (op : Libc.ChkFn) (args : List Val) :
    WfK _ (Libc.execChkBase cfg op e dc args : M _) := by
  cases op <;> first | exact wfK_libcString _ _ | exact wfK_libcStrWrite _ _

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_execChkBase _ _)

/-- **The fortified names keep `Mem.Wf`** (`Libc.execChk`): the reach's reads, the bar, then the
base built-in (`wfK_execChkBase`). -/
theorem wfK_libcChk (op : Libc.ChkFn) (args : List Val) :
    WfK _ (Libc.execChk cfg op e dc args : M _) := by
  unfold Libc.execChk; wf_walk

/-- A search of `strtok` (`Libc.tokStep`): its reads, then the NUL and the saved pointer, two
stores (`Mem.Wf.storeVia`). -/
theorem wfK_tokStep {s d : Val} {cell : Option Ptr} {sp : Val} :
    WfK _ (Libc.tokStep s d cell sp : M Val) := by
  unfold Libc.tokStep
  try simp only [wholeMem_mem, access_mem, memAccess_store, memAccess_initGlobal]
  -- One walk, the two stores and the binds tried first: `libc_wf_walk` would try every `wf_leaf`
  -- rule on each store before giving it up, which is most of this proof's cost.
  repeat' (first
    | with_reducible exact wfK_initGlobalA
    | (with_reducible exact WfK.memWrite fun _ _ h hm => h.storeVia hm)
    | with_reducible refine WfK.bind ?_ fun _ => ?_
    | with_reducible exact Closed.pure _
    | ((with_reducible change WfK _ _); wf_struct)
    | wf_leaf
    | (exact WfK.memWrite fun _ _ h hm => h.storeVia hm))
/-- The load of `strtok_r`'s `*saveptr` (`Libc.loadSaved`): a read. -/
theorem wfK_loadSaved {sp : Val} : WfK _ (Libc.loadSaved sp : M Val) := by
  refine ViewK.wfK ?_
  unfold Libc.loadSaved
  repeat' (first | view_struct | with_reducible exact viewK_poisonInits | view_leaf)
/-- A load of a saved pointer (`Libc.execLibState`): a read. -/
theorem wfK_libStateLoad {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat} {ur : List Nat}
    {ao : Option Atomic} {bar : List (Nat × Nat)} :
    WfK _ (LHeap.access w (.load sp t p a ur ao bar) : M Val) :=
  ViewK.wfK viewK_loadReq
/-- The deferred UB after that load (`poisonInits`): a read. -/
theorem wfK_libStatePoison {pz : Option InitPz} : WfK _ (poisonInits pz : M Unit) :=
  ViewK.wfK viewK_poisonInits

/-- **The library-state functions keep `Mem.Wf`** (`Libc.execLibState`): a load of the saved
pointer, then a search (`wfK_tokStep`); `strerror` allocates its message's block, frees the last
one, then writes both whole (`wfK_initGlobalA`). -/
theorem wfK_libcLibState (m : Module) (op : Libc.LibStateFn) (args : List Val) :
    WfK _ (Libc.execLibState cfg m op args : M _) := by
  cases op <;> rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, rest⟩⟩⟩⟩ <;>
    (delta Libc.execLibState; dsimp only) <;>
    repeat' (first
      | with_reducible exact wfK_tokStep
      | with_reducible exact wfK_loadSaved
      | with_reducible exact wfK_libStateLoad
      | with_reducible exact wfK_libStatePoison
      | with_reducible exact wfK_initGlobalA
      | libc_wf_walk)
/-- **`__errno_location` keeps `Mem.Wf`** (`Libc.execErrno`): it reads the state only. -/
theorem wfK_libcErrno (args : List Val) : WfK _ (Libc.execErrno args : M _) := by
  unfold Libc.execErrno; wf_walk

end Shapes

/-- **A built-in's run keeps `Mem.Wf`** (`Libc.exec`), family by family: the heap functions' fresh
and freed blocks (`wfK_libcAlloc`), the copies' masks and post-read poison (`wfK_libcString`), and
`printf`'s installed memory (`wfK_libcStdio`). -/
theorem wfK_libcExec (cfg : SemCfg) (m : Module) (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (args : List Val) :
    WfK _ (Libc.exec cfg m f e dc args : M _) := by
  cases f <;> delta Libc.exec <;> dsimp only <;> first
    | with_reducible exact wfK_libcAlloc _ _
    | with_reducible exact wfK_libcEnd _ _
    | with_reducible exact wfK_libcStdio _ _
    | with_reducible exact wfK_libcString _ _
    | with_reducible exact wfK_libcMath _ _ _
    | with_reducible exact wfK_libcStart _ _
    | with_reducible exact wfK_libcStrRead _ _
    | with_reducible exact wfK_libcStrWrite _ _
    | with_reducible exact wfK_libcCtype _ _ _
    | with_reducible exact wfK_libcConv _ _
    | with_reducible exact wfK_libcErrno _
    | with_reducible exact wfK_libcEnv _ _ _
    | with_reducible exact wfK_libcChk _ _
    | with_reducible exact wfK_libcLibState _ _ _
    | with_reducible exact wfK_execPosix
    | with_reducible exact wfK_execSyscall

theorem wfK_exitLimits (b : Bool) : WfK _ (exitLimits b : M Unit) := by
  unfold exitLimits; wf_walk

theorem wfK_withLimits {e : EnvFrame} {x : M α} {stays : α → Bool} (hx : WfK α x) :
    WfK α (withLimits e x stays) := by
  unfold withLimits
  repeat' (first
    | with_reducible exact hx
    | with_reducible exact wfK_exitLimits _
    | wf_struct
    | wf_leaf)

theorem viewK_checkArgs {what : String} {f : ParamAttrs → ParamAttrs} {ps : List ParamAttrs}
    {args : List Val} : ViewK _ (checkArgs what f ps args : M (List Val)) := by
  unfold checkArgs; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkArgs)

theorem wfK_libcPrelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    WfK _ (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude; wf_walk

theorem wfK_builtinResult {e : EnvFrame} {dc : Decl} {args : List Val} {v : Val} :
    WfK _ (builtinResult e dc args v : M Val) := by
  unfold builtinResult; wf_walk

/-! ## The C++ runtime -/

theorem wfK_release {p : Ptr} : WfK _ (Eh.release p : M Unit) := by
  unfold Eh.release; wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_release)

theorem wfK_ehExec {f : Eh.Fn} {args : List Val} : WfK _ (Eh.exec f args : M _) := by
  unfold Eh.exec
  -- The dispatch after the poison check, a join point: walked once, not once per branch.
  lift_lets; extract_lets jp
  have hjp : ∀ x, WfK _ (jp x) := by
    intro x; simp only [jp]
    repeat' (first
      | wf_struct
      | (unfold Eh.allocate)
      | (unfold Eh.free)
      | (unfold Eh.throw_)
      | (unfold Eh.getExceptionPtr)
      | (unfold Eh.beginCatch Eh.caught Eh.setCaught)
      | (unfold Eh.endCatch Eh.caught Eh.setCaught)
      | (unfold Eh.atexit)
      | wf_leaf)
  clear_value jp
  repeat' (first
    | with_reducible exact hjp _
    | wf_struct
    | (unfold Eh.allocate)
    | (unfold Eh.free)
    | (unfold Eh.throw_)
    | (unfold Eh.getExceptionPtr)
    | (unfold Eh.beginCatch Eh.caught Eh.setCaught)
    | (unfold Eh.endCatch Eh.caught Eh.setCaught)
    | (unfold Eh.atexit)
    | wf_leaf)

/-! ## The environment's action -/

/-- **A fresh environment block** (`freshEnvBlock`, its wholesale `setMem`): a new block (or
null), zeroed inside it when asked, escaped. -/
theorem wfK_freshEnvBlock {kind size c align : Nat} {esc z : Bool} {fill : Option Nat} :
    WfK _ (freshEnvBlock kind size c align esc z fill : M Ptr) := by
  unfold freshEnvBlock
  refine KT.bind (R := fun mm s => mm = s.mem ∧ s.mem.Wf)
    (KT.conseq KT.getMem (fun _ h => h) fun _ _ h => h) fun mm => ?_
  refine KT.bind (R := fun r s => s.mem.Wf ∧ r.2.Wf ∧
      (r.1 ≠ Ptr.null → ∃ k, r.2.meta? r.1.blk = some k ∧ 0 + size ≤ k.size))
    (KT.liftExcept fun s ⟨hm, hs⟩ r hr => ⟨hs, ?_⟩) fun r => ?_
  · subst hm
    obtain ⟨p, mm₁⟩ := r
    split at hr
    · have hw' := hs.allocGlobal hr
      unfold Mem.allocGlobal at hr
      obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hr
      exact ⟨hw', fun _ => by simp [Mem.meta?]⟩
    · have hw' := hs.allocGlobal hr
      unfold Mem.allocGlobal at hr
      obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hr
      exact ⟨hw', fun _ => by simp [Mem.meta?]⟩
    · have hw' := hs.malloc hr
      refine ⟨hw', fun hp => ?_⟩
      unfold Mem.malloc at hr
      split at hr
      · cases hr; exact absurd rfl hp
      · obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hr
        simp [Mem.meta?]
  · obtain ⟨p, mm₁⟩ := r
    refine KT.bind (R := fun _ s => s.mem.Wf) (KT.modify fun s ⟨_, hw₁, hk⟩ => ?_)
      fun _ => KT.pure _ fun _ h => h
    show Mem.Wf (if p = Ptr.null then mm₁ else _)
    split
    · exact hw₁
    · rename_i hp
      obtain ⟨k, hk, hb⟩ := hk hp
      have hz : (if z then mm₁.writeBytes p.blk 0 (List.replicate size (.ofBits 0)) else
          match fill with
          | some k => mm₁.writeBytes p.blk 0 (envFillBytes size k)
          | none => mm₁).Wf := by
        split
        · exact hw₁.writeBytes hk (by simpa using hb)
        · split
          · exact hw₁.writeBytes hk (by simpa [envFillBytes] using hb)
          · exact hw₁
      split
      · exact hz.escape _
      · exact hz

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_freshEnvBlock)

theorem wfK_envPtr : WfK _ (envPtr : M _) := by unfold envPtr; wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_envPtr)

theorem wfK_envVal {ptrOk : Bool} {a : ParamAttrs} {t : Ty} : WfK _ (envVal ptrOk a t : M _) := by
  unfold envVal; wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_envVal)

theorem wfK_envResult {fa : FnAttrs} {args : List Val} {ra : ParamAttrs} {t : Ty} :
    WfK _ (envResult fa args ra t : M _) := by
  unfold envResult; wf_walk

theorem viewK_beginExit {e : EnvFrame} {how : EnvExit} : ViewK _ (beginExit e how : M StepRes) := by
  unfold beginExit; view_walk

theorem viewK_envGuard {lim : Option Nat} {n : Nat} : ViewK _ (envGuard lim n : M Unit) := by
  unfold envGuard; view_walk

/-- **The environment's memory effect keeps `Mem.Wf`** (`envEffects`): escape (`Mem.Wf.envEscape`),
then havoc of the candidate blocks with one answer per byte and frees of heap blocks
(`Mem.Wf.envApply`). Sound's `ST.envEffects_wf` (`IR/Sound/Mem.lean`) is the same fact with no
`illFormed` failure; CallKept does not import it (sibling layers, 11.6 in `scripts/layers.py`), and a
`KT` allows every failure, so the escape's needs no proof. -/
theorem wfK_envEffects {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool} {lim : Option Nat} :
    WfK Unit (envEffects a args held frags roots scan live lim : M Unit) := by
  unfold envEffects
  refine KT.bind (R := fun mm _ => mm.Wf)
    (KT.conseq KT.getMem (fun _ h => h) fun _ _ h => h.1 ▸ h.2) fun mm => ?_
  refine KT.intro fun _ hmm => ?_
  refine KT.bind (R := fun m₁ _ => m₁.Wf) (KT.liftExcept fun _ _ _ he => hmm.envEscape he)
    fun m₁ => ?_
  refine KT.intro fun _ hw₁ => ?_
  refine KT.any_bind fun _ => ?_
  refine KT.bind (R := fun ans _ => ListRel (fun (bn : BlockId × Nat) (cs : List Nat) =>
      cs.length = bn.2) (m₁.havocPlan scan) ans)
    (ST.toKT ((ST.mapM_list (fun _ => True)
      (fun (bn : BlockId × Nat) (cs : List Nat) => cs.length = bn.2)
      fun bn _ => st_chooseEnvs (P := fun _ => True) (fun _ _ => trivial) bn.2).conseq
        (fun _ _ => trivial) fun _ _ h => h.1)) fun ans => ?_
  refine KT.intro fun _ hans => ?_
  refine KT.any_bind fun _ => ?_
  exact KT.setMem fun _ _ => hw₁.envApply fun x hx => Nat.le_of_eq (ListRel.mem_zip hans hx)

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_envResult)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_beginExit)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_envEffects)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_envExcEffects _ _ _ _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_envErrnoEffect _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_poisonInitializes _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_checkFinalize _ _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_checkEnvStep)

/-- An environment frame's holding of its arguments (`envHold`, `envRelease`) writes the state
outside the memory; its callback targets (`envTargets`) read the state. -/
theorem wfK_envHold {first inits : Bool} {ps : List ParamAttrs} {args : List Val} :
    WfK Unit (envHold first inits ps args : M Unit) := by
  unfold envHold; wf_walk

theorem wfK_envRelease {ps : List ParamAttrs} {args : List Val} {mem : MemEffects} :
    WfK Unit (envRelease ps args mem : M Unit) := by
  unfold envRelease; wf_walk

theorem wfK_envTargets : WfK (List FnId) (envTargets : M (List FnId)) := by
  unfold envTargets; wf_walk

/-- The first step's checks (`EnvFrame.firstChecks`) read the state and the answers. -/
theorem wfK_firstChecks {dc : Decl} {e : EnvFrame} :
    WfK EnvFrame (e.firstChecks dc : M EnvFrame) := by
  unfold EnvFrame.firstChecks; wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_firstChecks)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_envHold)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_envRelease)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_envTargets)

/-- The environment's first step (`wfK_envFrameStep`): its checks (`EnvFrame.firstChecks`), then the
action. Split on `EnvFrame.started`, so that the action after the first step's `if` is walked once
in each declaration, not twice in one. -/
theorem wfK_envFrameStepFirst (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame)
    (h : e.started = false) : WfK _ (EnvFrame.step cfg m dc e : M StepRes) := by
  unfold EnvFrame.step
  simp only [wholeMem_mem, h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  wf_walk

/-- A later step of the environment (`wfK_envFrameStep`): the action alone. -/
theorem wfK_envFrameStepLater (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame)
    (h : e.started = true) : WfK _ (EnvFrame.step cfg m dc e : M StepRes) := by
  unfold EnvFrame.step
  simp only [wholeMem_mem, h, Bool.not_true, Bool.not_false, ↓reduceIte]
  wf_walk

/-- **The environment's action keeps `Mem.Wf`** (`EnvFrame.step`): its `initializes` poison, its
memory effect (`envEffects`, `envExcEffects`), its record of what it got (`checkEnvStep`), fresh
environment blocks, and the parameters' ends. -/
theorem wfK_envFrameStep (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame) :
    WfK _ (EnvFrame.step cfg m dc e : M StepRes) := by
  cases h : e.started
  · exact wfK_envFrameStepFirst cfg m dc e h
  · exact wfK_envFrameStepLater cfg m dc e h

theorem viewK_exitStep {m : Module} {e : EnvFrame} {how : EnvExit} :
    ViewK _ (exitStep m e how : M StepRes) := by
  -- The handler's code is bound by a `match` whose throwing branches each continue into the rest
  -- (a join point): closed at their throw, the rest is walked once.
  unfold exitStep
  repeat' (first
    | with_reducible exact ViewK.throw_bind _
    | with_reducible exact ViewK.ub_bind _
    | with_reducible exact ViewK.unsupported_bind _
    | with_reducible refine ViewK.ite_of ?_ ?_
    | view_struct
    | view_leaf)

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_exitStep)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_envFrameStep _ _ _ _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_libcPrelude _ _ _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_builtinResult)
theorem wfK_withLimitsLibc {cfg : SemCfg} {m : Module} {f : Libc.Fn} {e : EnvFrame} {dc : Decl}
    {args : List Val} {stays : Libc.Res → Bool} :
    WfK _ (withLimits e (Libc.exec cfg m f e dc args) stays : M _) :=
  wfK_withLimits (wfK_libcExec _ _ _ _ _ _)

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_withLimitsLibc)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_libcExec _ _ _ _ _ _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_ehExec)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_exitLimits _)
theorem wfK_withLimitsEh {e : EnvFrame} {f : Eh.Fn} {args : List Val}
    {stays : Except Val Val → Bool} : WfK _ (withLimits e (Eh.exec f args) stays : M _) :=
  wfK_withLimits wfK_ehExec

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_withLimitsEh)

/-- **One step of an environment frame keeps `Mem.Wf`** (`envStep`): exit processing, a built-in
(`wfK_libcExec` under `withLimits`), a C++ runtime function (`wfK_ehExec`), or the environment's
action (`wfK_envFrameStep`). -/
theorem wfK_envStep (cfg : SemCfg) (m : Module) (e : EnvFrame) :
    WfK _ (envStep cfg m e : M StepRes) := by
  unfold envStep
  split
  · wf_walk
  refine WfK.bind ?_ fun dc => ?_
  · wf_walk
  -- A built-in's and a C++ runtime function's run after their first checks are join points:
  -- each is walked once, not once per branch of those checks.
  split
  · split
    · wf_walk
    refine WfK.bind ?_ fun args => ?_
    · wf_walk
    lift_lets; extract_lets jp
    have hjp : ∀ x, WfK _ (jp x) := by intro x; simp only [jp]; wf_walk
    clear_value jp
    repeat' (first | with_reducible exact hjp _ | wf_struct | wf_leaf)
  split
  · refine WfK.bind ?_ fun args => ?_
    · wf_walk
    lift_lets; extract_lets jp
    have hjp : ∀ x, WfK _ (jp x) := by intro x; simp only [jp]; wf_walk
    clear_value jp
    repeat' (first | with_reducible exact hjp _ | wf_struct | wf_leaf)
  wf_walk

/-- **An environment frame's resumption keeps `Mem.Wf`** (`EnvFrame.resume`): the returned
value's blocks escaped (`Mem.Wf.escapeVal`). -/
theorem wfK_envResume (e : EnvFrame) (r : Ret) : WfK _ (EnvFrame.resume e r : M _) := by
  unfold EnvFrame.resume; simp only [wholeMem_mem]
  repeat' (first
    | (with_reducible refine WfK.memWrite fun _ _ h hm => ?_
       cases hm; exact h.escapeVal)
    | wf_struct
    | wf_leaf)

/-! ## The frame invariant -/

/-- A frame step's postcondition in `wfInvL`, from `Mem.Wf` after the step. -/
theorem stepPost_wf (x : StepRes) (o : Orc) (s : St) (h : List Event) (hx : s.mem.Wf) :
    stepPost (fun (_ : CallFrame) (_ : Orc) s (_ : List Event) => s.mem.Wf)
      (fun (_ : Ret) (_ : Orc) s (_ : List Event) => s.mem.Wf)
      (fun (_ : CallFrame) (_ : CallTarget) => ⌜True⌝ ⊓ fun (_ : Orc) s (_ : List Event) =>
        s.mem.Wf) x o s h := by
  match x with
  | .inl _ => exact hx
  | .inr (.inl _) => exact hx
  | .inr (.inr (_, _)) =>
    simp only [stepPost_call, meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply,
      ofProp_prop_eq]
    exact ⟨trivial, hx⟩

end

/-- **`Mem.Wf` is a frame invariant of the layer semantics** `semL cfg m` (every outcome allowed):
no ghost, the same assertion on calls, results and frames, no fact on a suspended frame. Its
resumption frees each `byval` copy through the layer's guard (`wfK_fnResumeL`). -/
def wfInvL [Who] (cfg : SemCfg) (m : Module) :
    FrameInv Sound.DivOK Unit (semL cfg m) anyErr where
  pre _ _ _ s _ := s.mem.Wf
  post _ _ _ _ s _ := s.mem.Wf
  frame _ _ _ _ s _ := s.mem.Wf
  susp _ _ _ _ := True
  callee _ _ _ _ := ()
  init _ c := (viewK_init cfg m c).wfK
  fstep _ _ fr := by
    match fr with
    | .fn fr => exact ⟨fun o s hh hs => Triple.entails_wp_of_post (wfK_fnStep cfg m fr)
            (fun x o s h hx => stepPost_wf x o s h hx) o s hh hs⟩
    | .env e => exact ⟨fun o s hh hs => Triple.entails_wp_of_post (wfK_envStep cfg m e)
            (fun x o s h hx => stepPost_wf x o s h hx) o s hh hs⟩
  resume _ _ fr _ r _ := by
    match fr with
    | .fn fr => exact ⟨fun o s hh h => Triple.entails_wp_of_post (wfK_fnResumeL m fr r)
            (fun x _ _ _ hx => by cases x <;> exact hx) o s hh h⟩
    | .env e => exact ⟨fun o s hh h => Triple.entails_wp_of_post (wfK_envResume e r)
            (fun x _ _ _ hx => by cases x <;> exact hx) o s hh h⟩
  divPre _ _ := divOK_anyErr _
  divFrame _ _ _ := divOK_anyErr _

section
variable {w : Who}

/-- A call of the layer semantics keeps `Mem.Wf`. -/
theorem callBig_layer_wf (cfg : SemCfg) (m : Module) (c : CallTarget) :
    WfK Ret (callBig (semL cfg m) c) :=
  (wfInvL cfg m).callBig () c

end

end LLVM2Lean.IR.CallKept

namespace LLVM2Lean.IR

open LLVM2Lean FVM MemInst CallKept

variable {w : Who}

/-- **A whole call keeps `Mem.Wf`**: every call of every
module started in a well-formed memory ends, if it returns or unwinds to its caller, in one. The
call runs as its layer view (`Module.call_eq_layer`, from `OwnedLt`, which `Mem.Wf`'s `owned`
clause gives, `ownedLt_of_wf`), in
which each `byval` copy's free is guarded by its copy mark, and every step of the layer keeps
`Mem.Wf` (`wfInvL`), each write's bound threaded from the check that computed it. -/
theorem Module.call_wf (cfg : SemCfg) (m : Module) (c : CallTarget) :
    WfK Ret (Module.call cfg m c) :=
  KT.of_run fun o s hs => by
    rw [Module.call_eq_layer cfg m c o s (ownedLt_of_wf hs)]
    exact (callBig_layer_wf cfg m c).run hs

/-! ## The reference run

The machine above the start frame (`rootStack`) runs the entry call, then the start frame's exit
processing, whose exit handlers are calls; the whole-program run `IR.run` initialises the module
first, and `runAt` runs it from the empty memory. Each keeps `Mem.Wf`, through its layer view
(`runM_rootStack_eq_layer`, `IR/CallKept/Layer.lean`). -/

/-- The start frame's exit processing in the layer semantics keeps `Mem.Wf`: its resumption, then
the frame loop of the exit handlers, whose calls keep it (`wfInvL`, `FrameInv.contBig`). The call
`c` only names the invariant's instance: `wfInvL`'s assertions do not depend on it. -/
theorem resumeBig_rootStack_layer_wf (cfg : SemCfg) (m : Module) (c : CallTarget) (r : Ret) :
    WfK Ret (resumeBig (semL cfg m) rootStack r) := by
  rw [rootStack, resumeBig_cons]
  refine KT.bind (R := fun _ s => s.mem.Wf) ?_ fun r' => ?_
  · exact (wfInvL cfg m).contBig ((wfInvL cfg m).frame () c) ((wfInvL cfg m).post () c)
      ((wfInvL cfg m).susp () c) ((wfInvL cfg m).callee () c) ((wfInvL cfg m).divFrame () c)
      ((wfInvL cfg m).fstep () c) ((wfInvL cfg m).resume () c)
      ((wfInvL cfg m).resume () c (.env EnvFrame.start) c r trivial)
  · rw [resumeBig_nil]; exact KT.pure r' fun _ h => h

/-- The machine of the layer semantics above the start frame keeps `Mem.Wf`. -/
theorem runM_rootStack_layer_wf (cfg : SemCfg) (m : Module) (c : CallTarget) :
    WfK Ret (runM (semL cfg m) (.call c rootStack)) :=
  (wfInvL cfg m).runM_call () c rootStack fun r => resumeBig_rootStack_layer_wf cfg m c r

/-- **The machine above the start frame keeps `Mem.Wf`**: a call `c` started in a well-formed
memory, then the start frame's exit processing, end, if they return, in one. From `Mem.Wf` the
machine runs as its layer view (`runM_rootStack_eq_layer`). -/
theorem runM_rootStack_wf (cfg : SemCfg) (m : Module) (c : CallTarget) :
    WfK Ret (runM (sem cfg m) (.call c rootStack)) :=
  KT.of_run fun o s hs => by
    rw [runM_rootStack_eq_layer cfg m c o s (ownedLt_of_wf hs)]
    exact (runM_rootStack_layer_wf cfg m c).run hs

/-- **The whole-program run keeps `Mem.Wf`** (`IR.run`, by the main thread): module
initialisation (`wfK_initModule`), then the machine above the start frame (`runM_rootStack_wf`);
an exception that unwinds out of the entry function is `trap`. -/
theorem Module.run_wf (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) :
    WfK Ret (IR.run cfg m f args) := by
  unfold IR.run
  refine WfK.bind (wfK_initModule (w := Who.main) m) fun _ => ?_
  refine WfK.bind (runM_rootStack_wf (w := Who.main) cfg m _) fun r => ?_
  split <;> first | exact WfK.throw _ | exact KT.pure _ fun _ h => h

/-- **The reference run ends in a well-formed memory**: `runAt` starts from the empty memory
(`Mem.Wf.empty`), so a run that returns ends in `Mem.Wf` (`Module.run_wf`). -/
theorem runAt_wf (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) {o : Orc}
    {l : List Event} {r : Ret} {s : St} (h : runAt cfg m f args o = .ret l (.ok r, s)) :
    s.mem.Wf := by
  have := (Module.run_wf cfg m f args).run (o := o) (s := { mem := Mem.empty }) Mem.Wf.empty
  unfold runAt at h
  rw [h] at this
  exact this

end LLVM2Lean.IR
