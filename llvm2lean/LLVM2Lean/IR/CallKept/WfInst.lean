import LLVM2Lean.IR.CallKept.Local
import LLVM2Lean.IR.CallKept.Inst

/-!
# `Mem.Wf` across an instruction

The `WfK` walk of a non-call, non-`alloca` instruction (`Inst.exec`) and of its effect check
(`checkInstEffect`), the walk of `IR/CallKept/Inst.lean` with `WfK` for `Keeps`:

* **the value operations** keep the view (`ViewK`, which implies `WfK`): the rest of the walk of
  `IR/CallKept/Ops.lean` (`icmp`, `select`, `freeze`, the aggregate and vector operations,
  `bitextract`/`bitinsert`, a load's metadata, a call's callee) and the floating-point steps of
  `IR/CallKept/Float.lean`; each is a leaf of `view_leaf` and of `wf_leaf` from here on;
* **the memory writes** of `Inst.exec`: a `store` (`Mem.Wf.storeVia`), a read-modify-write
  (`Mem.Wf.rmw`), so `wfK_inst_exec`;
* **the effect check** keeps the view (`viewK_checkInstEffect`: it writes the activations only),
  and the post-read poison it returns lies inside its block (`inBlock_unmarkedInits`, the bound of
  `kt_poisonInits_wf`), which every step that keeps the blocks' sizes keeps (`InitPz.InBlock.sizes`,
  `SizesKept`), `Inst.exec` included; so the instruction step `checkInstEffect`, `Inst.exec`,
  `poisonInits` keeps `Mem.Wf` (`wfK_instStep`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst Sound SemM

/-- Every leaf of a `ViewK` walk is a leaf of a `WfK` walk (`ViewK.wfK`). -/
macro_rules | `(tactic| wf_leaf) => `(tactic| ((with_reducible refine ViewK.wfK ?_); view_leaf))

/-! ## The memory writes of an instruction -/

/-- A `store` through a pointer of a static address space (`Mem.storeVia`). -/
theorem _root_.LLVM2Lean.IR.Mem.Wf.storeVia {m m' : Mem} {sp : AccSpace} {t : Ty} {p : PPtr}
    {v : Val} {a : Nat} (hw : m.Wf) (h : m.storeVia sp t p v a = .ok m') : m'.Wf := by
  unfold Mem.storeVia at h
  split at h
  · exact hw.store h
  · revert h
    cases m.spaceCheck _ p with
    | error e => intro h; cases h
    | ok u => intro h; exact hw.store h

/-- A read-modify-write (`Mem.rmw`): the memory before, or a `store`'s. -/
theorem _root_.LLVM2Lean.IR.Mem.Wf.rmw {m m' : Mem} {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd}
    {r : Val} (hw : m.Wf) (h : m.rmw t p a f = .ok (r, m')) : m'.Wf := by
  rcases Mem.rmw_mem h with rfl | ⟨x, hs⟩
  · exact hw
  · exact hw.store hs

section
variable {w : Who} {α : Type}

/-! ## The value operations keep the view

The rest of the walk of `IR/CallKept/Ops.lean`, with `ViewK` for `Keeps`. -/

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_func? _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_decl? _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact ViewK.getAddrs)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_opdEval)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_asInt)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_asIntLanes)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_asPtr)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_asVec)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_asBytes)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_getDefined)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_asCond)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_binOp)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_castVal)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_gep)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_bytesCastR)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_bytesResolveR)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_applyLeaf _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_applyPoison _ _)

theorem viewK_codeTy {m : Module} (c : Code) : ViewK _ (codeTy m c) := by
  unfold codeTy; view_walk

theorem viewK_resolve {m : Module} {ρ : Env} {c : Call} {callee : Callee} :
    ViewK _ (Callee.resolve m ρ c callee) := by
  unfold Callee.resolve
  repeat' (first
    | view_struct
    | with_reducible exact viewK_codeTy _
    | view_leaf)

theorem viewK_codeParamAttrs {m : Module} (c : Code) : ViewK _ (c.paramAttrs m) := by
  unfold Code.paramAttrs; view_walk

theorem viewK_codeRetAttrs {m : Module} (c : Code) : ViewK _ (c.retAttrs m) := by
  unfold Code.retAttrs; view_walk

theorem viewK_targetRetAttrs {m : Module} {t : CallTarget} : ViewK _ (t.retAttrs m) :=
  viewK_codeRetAttrs _

theorem viewK_asAgg {v : Val} : ViewK _ (Val.asAgg (m := M) v) := by
  unfold Val.asAgg; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_asAgg)

theorem viewK_extractElement {vt : Ty} {w : Nat} {v idx : Val} :
    ViewK _ (Val.extractElement (m := M) vt w v idx) := by
  unfold Val.extractElement; view_walk

theorem viewK_insertElement {vt : Ty} {w : Nat} {v e idx : Val} :
    ViewK _ (Val.insertElement (m := M) vt w v e idx) := by
  unfold Val.insertElement; view_walk

theorem viewK_shuffle {t : Ty} {v₁ v₂ : Val} {mask : List (Option Nat)} :
    ViewK _ (Val.shuffle (m := M) t v₁ v₂ mask) := by
  unfold Val.shuffle; view_walk

theorem viewK_extractValue : ∀ (v : Val) (is : List Nat), ViewK _ (Val.extractValue (m := M) v is)
  | _, [] => by unfold Val.extractValue; view_walk
  | _, _ :: is => by
    unfold Val.extractValue
    repeat' (first
      | view_struct
      | with_reducible exact viewK_extractValue _ is
      | view_leaf)

theorem viewK_insertValue :
    ∀ (v e : Val) (is : List Nat), ViewK _ (Val.insertValue (m := M) v e is)
  | _, _, [] => by unfold Val.insertValue; view_walk
  | _, e, _ :: is => by
    unfold Val.insertValue
    repeat' (first
      | view_struct
      | with_reducible exact viewK_insertValue _ e is
      | view_leaf)

theorem viewK_select1 {t : Ty} {c a b : Val} : ViewK _ (Val.select1 (m := M) t c a b) := by
  unfold Val.select1; view_walk

theorem viewK_select {t : Ty} {c a b : Val} : ViewK _ (Val.select (m := M) t c a b) := by
  unfold Val.select
  repeat' (first
    | view_struct
    | with_reducible exact viewK_select1
    | view_leaf)

theorem viewK_valIcmp {p : ICmpPred} {s : Bool} {w : Nat} {a b : Val} :
    ViewK _ (Val.icmp (m := M) p s w a b) := by
  unfold Val.icmp; view_walk

theorem viewK_ptrIcmp {p : ICmpPred} {s : Bool} {a b : PPtr} : ViewK _ (ptrIcmp p s a b) := by
  unfold ptrIcmp; view_walk

theorem viewK_icmpVal {p : ICmpPred} {s : Bool} {t : Ty} {a b : Val} :
    ViewK _ (icmpVal p s t a b) := by
  unfold icmpVal
  repeat' (first
    | view_struct
    | with_reducible exact viewK_ptrIcmp
    | with_reducible exact viewK_valIcmp
    | view_leaf)

theorem viewK_cmpxchgCapture {t : Ty} {c r : Val} : ViewK _ (cmpxchgCapture t c r) := by
  unfold cmpxchgCapture; view_walk

theorem viewK_chooseInts : ∀ n : Nat, ViewK _ (chooseInts n : M _)
  | 0 => by unfold chooseInts; view_walk
  | n + 1 => by
    unfold chooseInts
    exact ViewK.chooseInt.bind fun _ => (viewK_chooseInts n).bind fun _ => Closed.pure _

theorem viewK_chooseEnvs : ∀ n, ViewK _ (chooseEnvs n : M _)
  | 0 => Closed.pure _
  | n + 1 => ViewK.chooseEnv.bind fun _ => (viewK_chooseEnvs n).bind fun _ => Closed.pure _

theorem viewK_freezeVal {v : Val} : ViewK _ (freezeVal v) := by
  unfold freezeVal
  exact (viewK_chooseInts _).bind fun _ => Closed.pure _

theorem viewK_bitextractVal {t : Ty} {src off : Val} : ViewK _ (bitextractVal t src off) := by
  unfold bitextractVal; view_walk

theorem viewK_bitinsertVal {bt t : Ty} {base v off : Val} :
    ViewK _ (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; view_walk

theorem viewK_valMdApply {md : ValMd} {v : Val} : ViewK _ (md.apply v) := by
  unfold ValMd.apply; view_walk

/-! ## The floating-point steps keep the view

The walk of `IR/CallKept/Float.lean`: operand reads, internal choices, `unsupported`. -/

theorem ViewK.decode (k : ChoiceKind) (dec : Nat → α) : ViewK α (FVM.decode k dec : M α) :=
  ViewK.of_run fun _ _ _ hs => hs

theorem viewK_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) : ViewK _ (pick fp cs) := by
  unfold pick
  split
  · exact ViewK.decode _ _
  · exact Closed.pure _

theorem viewK_pickAlt {w : Nat} (alts : List (List (BitVec w))) : ViewK _ (pickAlt alts) := by
  unfold pickAlt
  split
  · exact ViewK.decode _ _
  · exact Closed.pure _

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_pick _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_pickAlt _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact ViewK.decode _ _)

theorem viewK_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    ViewK _ (fbinVal fp op fl f a b) := by
  unfold fbinVal; view_walk

theorem viewK_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    ViewK _ (fnegVal fp fl f a) := by
  unfold fnegVal; view_walk

theorem viewK_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    ViewK _ (fcmpVal p fl f a b) := by
  unfold fcmpVal; view_walk

theorem viewK_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : ViewK _ (fcastVal fp op fl nn src dst v) := by
  unfold fcastVal; view_walk

theorem viewK_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) : ViewK _ (fmaVal fp t a b c) := by
  unfold fmaVal; view_walk

theorem viewK_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    ViewK _ (fmuladdVal fp t a b c) := by
  unfold fmuladdVal FVM.either; view_walk

theorem viewK_fmaOpdRead (nd : NanDefault) (f : FTy) (ρ : Env) (o : FmaOpd) :
    ViewK _ (o.read nd f ρ) := by
  unfold FmaOpd.read; view_walk

theorem viewK_contrHolds (ρ : Env) (c : Contraction) : ViewK _ (c.holds ρ) := by
  unfold Contraction.holds; view_walk

theorem viewK_contrCands (nd : NanDefault) (f : FTy) (ρ : Env) (own : List (BitVec f.width))
    (c : Contraction) : ViewK _ (c.cands nd f ρ own) := by
  unfold Contraction.cands
  repeat' (first
    | view_struct
    | with_reducible exact viewK_fmaOpdRead _ _ _ _
    | with_reducible exact viewK_contrHolds _ _
    | view_leaf)

theorem viewK_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy)
    (cs : List Contraction) (ρ : Env) (a b : Val) : ViewK _ (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact viewK_fbinVal _ _ _ _ _ _
  | cons c cs =>
    unfold fbinCVal FVM.either
    repeat' (first
      | view_struct
      | with_reducible exact viewK_contrCands _ _ _ _ _
      | view_leaf)

/-- The value operations of instructions are leaves of every walk below. -/
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_fbinCVal _ _ _ _ _ _ _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_fnegVal _ _ _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_fcmpVal _ _ _ _ _)
macro_rules
  | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_fcastVal _ _ _ _ _ _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_fmaVal _ _ _ _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_fmuladdVal _ _ _ _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_icmpVal)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_select)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_freezeVal)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_extractValue _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_insertValue _ _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_extractElement)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_insertElement)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_shuffle)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_bitextractVal)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_bitinsertVal)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_valMdApply)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_chooseInts _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_chooseEnvs _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_codeTy _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_resolve)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_codeParamAttrs _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_codeRetAttrs _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_targetRetAttrs)

/-! ## An instruction keeps `Mem.Wf` -/

/-- A volatile access's `sideeffect` event (`Inst.exec`) keeps `Mem.Wf`: it changes no state. -/
theorem wfK_emitInst (e : Event) : WfK Unit (SemM.emit e : M Unit) :=
  ViewK.wfK (ViewK.of_run fun _ _ _ hs => hs)

/-- A volatile access's checks (`volatilePre`) keep the view: state reads, a record check, an
event. -/
theorem viewK_volatilePre {okTy : Bool} {what : String} {p : PPtr} {n a : Nat}
    {acc : Mem.Access} : ViewK _ (volatilePre okTy what p n a acc : M Unit) := by
  unfold volatilePre; view_walk
  all_goals exact ViewK.of_run fun _ _ _ hs => hs

/-- **A non-call, non-`alloca` instruction keeps `Mem.Wf`** (`Inst.exec`): its value operations
keep the view, a `store` and a read-modify-write write inside a checked block. -/
theorem wfK_inst_exec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    WfK Val (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec
  repeat' (first
    | wf_struct
    | (with_reducible refine WfK.liftMem fun _ _ _ h hm => ?_
       exact h.rmw hm)
    | (with_reducible refine WfK.memWrite fun _ _ h hm => ?_
       exact h.storeVia hm)
    | with_reducible exact wfK_emitInst _
    | with_reducible exact ViewK.wfK viewK_volatilePre
    | with_reducible exact ViewK.wfK viewK_cmpxchgCapture
    | wf_leaf)

end

/-! ## The post-read poison of the effect check stays inside its block -/

/-- Every block of `mm` is a block of `mm'` of the same size. -/
def SizesKept (mm mm' : Mem) : Prop :=
  ∀ b k, mm.meta? b = some k → ∃ k', mm'.meta? b = some k' ∧ k'.size = k.size

theorem SizesKept.refl (mm : Mem) : SizesKept mm mm := fun _ k h => ⟨k, h, rfl⟩

theorem SizesKept.trans {m₁ m₂ m₃ : Mem} (h₁ : SizesKept m₁ m₂) (h₂ : SizesKept m₂ m₃) :
    SizesKept m₁ m₃ := fun b k hk => by
  obtain ⟨k₂, hk₂, hs₂⟩ := h₁ b k hk
  obtain ⟨k₃, hk₃, hs₃⟩ := h₂ b k₂ hk₂
  exact ⟨k₃, hk₃, hs₃.trans hs₂⟩

theorem SizesKept.of_grel {mm mm' : Mem} (hg : MemInst.GRel (globOf mm) (globOf mm')) :
    SizesKept mm mm' := by
  intro b k hk
  have h1 : (globOf mm).blocks[b]? = some (normLive k) := by
    simp only [globOf, Array.getElem?_map]
    simp only [Mem.meta?] at hk
    rw [hk]; rfl
  obtain ⟨k', hk', hs, -⟩ := hg.static b _ h1
  simp only [globOf, Array.getElem?_map] at hk'
  obtain ⟨k'', hk'', rfl⟩ := Option.map_eq_some_iff.mp hk'
  exact ⟨k'', hk'', congrArg Fixed.size hs⟩

theorem _root_.LLVM2Lean.IR.InitPz.InBlock.sizes {z : InitPz} {mm mm' : Mem} (h : z.InBlock mm)
    (hs : SizesKept mm mm') : z.InBlock mm' := by
  obtain ⟨k, hk, hz⟩ := h
  obtain ⟨k', hk', he⟩ := hs _ k hk
  exact ⟨k', hk', he ▸ hz⟩

section
variable {w : Who} {α : Type}

/-- A computation that keeps `CallKept` keeps the blocks' sizes. -/
theorem Keeps.sizes {x : M α} (hx : Keeps x) {R : Mem → Prop}
    (hR : ∀ mm mm', R mm → SizesKept mm mm' → R mm') :
    KT (fun s => R s.mem) x (fun _ s => R s.mem) :=
  hx.kt fun _ _ _ h hk => hR _ _ h (SizesKept.of_grel hk.grel)

/-- `Mem.Wf` and a fact the blocks' sizes keep, across a computation that keeps both. -/
theorem WfK.with {x : M α} (hw : WfK α x) (hx : Keeps x) {R : Mem → Prop}
    (hR : ∀ mm mm', R mm → SizesKept mm mm' → R mm') :
    KT (fun s => s.mem.Wf ∧ R s.mem) x (fun _ s => s.mem.Wf ∧ R s.mem) :=
  KT.and (hw.conseq (fun _ h => h.1) fun _ _ h => h)
    ((hx.sizes hR).conseq (fun _ h => h.2) fun _ _ h => h)

theorem accessCheckIn_meta {s : St} {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat}
    {wr mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheckIn s b x cands n wr mk = .ok (some r)) : s.mem.meta? b = some r.1 := by
  unfold accessCheckIn at h
  simp only [HeapReg.recsOf_mem] at h
  split at h
  · cases h
  · cases hk : s.mem.meta? b with
    | none => simp [hk, pure, Except.pure] at h
    | some k =>
      simp only [hk] at h
      split at h
      · cases h
      split at h
      · cases h
      cases ha : Act.accessAll b cands x n wr mk s.acts with
      | error e => simp [ha, bind, Except.bind] at h
      | ok v => simp [ha, bind, Except.bind, pure, Except.pure] at h; rw [← h]

theorem accessCheck_meta {s : St} {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat}
    {wr mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheck s b x cands n wr mk = .ok (some r)) : s.mem.meta? b = some r.1 := by
  obtain ⟨s', hm, acts, h'⟩ := accessCheck_some h
  rw [← hm]
  exact accessCheckIn_meta (r := (r.1, acts, r.2.2)) h'

theorem accessVerdict_meta {s : St} {q : Ptr} {n : Nat} {wr mk : Bool}
    {r : BlockMeta × List Act × List Nat × List Nat}
    (h : accessVerdict s q n wr mk = .ok (some r)) : s.mem.meta? q.blk = some r.1 := by
  unfold accessVerdict accessVerdictIn at h
  cases hc : accessCheck s q.blk q.off.toNat (s.rootSets q) n wr mk with
  | error e => simp [hc, bind, Except.bind] at h
  | ok v =>
    cases v with
    | none => simp [hc, bind, Except.bind, pure, Except.pure] at h
    | some v =>
      have := accessCheck_meta hc
      simp [hc, bind, Except.bind, pure, Except.pure] at h
      rw [← h]; exact this

/-- **The unmarked `initializes` bytes a read finds lie inside its block** (`StG.unmarkedInits`):
the bound is the size of the block the access check read. -/
theorem inBlock_unmarkedInits {s : St} {p : PPtr} {n : Nat} {z : InitPz}
    (h : s.unmarkedInits p n = some z) : z.InBlock s.mem := by
  unfold StG.unmarkedInits at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i hv
        split at h
        · cases h
        · cases h
          exact ⟨_, accessVerdict_meta hv, Nat.le_refl _⟩
      · cases h
    · cases h

theorem viewK_checkEffect {p : PPtr} {n : Nat} {write defer : Bool} :
    ViewK _ (checkEffect p n write defer) := by
  unfold checkEffect
  simp only [checkForeign_mem, pure_bind]
  view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkEffect)

theorem viewK_syncCheck (a : Atomic) : ViewK _ (syncCheck a : M Unit) := by
  unfold syncCheck; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_syncCheck _)

/-- The module's `nosync` check at the end of an instruction's step (`nosyncLate`): a read, a
deferred reason noted, or a throw. -/
theorem viewK_nosyncLate (m : Module) (i : Inst) : ViewK _ (nosyncLate m i : M Unit) := by
  unfold nosyncLate; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_nosyncLate _ _)

/-- What a read leaves for after it (`StG.readInits`) lies inside its block: its unmarked
`initializes` bytes (`inBlock_unmarkedInits`, in the state with the rights `none` relaxed for a
read only such a right forbids, whose memory is the same), or no byte of a block that exists. -/
theorem inBlock_readInits {s : St} {p : PPtr} {n : Nat} {z : InitPz}
    (h : s.readInits p n = some z) : z.InBlock s.mem := by
  cases p with
  | val q =>
    unfold StG.readInits at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · exact inBlock_unmarkedInits h
      · split at h
        · rename_i z' hz'
          cases h
          have hb := inBlock_unmarkedInits (s := s.relaxNone) hz'
          exact hb
        · split at h
          · rename_i k hk
            cases h
            exact ⟨k, by simpa using hk, Nat.zero_le _⟩
          · cases h
  | noprov a r sl st => exact inBlock_unmarkedInits (s := s) (p := .noprov a r sl st) (n := n) h
  | poison => exact inBlock_unmarkedInits (s := s) (p := .poison) (n := n) h

/-- The post-read poison of `pz` lies inside its block, with `Mem.Wf`. -/
def WfPz (pz : Option InitPz) (s : St) : Prop := s.mem.Wf ∧ ∀ z, pz = some z → z.InBlock s.mem

/-- **The effect check of a read** (`checkRead`) keeps the view and returns a post-read poison
inside its block. -/
theorem kt_checkRead {p : PPtr} {n : Nat} :
    KT (fun s => s.mem.Wf) (checkRead p n) (fun r s => WfPz r.2 s) := by
  unfold checkRead
  refine KT.bind (R := fun a s => a = s ∧ s.mem.Wf) (KT.get) fun s₀ => ?_
  refine KT.bind (R := fun _ s => WfPz (s₀.readInits p n) s)
    ?_ fun ur => KT.pure _ fun _ h => h
  refine KT.intro fun s hs => ?_
  obtain ⟨rfl, hw⟩ := hs
  have hz : ∀ z, s₀.readInits p n = some z → z.InBlock s₀.mem := fun _ h =>
    inBlock_readInits h
  exact ((viewK_checkEffect.wfK).with keeps_checkEffect
    (R := fun mm => ∀ z, s₀.readInits p n = some z → z.InBlock mm)
    (fun _ _ h hs z hz => (h z hz).sizes hs)).conseq (fun _ h => by subst h; exact ⟨hw, hz⟩)
    fun _ _ h => h

theorem viewK_checkRead {p : PPtr} {n : Nat} : ViewK _ (checkRead p n) := by
  unfold checkRead; view_walk
theorem viewK_checkWrite {p : PPtr} {n : Nat} : ViewK _ (checkWrite p n) := by
  unfold checkWrite; view_walk
theorem viewK_checkAtomicWrite {p : PPtr} {n : Nat} : ViewK _ (checkAtomicWrite p n) := by
  unfold checkAtomicWrite
  repeat' (first | view_struct | with_reducible exact viewK_checkWrite | view_leaf)
/-- `poisonInits` writes nothing: UB or nothing. -/
theorem viewK_poisonInits {z : Option InitPz} : ViewK _ (poisonInits z : M Unit) := by
  unfold poisonInits; view_walk
theorem viewK_checkRmw {p : PPtr} {n : Nat} : ViewK _ (checkRmw p n) := by
  unfold checkRmw
  repeat' (first
    | view_struct
    | with_reducible exact viewK_checkRead
    | with_reducible exact viewK_poisonInits
    | view_leaf)
theorem viewK_checkAtomicRmw {p : PPtr} {n : Nat} : ViewK _ (checkAtomicRmw p n) := by
  unfold checkAtomicRmw
  repeat' (first | view_struct | with_reducible exact viewK_checkRead | view_leaf)

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkRead)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkWrite)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkAtomicWrite)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkRmw)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkAtomicRmw)

/-- A `cmpxchg`'s write check after it (`checkCasWrite`): state reads and the write's effect check,
which writes the activations only. -/
theorem viewK_checkCasWrite (ρ : Env) (i : Inst) (v : Val) : ViewK _ (checkCasWrite ρ i v) := by
  unfold checkCasWrite; view_walk

/-- A post-read poison that is `none`. -/
theorem kt_pure_noPz {β : Type} {b : β} :
    KT (fun s => s.mem.Wf) (pure (b, (none : Option InitPz)) : M _) (fun r s => WfPz r.2 s) :=
  KT.pure _ fun _ h => ⟨h, fun _ hz => nomatch hz⟩

/-- The walk of a computation whose result carries a post-read poison (`WfPz`): the poison comes
from `checkRead`, or is `none`. -/
macro "pz_walk" : tactic => `(tactic| repeat' (first
  | with_reducible exact kt_pure_noPz
  | with_reducible exact kt_checkRead
  | with_reducible refine KT.bind (R := fun _ s => s.mem.Wf) ?_ fun _ => ?_
  | split
  | dsimp only
  | (change WfK _ _; wf_leaf)))

theorem kt_checkRmw {p : PPtr} {n : Nat} :
    KT (fun s => s.mem.Wf) (checkRmw p n) (fun r s => WfPz r.2 s) := by
  unfold checkRmw
  exact kt_checkRead.bind fun ⟨_, pz⟩ => (kt_poisonInits_wf pz).bind fun _ => kt_pure_noPz

theorem kt_checkAtomicRmw {p : PPtr} {n : Nat} :
    KT (fun s => s.mem.Wf) (checkAtomicRmw p n) (fun r s => WfPz r.2 s) := by
  unfold checkAtomicRmw; pz_walk

theorem kt_checkWrite {p : PPtr} {n : Nat} :
    KT (fun s => s.mem.Wf) (checkWrite p n) (fun r s => WfPz r.2 s) := by
  unfold checkWrite; pz_walk

theorem kt_checkAtomicWrite {p : PPtr} {n : Nat} :
    KT (fun s => s.mem.Wf) (checkAtomicWrite p n) (fun r s => WfPz r.2 s) := by
  unfold checkAtomicWrite
  repeat' (first | with_reducible exact kt_checkWrite | pz_walk)

/-- **The effect check of an instruction** (`checkInstEffect`) keeps the view, and the post-read
poison it returns lies inside its block. -/
theorem kt_checkInstEffect (ρ : Env) (i : Inst) :
    KT (fun s => s.mem.Wf) (checkInstEffect ρ i) (fun r s => WfPz r.2 s) := by
  unfold checkInstEffect
  repeat' (first
    | with_reducible exact kt_checkWrite
    | with_reducible exact kt_checkAtomicWrite
    | with_reducible exact kt_checkRmw
    | with_reducible exact kt_checkAtomicRmw
    | pz_walk)

/-- **An instruction, then a `cmpxchg`'s write check and `poisonInits`** (`fnStep`'s instruction
step after the effect check): `Inst.exec` and `checkCasWrite` keep `Mem.Wf` and the blocks' sizes,
so the unmarked `initializes` bytes the check returned are still inside their block when
`poisonInits` receives them (it writes nothing). -/
theorem kt_exec_poisonInits {β : Type} (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg)
    (sl : I2PSlice) (tgt : Target) (pz : Option InitPz) {g : Val → M β} (hg : ∀ v, WfK β (g v)) :
    KT (WfPz pz) (i.exec ρ ur fp sl tgt >>= fun v => checkCasWrite ρ i v >>= fun _ =>
        poisonInits pz >>= fun _ => g v)
      (fun _ s => s.mem.Wf) :=
  ((wfK_inst_exec ρ i ur fp sl tgt).with (inst_exec_keeps ρ i ur fp sl tgt)
    (R := fun mm => ∀ z, pz = some z → z.InBlock mm)
    (fun _ _ h hs z hz => (h z hz).sizes hs)).bind fun v =>
    (((viewK_checkCasWrite ρ i v).wfK).with (keeps_checkCasWrite ρ i v)
      (R := fun mm => ∀ z, pz = some z → z.InBlock mm)
      (fun _ _ h hs z hz => (h z hz).sizes hs)).bind fun _ =>
    (kt_poisonInits_wf pz).bind fun _ => hg v

/-- **The instruction step keeps `Mem.Wf`**: the effect check, then the rest (`kt_exec_poisonInits`)
from the poison it returned. -/
theorem kt_instStep {β : Type} (ρ : Env) (i : Inst) {f : List Nat × Option InitPz → M β}
    (hf : ∀ ur pz, KT (WfPz pz) (f (ur, pz)) (fun _ s => s.mem.Wf)) :
    WfK β (checkInstEffect ρ i >>= f) :=
  (kt_checkInstEffect ρ i).bind fun r => hf r.1 r.2

end
end LLVM2Lean.IR.CallKept
