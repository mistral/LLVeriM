import Equiv.Whole.ArgvStrStepCall
import Equiv.Whole.ArgvStrAllocFree
/-!
# The acting `envStep` arm of `.call` (`puts`/`putchar`) under `ArgvStrEq`

`callArm_envAct : CallArmStmt EnvActG` discharges the `puts`/`putchar` arm of `CallArmsStmt`
(ArgvStrStepCall.lean). At an acting environment frame (`exit = none`) the bundle's `envDecl` names
the declaration as `puts` or `putchar`, and `builtinDecl_of_inF6` makes it that built-in with empty
parameter attributes. `envStep` then runs `Libc.prelude`, `withLimits` around `Libc.exec`, and
`builtinResult`, at equal register and counter state on both sides.

* `puts` reads its argument through `Mem.readCStr`. When the argument is a pointer with provenance,
  the bundle's `putsArg` puts it off `sb` and below `sb`'s base if dead (`SbAbove`). That is
  `CStrOff`, under which `MemStrEq.readCStr` gives equal bytes, and `SS.cStr` lifts this together
  with the access-check effect (`SS.checkEffect`, which touches only that block's metadata). Other
  argument shapes fail in `Mem.deref` with no state read.
* `putchar` reads no memory.
* Output (`SS.write`/`SS.writeOrFail`/`SS.outEnd`) and `chooseEnv` act on the non-memory part of
  the state, which `ArgvStrEq` makes equal.
* A failed write also calls `Libc.errnoSet`, which stores an i32 into the errno global
  (`errnoStore`, an `initGlobal`; Libc/Base.lean:366-402). `SS.errnoSet` needs that block off `sb`
  (`hE`); `callArm_envAct` discharges it by `errno_offSb_reach` (ArgvStrErrnoReach).

Kit candidates for dedupe: `SS.chooseEnv` (a twin of `SS.chooseInt`), `SS.get_bind_meta` and
`SS.checkEffect` could move into ArgvStrStepKit / ArgvStrStepMem.
-/
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrEq
variable {sb : BlockId} {m m' : Mem}

theorem MemStrEq.uninitAt_ne (h : MemStrEq sb m m') {b : BlockId} (hb : b ≠ sb) (o : Nat) :
    m'.uninitAt b o = m.uninitAt b o := by
  unfold Mem.uninitAt
  have hc : m'.contents.contains (b, o) = m.contents.contains (b, o) := by
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?,
      h.bytes_ne (b, o) hb]
  rw [hc, h.meta_ne _ hb]

theorem MemStrEq.loadU_i8 (h : MemStrEq sb m m') {r : Ptr} (hb : r.blk ≠ sb)
    (hlow : SbAbove sb m r.blk) :
    m'.loadU (.int 8) (.val r) 1 = m.loadU (.int 8) (.val r) 1 := by
  have hd : Mem.deref (.val r) (Ty.int 8).storeSize 1 = .ok r := rfl
  unfold Mem.loadU
  simp only [hd, h.check hb hlow, h.bytesOf _ hb, h.loadRefusal, h.loadBytes, bind, Except.bind]

theorem MemStrEq.readCStr_go (h : MemStrEq sb m m') (q : Ptr) (hb : q.blk ≠ sb)
    (hlow : SbAbove sb m q.blk) (left : Nat) :
    ∀ (fuel i : Nat) (acc : Array UInt8),
      Mem.readCStr.go m' q left fuel i acc = Mem.readCStr.go m q left fuel i acc
  | 0, _, _ => rfl
  | fuel + 1, i, acc => by
    have hl : ∀ (o : BitVec 64), m'.loadU (.int 8) (.val { blk := q.blk, off := o, tags := q.tags }) 1
        = m.loadU (.int 8) (.val { blk := q.blk, off := o, tags := q.tags }) 1 := fun o =>
      h.loadU_i8 (r := { blk := q.blk, off := o, tags := q.tags }) hb hlow
    unfold Mem.readCStr.go
    simp only [hl, h.uninitAt_ne hb, MemStrEq.readCStr_go h q hb hlow left fuel]

/-- **A C string off `sb` reads the same bytes** on `MemStrEq` memories (`SbAbove` for the reuse
test of `Mem.check`). -/
theorem MemStrEq.readCStr (h : MemStrEq sb m m') {p : PPtr}
    (hp : ∀ q, p = .val q → q.blk ≠ sb ∧ SbAbove sb m q.blk) (max : Option Nat) :
    m'.readCStr p max = m.readCStr p max := by
  cases p with
  | noprov => rfl
  | poison => rfl
  | val q =>
    obtain ⟨hb, hlow⟩ := hp q rfl
    have hhid : m'.hiddenAt q.blk = m.hiddenAt q.blk := by
      unfold Mem.hiddenAt; rw [h.meta_ne _ hb]
    have hsz : ((m'.meta? q.blk).map (·.size)) = ((m.meta? q.blk).map (·.size)) := by
      rw [h.meta_ne _ hb]
    simp only [Mem.readCStr, Mem.deref, bind, Except.bind, hhid, h.check hb hlow, hsz]
    split
    · rfl
    · cases m.check q 1 1 .read with
      | error e => rfl
      | ok k =>
        dsimp only
        split
        · rfl
        · exact h.readCStr_go q hb hlow _ _ _ _

/-- The same after `maskUnread` (`memAccess`'s `readCStr` request). -/
theorem MemStrEq.readCStrMask (h : MemStrEq sb m m') {p : PPtr}
    (hp : ∀ q, p = .val q → q.blk ≠ sb ∧ SbAbove sb m q.blk) (max : Option Nat) (ur : List Nat) :
    (m'.maskUnread p ur).readCStr p max = (m.maskUnread p ur).readCStr p max :=
  (h.maskUnread p ur).readCStr (fun q hq => ⟨(hp q hq).1, (hp q hq).2.maskUnread _ _⟩) max

theorem rootSets_setMem {s : St} {m : Mem} {q : Ptr} (h : m.meta? q.blk = s.mem.meta? q.blk) :
    (s.setMem m).rootSets q = s.rootSets q := by
  simp only [StG.rootSets, StG.setMem]
  unfold rootSetsIn
  simp only [heldIn, recEscaped, HeapReg.recsOf_mem, h]
  rfl

theorem accessVerdictIn_setMem {s : St} {m : Mem} {q : Ptr} (h : m.meta? q.blk = s.mem.meta? q.blk)
    (n : Nat) (w mk : Bool) :
    accessVerdictIn (s.setMem m) q n w mk = accessVerdictIn s q n w mk := by
  have hc : ∀ (t : St) (x : Nat) (c : List (List Root)) (n : Nat) (w mk : Bool),
      t.mem = s.mem →
        accessCheckIn (t.setMem m) q.blk x c n w mk = accessCheckIn t q.blk x c n w mk :=
    fun t x c n w mk ht => by
      simp only [accessCheckIn, St.liveActsFor_eq, HeapReg.recsOf_mem, HeapReg.since_mem,
        St.mem_setMem, St.acts_setMem, ht, h]
  have he : (s.setMem m).errnoAt q.blk = s.errnoAt q.blk := by
    simp only [StG.errnoAt, HeapReg.recsOf_mem, St.mem_setMem, h]; rfl
  have hv : (s.setMem m).errnoView = s.errnoView.setMem m := rfl
  unfold accessVerdictIn
  rw [rootSets_setMem h]
  simp only [accessCheck, he, hv, hc s.errnoView _ _ _ _ _ rfl, hc s _ _ _ _ _ rfl,
    HeapReg.since_mem, St.mem_setMem, St.acts_setMem]

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq
variable {sb : BlockId} {o : Orc}

/-- `get` whose continuation reads the memory only at block `b ≠ sb`. -/
theorem SS.get_bind_meta {α : Type} {P : St → Prop} {k : St → M α} {b : BlockId} (hb : b ≠ sb)
    (hk : ∀ s m, m.meta? b = s.mem.meta? b → k (s.setMem m) = k s)
    (h : ∀ s0, P s0 → SS sb o (· = s0) Eq (k s0) (k s0)) :
    SS sb o P Eq (get >>= k) (get >>= k) := by
  refine SS.get_bind fun s s' hP hs hB => ?_
  have e : k s' = k s := by rw [hs.rest]; exact hk _ _ (hs.mem.meta_ne _ hb)
  rw [e]
  exact h s hP s s' rfl hs hB

theorem SS.checkEffect {P : St → Prop} (p : PPtr) (hp : ∀ q, p = .val q → q.blk ≠ sb) (n : Nat)
    (w d : Bool) : SS sb o P Eq (IR.checkEffect p n w d : M (List Nat)) (IR.checkEffect p n w d) := by
  unfold IR.checkEffect
  cases p with
  | noprov =>
    refine SS.get_bind_eq (fun _ _ => rfl) fun s0 _ => ?_
    dsimp only; split <;> exact SS.pure rfl
  | poison =>
    refine SS.get_bind_eq (fun _ _ => rfl) fun s0 _ => ?_
    dsimp only; split <;> exact SS.pure rfl
  | val q =>
    refine SS.get_bind_meta (hp q rfl) (fun s m h => ?_) fun s0 _ => ?_
    · have hr : (s.setMem m).relaxNone = s.relaxNone.setMem m := rfl
      simp only [St.accessFree_setMem, checkForeign_mem, St.accessVerdict_eq,
        accessVerdictIn_setMem h, hr, accessVerdictIn_setMem (s := s.relaxNone) h, St.acts_setMem]
    · simp only [checkForeign_mem, St.accessVerdict_eq, pure_bind]
      repeat' (first | exact SS.pure rfl | exact SS.throw _ | split)
      all_goals exact SS.bind' (SS.modify_mem (fun _ _ => rfl) (fun _ => rfl)) fun _ _ _ => SS.pure rfl

end Equiv.Whole.ArgvStrEq
namespace Equiv.Whole.ArgvStrEq
private theorem fixes_ub {α : Type} (why : String) : Fixes StG.mem (ub why : M α) := Fixes.throw' _
attribute [local semwalk] fixes_ub
theorem fixes_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes StG.mem (IR.checkEffect p n w d : M _) := by
  unfold IR.checkEffect; simp only [checkForeign_mem, pure_bind]; semwalk (disch := rfl)
end Equiv.Whole.ArgvStrEq
namespace Equiv.Whole.ArgvStrEq
variable {sb : BlockId} {o : Orc}

/-- **`p` may be read as a C string at memory `m`**: a pointer with provenance is off `sb`, and a
dead block there ends below `sb` (`PutsArgStr`'s conclusion). -/
def CStrOff (sb : BlockId) (p : PPtr) (m : Mem) : Prop :=
  ∀ q, p = .val q → q.blk ≠ sb ∧ SbAbove sb m q.blk

theorem SS.readCStr {P : St → Prop} (p : PPtr) (hP : ∀ s, P s → CStrOff sb p s.mem)
    (max : Option Nat) (ur : List Nat) :
    SS sb o P Eq (IR.memRead (fun mm : Mem => (mm.maskUnread p ur).readCStr p max) : M _)
      (IR.memRead (fun mm : Mem => (mm.maskUnread p ur).readCStr p max)) :=
  SS.memRead fun s _ hs hm _ => hm.readCStrMask (hP s hs) max ur

variable [Who]

/-- **`Libc.cStr` off `sb`**: the two reads (`readCStr`) see the same bytes, and the effect check
between them (`checkEffect`) reads only the activations and `p`'s block, and keeps the memory. -/
theorem SS.cStr (p : PPtr) (hp : ∀ q, p = .val q → q.blk ≠ sb) (max : Option Nat) (d : Bool) :
    SS sb o (fun s => CStrOff sb p s.mem) Eq (Libc.cStr p max d : M (List UInt8)) (Libc.cStr p max d) := by
  unfold Libc.cStr
  simp only [access_mem, memAccess_readCStr]
  have hQ : ∀ {x : M (List Nat)}, Fixes StG.mem x → ∀ (s : St) (l : List Event) (a : List Nat) (t : St),
      CStrOff sb p s.mem → x.run o s = .ret l (.ok a, t) → CStrOff sb p t.mem :=
    fun hx s _ _ _ hP h => by rw [hx.run h]; exact hP
  refine SS.bind_eq (Q := fun _ t => CStrOff sb p t.mem) (SS.readCStr p (fun _ h => h) _ _)
    (fun s l a t hP h => ?_) fun bs => ?_
  · rw [run_memRead] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]; exact hP
  · split
    · exact SS.bind_eq (Q := fun _ t => CStrOff sb p t.mem)
        (SS.checkEffect p hp _ _ _)
        (hQ (fixes_checkEffect p _ false d)) fun ur => SS.readCStr p (fun _ h => h) _ _
    · exact SS.bind_eq (Q := fun _ t => CStrOff sb p t.mem) (SS.pure rfl) (hQ (Fixes.pure' _))
        fun ur => SS.readCStr p (fun _ h => h) _ _

omit [Who] in
/-- The output's destination gets the bytes as one event, or nothing (`Libc.emitTo`, llvm2lean
IR/Sem/Libc/Base.lean:238-241). -/
theorem SS.emitTo {P : St → Prop} (to : Libc.OutTo) (out : List UInt8) :
    SS sb o P Eq (Libc.emitTo to out : M Unit) (Libc.emitTo to out) := by
  unfold Libc.emitTo
  split
  · exact SS.emit _
  · exact SS.pure rfl

omit [Who] in
theorem SS.write {P : St → Prop} (out : Array Char) (to : Libc.OutTo) :
    SS sb o P Eq (Libc.write out to : M Unit) (Libc.write out to) := by
  unfold Libc.write
  split
  · exact SS.pure rfl
  · exact SS.emitTo _ _

/-- Where the output goes reads the OS state only (`Libc.outTarget`, llvm2lean
IR/Sem/Libc/Base.lean:232-234; at `Mem` the request is `osReqPlain .get`), which `ArgvStrEq`
makes equal. -/
theorem SS.outTarget {P : St → Prop} (fd : Nat) :
    SS sb o P Eq (Libc.outTarget fd : M Libc.OutTo) (Libc.outTarget fd) := by
  unfold Libc.outTarget
  split
  · refine SS.bind' (Rv := Eq) ?_ fun _ _ h => h ▸ SS.pure rfl
    show SS sb o P Eq (osReqPlain .get : M _) (osReqPlain .get)
    unfold osReqPlain
    exact SS.get_bind_eq (fun _ _ => rfl) fun _ _ => SS.pure rfl
  · exact SS.pure rfl

theorem SS.writeOrFail {P : St → Prop} (out : Array Char) (fd : Nat) :
    SS sb o P Eq (Libc.writeOrFail out fd : M (Except Nat Nat)) (Libc.writeOrFail out fd) := by
  unfold Libc.writeOrFail
  refine SS.bind' SS.chooseEnv fun k _ h => h ▸ ?_
  refine SS.bind' (SS.outTarget fd) fun to _ h => h ▸ ?_
  split
  · exact SS.bind' (SS.write out to) fun _ _ _ => SS.pure rfl
  · exact SS.bind' (SS.emitTo _ _) fun _ _ _ => SS.pure rfl

omit [Who] in
theorem SS.outEnd {P : St → Prop} (e : EnvFrame) :
    SS sb o P Eq (Libc.outEnd? e : M (Option Libc.Res)) (Libc.outEnd? e) := by
  unfold Libc.outEnd?
  refine SS.bind' SS.chooseEnv fun k _ h => h ▸ ?_
  split <;> exact SS.pure rfl

/-! The output primitives keep the address table (`StG.addrs`), so the `errno` object that a failing
write stores to (`errnoSet`) is the one at the built-in's entry. -/

omit [Who] in
theorem addrsFix_emitTo (to : Libc.OutTo) (out : List UInt8) :
    Fixes StG.addrs (Libc.emitTo to out : M Unit) := by
  unfold Libc.emitTo; split <;> open Equiv.Ops.AddrsKeep in keeps

attribute [local semwalk] addrsFix_emitTo

omit [Who] in
theorem addrsFix_write (out : Array Char) (to : Libc.OutTo) :
    Fixes StG.addrs (Libc.write out to : M Unit) := by
  unfold Libc.write; open Equiv.Ops.AddrsKeep in keeps

theorem addrsFix_outTarget (fd : Nat) :
    Fixes StG.addrs (Libc.outTarget fd : M Libc.OutTo) := by
  unfold Libc.outTarget; open Equiv.Ops.AddrsKeep in keeps

attribute [local semwalk] addrsFix_write addrsFix_outTarget

theorem addrsFix_writeOrFail (out : Array Char) (fd : Nat) :
    Fixes StG.addrs (Libc.writeOrFail out fd : M (Except Nat Nat)) := by
  unfold Libc.writeOrFail; open Equiv.Ops.AddrsKeep in keeps

omit [Who] in
theorem addrsFix_outEnd (e : EnvFrame) :
    Fixes StG.addrs (Libc.outEnd? e : M (Option Libc.Res)) := by
  unfold Libc.outEnd?; open Equiv.Ops.AddrsKeep in keeps

theorem addrsFix_cStr (p : PPtr) (mx : Option Nat) (d : Bool) :
    Fixes StG.addrs (Libc.cStr p mx d : M (List UInt8)) := by
  unfold Libc.cStr; open Equiv.Ops.AddrsKeep in keeps

omit [Who] in
theorem addrsFix_natArg (w : Nat) (v : Val) : Fixes StG.addrs (Libc.natArg w v : M Nat) := by
  unfold Libc.natArg; open Equiv.Ops.AddrsKeep in keeps

omit [Who] in
/-- **Bind across a step that keeps the address table**: the continuation starts from a state
with the address table `A` of the step's pre-states. -/
theorem SS.bindA {α γ δ : Type} {P : St → Prop} {A : Addrs} {Rw : γ → δ → Prop}
    {x : M α} {f : α → M γ} {g : α → M δ} (hx : SS sb o P Eq x x) (hfx : Fixes StG.addrs x)
    (hP : ∀ s, P s → s.addrs = A) (hf : ∀ a, SS sb o (·.addrs = A) Rw (f a) (g a)) :
    SS sb o P Rw (x >>= f) (x >>= g) :=
  SS.bind (Q := fun _ t => t.addrs = A) hx (fun s _ _ _ hs h => (hfx.run h).trans (hP s hs))
    fun a b h => by subst h; exact hf a

omit [Who] in
theorem ptrVal_ok {v : Val} {p : PPtr} (h : Libc.ptrVal v = .ok p) : v = .ptr p := by
  cases v <;> first | (cases h; rfl) | cases h

/-- **The `puts` built-in's body** (`Libc.exec`, i.e. `execStdio`) with `prelude`'s arguments
`args`, when `e`'s pointer argument is readable off `sb` (`PutsArgStr`'s conclusion) at `t`. -/
theorem ss_execPuts {m : Module} (e : EnvFrame) (dc : Decl) (args : List Val) (t : St)
    (hargs : ∀ b, args.head? = some b → ∃ v, e.args.head? = some v ∧ PtrKeep v b)
    (hA : ∀ q, e.args.head? = some (.ptr (.val q)) → q.blk ≠ sb ∧ SbAbove sb t.mem q.blk)
    (hE : ∀ p, t.addrs.errno = some p → p.blk ≠ sb) :
    SS sb o (· = t) Eq (Libc.exec {} m .puts e dc args : M Libc.Res) (Libc.exec {} m .puts e dc args) := by
  show SS sb o (· = t) Eq (Libc.execStdio {} .puts e dc args : M Libc.Res)
    (Libc.execStdio {} .puts e dc args)
  unfold Libc.execStdio
  split
  all_goals first | (exfalso; simp_all; done) | exact SS.throw _ | skip
  rename_i a _
  refine SS.bind_run (SS.liftExcept _) fun p l1 t1 h1 => ?_
  rw [IR.run_liftExcept] at h1
  simp only [T.ret.injEq, Prod.mk.injEq] at h1
  obtain ⟨-, hp, rfl⟩ := h1
  have hs := ptrVal_ok hp
  subst hs
  have hC : CStrOff sb p t.mem := by
    intro q hq
    subst hq
    obtain ⟨v, hv, hk⟩ := hargs _ rfl
    rcases hk _ rfl with h | rfl
    · cases h
    · exact hA q hv
  refine SS.bindA (A := t.addrs) (SS.mono_pre (SS.cStr p (fun q hq => (hC q hq).1) none false)
    fun s hs => hs ▸ hC) (addrsFix_cStr _ _ _) (fun s hs => hs ▸ rfl) fun bs => ?_
  refine SS.bindA (SS.outEnd e) (addrsFix_outEnd e) (fun _ hs => hs) fun r => ?_
  split
  · exact SS.pure rfl
  refine SS.bindA (SS.writeOrFail ((bs.map Libc.byteChar).toArray.push '\n') 1)
    (addrsFix_writeOrFail _ _) (fun _ hs => hs) fun w => ?_
  split
  · exact SS.pure rfl
  · exact SS.bind' (SS.errnoSet e dc true none fun s hs q hq => hE q (by rwa [hs] at hq))
      fun _ _ _ => SS.pure rfl

/-- **The `putchar` built-in's body**: it reads no memory. -/
theorem ss_execPutchar {m : Module} (e : EnvFrame) (dc : Decl) (args : List Val) (t : St)
    (hE : ∀ p, t.addrs.errno = some p → p.blk ≠ sb) :
    SS sb o (· = t) Eq (Libc.exec {} m .putchar e dc args : M Libc.Res)
      (Libc.exec {} m .putchar e dc args) := by
  show SS sb o (· = t) Eq (Libc.execStdio {} .putchar e dc args : M Libc.Res)
    (Libc.execStdio {} .putchar e dc args)
  unfold Libc.execStdio
  split
  all_goals first | (exfalso; simp_all; done) | exact SS.throw _ | skip
  refine SS.bindA (A := t.addrs) (SS.of_memFree (MemFree.natArg 32 _)) (addrsFix_natArg _ _)
    (fun s hs => hs ▸ rfl) fun c => ?_
  refine SS.bindA (SS.outEnd e) (addrsFix_outEnd e) (fun _ hs => hs) fun r => ?_
  split
  · exact SS.pure rfl
  refine SS.bindA (SS.writeOrFail #[Char.ofNat (c % 256)] 1) (addrsFix_writeOrFail _ _)
    (fun _ hs => hs) fun w => ?_
  split
  · exact SS.pure rfl
  · exact SS.bind' (SS.errnoSet e dc true none fun s hs q hq => hE q (by rwa [hs] at hq))
      fun _ _ _ => SS.pure rfl

/-- **`envStep` at an acting `puts` frame** from the `"todo"` state `s`, when the frame's pointer
argument is readable off `sb` at `s` (`PutsArgStr`'s conclusion). -/
theorem ss_envStep_puts (m : Module) (e : EnvFrame) (dc : Decl) (s : St) (hx : e.exit = none)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .puts)
    (hp : ∀ a ∈ dc.paramAttrs, a = {})
    (hA : ∀ q, e.args.head? = some (.ptr (.val q)) → q.blk ≠ sb ∧ SbAbove sb s.mem q.blk)
    (hE : ∀ p, s.addrs.errno = some p → p.blk ≠ sb) :
    SS sb o (· = s) Eq (envStep {} m e : M StepRes) (envStep {} m e) := by
  have hD : m.decl? e.decl = (pure dc : M Decl) := by unfold Module.decl?; rw [hd]
  have hr : m.replaces? .puts = none := rfl
  unfold envStep
  simp only [hx, hD, hb, hr, pure_bind]
  split
  · exact SS.pure rfl
  refine SS.bind_run (SS.prelude .puts e dc hp) fun args l1 t1 h1 => ?_
  obtain ⟨rfl, hargs⟩ := prelude_run_ok_ptr _ _ _ hp h1
  refine SS.get_bind_eq (fun _ _ => rfl) fun s0 hs0 => ?_
  subst hs0
  refine SS.bind' (SS.withLimits e _ (SS.of_eq fun t ht => ?_)) fun r r' h => ?_
  · obtain ⟨s2, rfl, rfl⟩ := ht
    exact ss_execPuts e dc args _ hargs hA hE
  · subst h
    cases r with
    | ret v =>
      refine SS.bind' (SS.builtinResult e dc args v hp) fun a b (h : a = b) => ?_
      subst h
      exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl
    | exit c => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.beginExit e _
    | trap => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.throw _
    | hang => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl
    | next c => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl

/-- **`envStep` at an acting `putchar` frame**: it reads no memory. -/
theorem ss_envStep_putchar (m : Module) (e : EnvFrame) (dc : Decl) (s : St) (hx : e.exit = none)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .putchar)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) (hE : ∀ p, s.addrs.errno = some p → p.blk ≠ sb) :
    SS sb o (· = s) Eq (envStep {} m e : M StepRes) (envStep {} m e) := by
  have hD : m.decl? e.decl = (pure dc : M Decl) := by unfold Module.decl?; rw [hd]
  have hr : m.replaces? .putchar = none := rfl
  unfold envStep
  simp only [hx, hD, hb, hr, pure_bind]
  split
  · exact SS.pure rfl
  refine SS.bind_run (SS.prelude .putchar e dc hp) fun args l1 t1 h1 => ?_
  obtain ⟨rfl, -⟩ := prelude_run_ok _ _ _ hp h1
  refine SS.get_bind_eq (fun _ _ => rfl) fun s0 hs0 => ?_
  subst hs0
  refine SS.bind' (SS.withLimits e _ (SS.of_eq fun t ⟨s2, hs2, ht⟩ => by
    subst hs2; subst ht; exact ss_execPutchar e dc args _ hE)) fun r r' h => ?_
  subst h
  cases r with
  | ret v =>
    refine SS.bind' (SS.builtinResult e dc args v hp) fun a b (h : a = b) => ?_
    subst h
    exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl
  | exit c => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.beginExit e _
  | trap => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.throw _
  | hang => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl
  | next c => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl

omit [Who] in
/-- **The acting `envStep` arm of `.call`** (`puts`/`putchar`): `CallArmStmt EnvActG`. The bundle's
`envDecl` names the declaration and `builtinDecl_of_inF6` makes it the built-in with no parameter
attributes; `puts` reads its string off `sb` by the bundle's `putsArg` (`ss_envStep_puts`), and
`putchar` reads no memory (`ss_envStep_putchar`). -/
theorem callArm_envAct : CallArmStmt EnvActG := by
  intro p m f fn hp hc _ _ _ _ l s1 hi x hR hA hG
  have hE := errno_offSb_reach hp hc hi hR
  obtain ⟨x1, x2⟩ := x
  match x1, hG with
  | .exec (.env e) st, hG =>
    obtain ⟨hx, -⟩ := hG
    obtain ⟨dc, hd, hn⟩ := hA.envDecl e st rfl hx
    letI : Who := Who.main
    rw [mstep_exec]
    refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
    show SS _ _ _ Eq (envStep {} m e : M StepRes) (envStep {} m e)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with hn | hn
    · obtain ⟨hb, hpa⟩ := builtinDecl_of_inF6 hp hc hd (rfl : Libc.Fn.ofName? "puts" = some .puts) hn
      exact ss_envStep_puts m e dc x2 hx hd hb hpa
        (fun q hq => hA.putsArg e st dc q rfl hx hd hn hq) hE
    · obtain ⟨hb, hpa⟩ :=
        builtinDecl_of_inF6 hp hc hd (rfl : Libc.Fn.ofName? "putchar" = some .putchar) hn
      exact ss_envStep_putchar m e dc x2 hx hd hb hpa hE
  | .exec (.fn _) _, hG => exact hG.elim
  | .call _ _, hG => exact hG.elim

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq

/-! ### Rule 6

*Instance.* `named_puts.ll` (F6 corpus) declares `puts`; its declaration meets
`builtinDecl_of_inF6`'s premises at `.puts`, so `ss_envStep_puts`'s `hb`/`hp` hold there
(`puts_decl_named_puts`). Every argument shape `CStrOff` admits is met: a pointer with provenance
off `sb` at an unallocated block, a pointer without provenance and poison (`cStrOff_examples`).

*Mutation.* A string pointer into the string block itself is rejected (`not_cStrOff_sb`): there
`readCStr` reads `sb`'s bytes, where the two sides differ. -/

theorem puts_decl_named_puts :
    ∃ dc : Decl, Equiv.Whole.F6Corpus.named_putsM.decls[0]? = some dc ∧ dc.name = "puts" ∧
      dc.builtin? = some .puts ∧ ∀ a ∈ dc.paramAttrs, a = ({} : ParamAttrs) := by
  have hd : Equiv.Whole.F6Corpus.named_putsM.decls[0]? =
      some Equiv.Whole.F6Corpus.named_putsM.decls[0] :=
    Array.getElem?_eq_getElem (by decide)
  have hn : Equiv.Whole.F6Corpus.named_putsM.decls[0].name = "puts" := by
    rfl
  exact ⟨_, hd, hn, builtinDecl_of_inF6 (d := 0) Equiv.Whole.F6Corpus.inF6_named_puts
    Equiv.Whole.F6Corpus.corrP_named_puts hd (rfl : Libc.Fn.ofName? "puts" = some .puts) hn⟩

theorem cStrOff_examples (sb b : BlockId) (m : Mem) (hb : b ≠ sb) (hm : m.meta? b = none) :
    CStrOff sb (.val ⟨b, 0, []⟩) m ∧ CStrOff sb (.noprov 8) m ∧ CStrOff sb .poison m := by
  refine ⟨?_, ?_, ?_⟩ <;> intro q hq <;> cases hq
  exact ⟨hb, fun k _ hk => by simp [hm] at hk⟩

theorem not_cStrOff_sb (sb : BlockId) (m : Mem) : ¬ CStrOff sb (.val ⟨sb, 0, []⟩) m :=
  fun h => (h _ rfl).1 rfl

end Equiv.Whole.ArgvStrEq
