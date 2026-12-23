import Equiv.Whole.UBFreeOracleIndepBEnvResume
import Equiv.Whole.UBFreeOracleIndepBMemOps

/-!
# Oracle independence (B), M3 share E: the output built-ins `puts`/`putchar`

`EnvStepStmt` (share E) calls `stdio_self :
StdioStmt` from its built-in arm for `f = .puts ∨ f = .putchar`. `puts`/`putchar` under their limits
(`withLimits`) are blind to the layout under `MemJ A`
when their arguments avoid `A`, and every value they return is an integer:

* `withLimits` (`withLimits_selfA`, public for the other built-in arms): the activation mark is the
  block count (`selfR_actMark`), the activation push and pop change only the activations, and the
  activation's exit request is nothing at `Mem`;
* `puts`'s C string (`Libc.cStr`): `Mem.readCStr` at a pointer avoiding `A` reads the same bytes in
  renamed memories (`readCStr_ren`: `Mem.check`'s record differs only by its address, the bytes are
  not fragments outside `A`, `uninitAt` reads contents and liveness), also after masking the unread
  bytes (`MemJ.maskUnread`, `AddrRen.maskUnread`); the effect check (`checkEffect`) reads the block
  records only through their kind, size, liveness and escape, never the address
  (`accessVerdictIn_blind`, `rootSets_blind`), and writes only the activations;
* `outEnd?`/`writeOrFail` read the environment's answer, `errnoSet` the activations, `natArg` the
  argument: all blind.

A `.noprov` pointer argument needs no premise: `Mem.readCStr` refuses it in `Mem.deref` whatever the
memory.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

/-! ## Block records under blinding -/

theorem meta?_blind (m : Mem) (b : BlockId) :
    (Mem.blind m).meta? b = (m.meta? b).map BlockMeta.blind := by
  simp only [Mem.blind, Mem.meta?, Array.getElem?_map]

theorem rootSets_blind (s : St) (q : Ptr) : (St.blind s).rootSets q = s.rootSets q := by
  show rootSetsIn s.envHeld (Mem.blind s.mem).meta? q = rootSetsIn s.envHeld s.mem.meta? q
  have h1 : ∀ held b, heldIn held (Mem.blind s.mem).meta? b = heldIn held s.mem.meta? b := by
    intro held b; simp only [heldIn, recEscaped_blind]
  simp only [rootSetsIn, h1]

/-- The errno-free access check (`accessCheckIn`, llvm2lean IR/Sem/State.lean:1931-1949) under
blinding. -/
theorem accessCheckIn_blind (s : St) (b : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat)
    (w mk : Bool) :
    accessCheckIn (St.blind s) b x cands n w mk =
      (accessCheckIn s b x cands n w mk).map (Option.map fun t => (BlockMeta.blind t.1, t.2)) := by
  simp only [accessCheckIn, St.liveActsFor_eq, HeapReg.recsOf_mem, HeapReg.since_mem]
  rw [show (St.blind s).mem = Mem.blind s.mem from rfl, meta?_blind,
    show (St.blind s).acts = s.acts from rfl]
  cases cands.findSome? (rootsForbid s.acts · x n w) with
  | some why => rfl
  | none =>
    cases s.mem.meta? b with
    | none => rfl
    | some k =>
      simp only [Option.map_some]
      -- `Act.forbids`/`Act.noteWrite` read the record's kind only (`Act.exempt`)
      have h1 : ∀ (a : Act) bs, a.forbids Mem.since bs b (BlockMeta.blind k) w =
          a.forbids Mem.since bs b k w := fun _ _ => rfl
      simp only [h1]
      split
      · rfl
      · split
        · rfl
        · cases Act.accessAll b cands x n w mk s.acts <;> rfl

/-- Blinding keeps which block is the `errno` object: the address table and the block's kind
(`StG.errnoAt`, llvm2lean IR/Sem/State.lean:1898). -/
theorem errnoAt_blind (s : St) (b : BlockId) : (St.blind s).errnoAt b = s.errnoAt b := by
  simp only [StG.errnoAt, HeapReg.recsOf_mem]
  rw [show (St.blind s).mem = Mem.blind s.mem from rfl, meta?_blind,
    show (St.blind s).addrs = s.addrs from rfl]
  cases s.mem.meta? b <;> rfl

/-- `accessCheck` (llvm2lean IR/Sem/State.lean:1955-1960): on the `errno` block it checks the
`errnoView` state; blinding commutes with that view. -/
theorem accessCheck_blind (s : St) (b : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat)
    (w mk : Bool) :
    accessCheck (St.blind s) b x cands n w mk =
      (accessCheck s b x cands n w mk).map (Option.map fun t => (BlockMeta.blind t.1, t.2)) := by
  unfold accessCheck
  rw [errnoAt_blind]
  split
  · rw [show (St.blind s).errnoView = St.blind s.errnoView from rfl, accessCheckIn_blind,
      show (St.blind s).acts = s.acts from rfl]
    cases accessCheckIn s.errnoView b x cands n w mk with
    | error e => rfl
    | ok r => cases r <;> rfl
  · exact accessCheckIn_blind s b x cands n w mk

theorem accessVerdictIn_blind (s : St) (q : Ptr) (n : Nat) (w mk : Bool) :
    accessVerdictIn (St.blind s) q n w mk =
      (accessVerdictIn s q n w mk).map (Option.map fun t => (BlockMeta.blind t.1, t.2)) := by
  unfold accessVerdictIn
  simp only [rootSets_blind, accessCheck_blind]
  cases accessCheck s q.blk q.off.toNat (s.rootSets q) n w mk with
  | error e => rfl
  | ok r =>
    cases r with
    | none => rfl
    | some t => simp only [errnoAt_blind]; rfl

/-! ## The effect check -/

section
variable {A : List BlockId}

theorem selfR_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    SelfR (MemJ A) (checkEffect p n w d : M (List Nat)) := by
  unfold checkEffect
  refine SelfR.get_bind (fun s => ?_) (fun s => ?_)
  · show (if (St.blind s).accessFree = true then _ else _) = if s.accessFree = true then _ else _
    have ha : (St.blind s).accessFree = s.accessFree := rfl
    rw [ha]
    split
    · rfl
    · cases p with
      | val q =>
        simp only [St.accessVerdict_eq, checkForeign_mem, rootSets_blind]
        rw [accessVerdictIn_blind,
          show (St.blind s).relaxNone = St.blind s.relaxNone from rfl, accessVerdictIn_blind]
        cases accessVerdictIn s q n w true with
        | error e =>
          cases accessVerdictIn s.relaxNone q n false true with
          | error e' => rfl
          | ok r => cases r with
            | none => rfl
            | some t => rfl
        | ok r => cases r with
          | none => rfl
          | some t => rfl
      | _ => rfl
  · split
    · exact SelfR.pure' _
    · split
      · rename_i q
        simp only [checkForeign_mem]
        refine SelfR.bind (SelfR.pure' _) fun _ => ?_
        split
        · split
          · split
            · exact SelfR.ub' _
            · exact SelfR.pure' _
            · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => SelfR.pure' _
          · exact SelfR.ub' _
        · exact SelfR.pure' _
        · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => SelfR.pure' _
      · exact SelfR.pure' _

/-! ## C strings -/

theorem uninitAt_ren {m m' : Mem} (h : AddrRen m m') (b : BlockId) (o : Nat) :
    m'.uninitAt b o = m.uninitAt b o := by
  unfold Mem.uninitAt
  rw [h.contents]
  rcases h.meta?_eq b with ⟨h1, h2⟩ | ⟨k, a, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; rfl

theorem readCStr_go_ren {m m' : Mem} (h : AddrRen m m') (ha : AllAlive m) (q : Ptr)
    (hnf : ∀ o, NotFrag (m.byteAt q.blk o)) (left : Nat) :
    ∀ (fuel i : Nat) (acc : Array UInt8),
      Mem.readCStr.go m' q left fuel i acc = Mem.readCStr.go m q left fuel i acc
  | 0, _, _ => rfl
  | fuel + 1, i, acc => by
    have hl : ∀ (o : BitVec 64), m'.loadU (.int 8) (.val { blk := q.blk, off := o, tags := q.tags }) 1
        = m.loadU (.int 8) (.val { blk := q.blk, off := o, tags := q.tags }) 1 := fun o =>
      loadU_ren h ha (.int 8) _ 1 (fun q2 hq2 => by cases hq2; exact hnf)
    unfold Mem.readCStr.go
    simp only [hl, uninitAt_ren h, readCStr_go_ren h ha q hnf left fuel]

/-- **A C string at a pointer avoiding `A` reads the same bytes** in renamed memories. -/
theorem readCStr_ren {m m' : Mem} (h : AddrRen m m') (hJ : MemJ A m) {p : PPtr} (hp : PAvoid A p)
    (max : Option Nat) : m'.readCStr p max = m.readCStr p max := by
  cases p with
  | noprov => rfl
  | poison => rfl
  | val q =>
    have hq : q.blk ∉ A := hp.1 q rfl
    obtain ⟨ad, hc⟩ := check_ren h hJ.inv.alive q 1 1 .read
    have hhid : m'.hiddenAt q.blk = m.hiddenAt q.blk := by
      unfold Mem.hiddenAt
      rcases h.meta?_eq q.blk with ⟨h1, h2⟩ | ⟨k, a, h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; rfl
    have hsz : ((m'.meta? q.blk).map (·.size)) = ((m.meta? q.blk).map (·.size)) := by
      rcases h.meta?_eq q.blk with ⟨h1, h2⟩ | ⟨k, a, h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; rfl
    simp only [Mem.readCStr, Mem.deref, bind, Except.bind, hhid, hc, hsz]
    split
    · rfl
    · cases m.check q 1 1 .read with
      | error e => rfl
      | ok k =>
        simp only [Except.map]
        split
        · rfl
        · exact readCStr_go_ren h hJ.inv.alive q (hJ.noFrag q.blk hq) _ _ _ _

theorem readCStr_blind {p : PPtr} (hp : PAvoid A p) (max : Option Nat) (ur : List Nat) :
    ReadBlind (MemJ A) (fun mm => (mm.maskUnread p ur).readCStr p max) := by
  intro m m' h hJ _
  show ResRelU Eq ((m.maskUnread p ur).readCStr p max) ((m'.maskUnread p ur).readCStr p max)
  rw [readCStr_ren (h.maskUnread p ur) (hJ.maskUnread p ur) hp max]
  exact ResRelU.refl _

variable [Who]

theorem selfR_cStr {p : PPtr} (hp : PAvoid A p) (max : Option Nat) (defer : Bool) :
    SelfR (MemJ A) (Libc.cStr p max defer : M (List UInt8)) := by
  unfold Libc.cStr
  simp only [access_mem, memAccess_readCStr]
  refine SelfR.bind (SelfR.memRead' (readCStr_blind hp max [])) fun bs => ?_
  split
  · exact SelfR.bind (selfR_checkEffect p _ false defer) fun ur =>
      SelfR.memRead' (readCStr_blind hp max ur)
  · exact SelfR.bind (SelfR.pure' _) fun ur => SelfR.memRead' (readCStr_blind hp max ur)

/-! ## The limits -/

theorem selfR_exitLimits (b : Bool) : SelfR (MemJ A) (exitLimits b : M Unit) := by
  unfold exitLimits
  split
  · exact SelfR.pure' _
  · simp only [access_actExit_mem]
    exact SelfR.bind (SelfR.pure' _) fun _ => SelfR.modify' (fun _ => rfl) (fun _ => rfl)

/-- **A built-in under its limits** is blind when the built-in is (public, for the other arms of
`EnvStepStmt`). -/
theorem withLimits_selfA {α : Type} {P : α → Prop} (e : EnvFrame) {x : M α} (stays : α → Bool)
    (hx : SelfA A P x) : SelfA A P (withLimits e x stays : M α) := by
  unfold withLimits
  refine SelfA.bindR (selfR_actMark _) fun _ => ?_
  refine SelfA.bindR (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
  exact SelfA.bind' hx fun r hr => SelfA.bindR (selfR_exitLimits _) fun _ => SelfA.pure' hr

/-! ## `puts`, `putchar` -/

omit [Who] in
theorem SelfA.liftExcept_post {α : Type} {P : α → Prop} (x : Except Outcome α)
    (h : ∀ a, x = .ok a → P a) : SelfA A P (IR.liftExcept x : M α) := by
  cases x with
  | ok a => exact SelfA.pure' (h a rfl)
  | error e => exact RSI.throw e

/-! ### The output and `errno` paths at a general memory invariant `J`

`emitTo`/`write`/`outTarget`/`writeOrFail` touch no memory, so they are blind at every `J`. The
`errno` store (`errnoStore`) writes the `i32` initialiser of the `errno` object: blind at every `J`
closed under writes of non-fragment bytes (`hJW`). The `MemJ A` forms below are their instances
(`MemJ.writeBytes`), and `UBFreeOracleIndepAStepAlloc`/`UBFreeOracleIndepAStepCall` use the general
ones. -/

section General
variable {J : Mem → Prop}

omit [Who] in
/-- The output's destination gets the bytes as one event, or nothing (`Libc.emitTo`, llvm2lean
IR/Sem/Libc/Base.lean:238-241). -/
theorem selfR_emitToW (to : Libc.OutTo) (out : List UInt8) :
    SelfR J (Libc.emitTo to out : M Unit) := by
  unfold Libc.emitTo
  split
  · exact SelfR.emit' _
  · exact SelfR.pure' _

omit [Who] in
theorem selfR_writeW (out : Array Char) (to : Libc.OutTo) :
    SelfR J (Libc.write out to : M Unit) := by
  unfold Libc.write
  split
  · exact SelfR.pure' _
  · exact selfR_emitToW _ _

/-- Where the output goes reads the OS state only (`Libc.outTarget`, llvm2lean
IR/Sem/Libc/Base.lean:232-234; at `Mem` the request is `osReqPlain .get`, HeapClass.lean:109-110),
which blinding the memory keeps. -/
theorem selfR_outTargetW (fd : Nat) : SelfR J (Libc.outTarget fd : M Libc.OutTo) := by
  unfold Libc.outTarget
  split
  · refine SelfR.bind ?_ fun _ => SelfR.pure' _
    show SelfR J (osReqPlain .get : M _)
    unfold osReqPlain
    exact SelfR.get_bind (fun _ => rfl) fun _ => SelfR.pure' _
  · exact SelfR.pure' _

theorem selfR_writeOrFailW (out : Array Char) (fd : Nat) :
    SelfR J (Libc.writeOrFail out fd : M (Except Nat Nat)) := by
  unfold Libc.writeOrFail
  refine SelfR.bind SelfR.chooseEnv' fun k => ?_
  refine SelfR.bind (selfR_outTargetW fd) fun to => ?_
  split
  · exact SelfR.bind (selfR_writeW out to) fun _ => SelfR.pure' _
  · exact SelfR.bind (selfR_emitToW _ _) fun _ => SelfR.pure' _

omit [Who] in
/-- Writing a global's initialiser of a bits type (`Mem.initGlobal`, llvm2lean
IR/Memory/Mem.lean:1899-1905) on renamed memories: the block's size is blind, and the bytes are no
pointer fragments, which `J` is closed under (`hJW`). -/
theorem initGlobal_writeBlindW
    (hJW : ∀ mm b o bs, (∀ x ∈ bs, NotFrag x) → J mm → J (mm.writeBytes b o bs))
    (b : BlockId) (t : Ty) (v : Val) (ht : Equiv.Ops.MemInvInitF4.BitsTy t) :
    WriteBlind J (fun m => (m.initGlobal b t v).map fun m1 => ((), m1)) := by
  intro m m' hm hJ hJ'
  have hk := hm.meta?_blind b
  have hnf : ∀ n, ∀ x ∈ encodeInit t v n, NotFrag x := fun n x hx => by
    obtain ⟨_, _, rfl⟩ := Equiv.Ops.MemInvInitF4.encodeInit_bits ht v n x hx
    trivial
  unfold Mem.initGlobal
  by_cases hs : t.storable
  · simp only [hs, not_true_eq_false, ite_false]
    cases h1 : m.meta? b with
    | none =>
      cases h2 : m'.meta? b with
      | none => exact .inr (.inr (.inl ⟨_, _, rfl, rfl, OutRel.refl _⟩))
      | some _ => rw [h1, h2] at hk; cases hk
    | some k =>
      cases h2 : m'.meta? b with
      | none => rw [h1, h2] at hk; cases hk
      | some k' =>
        rw [h1, h2] at hk
        have hsz : k.size = k'.size := by
          have := congrArg (fun x => x.map (fun k => k.size)) hk
          simpa [BlockMeta.blind] using this
        simp only [hsz]
        split
        · exact .inr (.inr (.inr ⟨(), _, _, rfl, rfl, hm.writeBytes _ _ _,
            hJW _ _ _ _ (hnf _) hJ, hJW _ _ _ _ (hnf _) hJ'⟩))
        · exact .inr (.inr (.inl ⟨_, _, rfl, rfl, OutRel.refl _⟩))
  · simp only [hs]
    exact .inr (.inr (.inl ⟨_, _, rfl, rfl, OutRel.refl _⟩))

/-- The store into the `errno` object (`Libc.errnoStore`, llvm2lean IR/Sem/Libc/Base.lean:366-377):
the object's address (`errnoHere?`, the address table), the activations and `tagged` are blind,
the error number is `code` or the environment's answer, and the store is an `i32` initialiser. -/
theorem selfR_errnoStoreW
    (hJW : ∀ mm b o bs, (∀ x ∈ bs, NotFrag x) → J mm → J (mm.writeBytes b o bs))
    (code : Option Nat) : SelfR J (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore
  refine SelfR.get_bind (fun _ => rfl) fun s => ?_
  split
  · refine SelfR.bind ?_ fun v => ?_
    · split
      · exact SelfR.pure' _
      · exact SelfR.bind SelfR.chooseEnv' fun _ => SelfR.pure' _
    simp only [checkForeign_mem]
    refine SelfR.bind (SelfR.pure' _) fun _ => ?_
    have hw : ∀ b, SelfR J (LHeap.access ‹Who› (.initGlobal b (.int 32)
        (.int 32 (.val (BitVec.ofNat 32 v)))) : M Unit) := fun b => by
      simp only [access_mem, memAccess]
      exact SelfR.memWrite' (initGlobal_writeBlindW hJW _ _ _ trivial)
    split
    · split
      · exact SelfR.bind (SelfR.ub' _) fun _ => hw _
      · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => hw _
    · exact hw _
  · exact SelfR.pure' _

theorem selfR_errnoSetW
    (hJW : ∀ mm b o bs, (∀ x ∈ bs, NotFrag x) → J mm → J (mm.writeBytes b o bs))
    (e : EnvFrame) (dc : Decl) (failed : Bool) (code : Option Nat) :
    SelfR J (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet
  refine SelfR.get_bind (fun _ => rfl) fun s => ?_
  have hjp : SelfR J (if failed = true then Libc.errnoStore code else pure () : M Unit) := by
    split
    · exact selfR_errnoStoreW hJW code
    · exact SelfR.pure' _
  dsimp only
  split
  · exact SelfR.bind (SelfR.ub' _) fun _ => hjp
  · exact hjp

end General

omit [Who] in
theorem selfR_emitTo (to : Libc.OutTo) (out : List UInt8) :
    SelfR (MemJ A) (Libc.emitTo to out : M Unit) := selfR_emitToW to out

omit [Who] in
theorem selfR_write (out : Array Char) (to : Libc.OutTo) :
    SelfR (MemJ A) (Libc.write out to : M Unit) := selfR_writeW out to

theorem selfR_outTarget (fd : Nat) : SelfR (MemJ A) (Libc.outTarget fd : M Libc.OutTo) :=
  selfR_outTargetW fd

theorem selfR_writeOrFail (out : Array Char) (fd : Nat) :
    SelfR (MemJ A) (Libc.writeOrFail out fd : M (Except Nat Nat)) := selfR_writeOrFailW out fd

omit [Who] in
/-- `MemJ A` is closed under writes of non-fragment bytes (`MemJ.writeBytes`). -/
theorem memJ_writeNF : ∀ mm b o bs, (∀ x ∈ bs, NotFrag x) → MemJ A mm →
    MemJ A (mm.writeBytes b o bs) := fun _ b o _ hbs hJ => hJ.writeBytes b o hbs

omit [Who] in
theorem initGlobal_writeBlind (b : BlockId) (t : Ty) (v : Val)
    (ht : Equiv.Ops.MemInvInitF4.BitsTy t) :
    WriteBlind (MemJ A) (fun m => (m.initGlobal b t v).map fun m1 => ((), m1)) :=
  initGlobal_writeBlindW memJ_writeNF b t v ht

theorem selfR_errnoStore (code : Option Nat) : SelfR (MemJ A) (Libc.errnoStore code : M Unit) :=
  selfR_errnoStoreW memJ_writeNF code

theorem selfR_errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool) (code : Option Nat) :
    SelfR (MemJ A) (Libc.errnoSet e dc failed code : M Unit) :=
  selfR_errnoSetW memJ_writeNF e dc failed code

omit [Who] in
/-- The output's end the environment chooses is a trap or a hang, never a value. -/
theorem selfA_outEnd? (e : EnvFrame) :
    SelfA A (fun o : Option Libc.Res => ∀ r, o = some r → ∀ v, r ≠ .ret v)
      (Libc.outEnd? e : M (Option Libc.Res)) := by
  unfold Libc.outEnd?
  refine SelfA.bindR SelfR.chooseEnv' fun k => ?_
  split
  · exact SelfA.pure' fun r hr v => by cases hr; nofun
  · exact SelfA.pure' fun r hr v => by cases hr; nofun
  · exact SelfA.pure' fun r hr => by cases hr

/-- What the output built-ins return: a value only as an integer. -/
def StdioPost (A : List BlockId) (r : Libc.Res) : Prop := ∀ v, r = .ret v → VAvoid A v

omit [Who] in
theorem stdioPost_int (w : Nat) (x : PVal w) : StdioPost A (.ret (.int w x)) := by
  intro v hv; cases hv; exact .int _ _

/-- The tail shared by `puts` and `putchar`: the environment's end, the write, `errno`. -/
theorem selfA_stdioTail (e : EnvFrame) (dc : Decl) (out : Array Char) (res : Nat → Val)
    (hres : ∀ j, ∃ w x, res j = .int w x) :
    SelfA A (StdioPost A) (do
      if let some r := ← Libc.outEnd? e then return r
      match ← Libc.writeOrFail out with
      | .ok j => return Libc.Res.ret (res j)
      | .error _ => do Libc.errnoSet e dc (code := none); return .ret Libc.eof : M Libc.Res) := by
  refine SelfA.bind' (selfA_outEnd? e) fun o ho => ?_
  split
  · rename_i r
    exact SelfA.pure' fun v hv => (ho r rfl v hv).elim
  · refine SelfA.bindR (selfR_writeOrFail out 1) fun wr => ?_
    split
    · rename_i j
      obtain ⟨w, x, hx⟩ := hres j
      rw [hx]; exact SelfA.pure' (stdioPost_int w x)
    · exact SelfA.bindR (selfR_errnoSet e dc true none) fun _ => SelfA.pure' (stdioPost_int _ _)

end

/-! ## The statement -/

section
variable [Who]

/-- **The output built-ins under their limits**: blind, with an integer result in `EnvStepStmt`. -/
def StdioStmt : Prop :=
  ∀ (cfg : SemCfg) (m : Module) (A : List BlockId) (e : EnvFrame) (dc : Decl) (f : Libc.Fn)
    (args : List Val),
    (f = .puts ∨ f = .putchar) → (∀ v ∈ args, VAvoid A v) →
    SelfA A (fun r : Libc.Res => ∀ v, r = .ret v → VAvoid A v)
      (withLimits e (Libc.exec cfg m f e dc args) Libc.Res.endsRun : M Libc.Res)

omit [Who] in
theorem selfR_natArg {A : List BlockId} (w : Nat) (v : Val) : SelfR (MemJ A) (Libc.natArg w v : M Nat) := by
  unfold Libc.natArg
  refine SelfR.bind ?_ fun x => ?_
  · unfold Val.asInt
    split
    · split
      · exact SelfR.pure' _
      · exact SelfR.throwIllFormed' _
    · exact SelfR.throwIllFormed' _
  · split
    · exact SelfR.pure' _
    · exact SelfR.ub' _

theorem stdio_self : StdioStmt := by
  intro cfg m A e dc f args hf hargs
  refine withLimits_selfA e _ ?_
  rcases hf with rfl | rfl
  · show SelfA A (StdioPost A) (Libc.execStdio cfg .puts e dc args : M Libc.Res)
    rcases args with _ | ⟨s, _ | ⟨b, rest⟩⟩
    · exact RSI.throw _
    · have hs : VAvoid A s := hargs s List.mem_cons_self
      show SelfA A (StdioPost A) (do
        let bs ← Libc.cStr (← IR.liftExcept (Libc.ptrVal s))
        if let some r := ← Libc.outEnd? e then return r
        match ← Libc.writeOrFail ((bs.map Libc.byteChar).toArray.push '\n') with
        | .ok j => return .ret (.int 32 (.val (BitVec.ofNat 32 ((j + 1) % 2 ^ 31))))
        | .error _ => do Libc.errnoSet e dc (code := none); return .ret Libc.eof : M Libc.Res)
      refine SelfA.bind' (SelfA.liftExcept_post (P := PAvoid A) (Libc.ptrVal s) ?_) fun p hp => ?_
      · intro p hp
        cases s with
        | ptr q => cases hp; cases hs with | ptr _ h => exact h
        | _ => cases hp
      refine SelfA.bindR (selfR_cStr hp none false) fun bs => ?_
      exact selfA_stdioTail e dc _ (fun j => .int 32 (.val (BitVec.ofNat 32 ((j + 1) % 2 ^ 31))))
        fun j => ⟨_, _, rfl⟩
    · exact RSI.throw _
  · show SelfA A (StdioPost A) (Libc.execStdio cfg .putchar e dc args : M Libc.Res)
    rcases args with _ | ⟨c, _ | ⟨b, rest⟩⟩
    · exact RSI.throw _
    · show SelfA A (StdioPost A) (do
        let b := (← Libc.natArg 32 c) % 256
        if let some r := ← Libc.outEnd? e then return r
        match ← Libc.writeOrFail #[Char.ofNat b] with
        | .ok _ => return .ret (.int 32 (.val (BitVec.ofNat 32 b)))
        | .error _ => do Libc.errnoSet e dc (code := none); return .ret Libc.eof : M Libc.Res)
      refine SelfA.bindR (selfR_natArg 32 c) fun n => ?_
      exact selfA_stdioTail e dc _ (fun _ => .int 32 (.val (BitVec.ofNat 32 (n % 256))))
        fun _ => ⟨_, _, rfl⟩
    · exact RSI.throw _

end

end Equiv.Whole.UBFreeOracleIndepB
