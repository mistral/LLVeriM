import LLVM2Lean.IR.CallKept.Attrs
import LLVM2Lean.IR.CallKept.Float

/-!
# Intrinsics keep a running frame's assertion

`Intrinsic.exec` (`IR/Sem/Intrinsic.lean`; docs: intrinsic functions, "An intrinsic runs in its
caller's frame") runs inline in the frame of the function that calls it: an intrinsic is not an
activation (`beginCall`, `IR/Sem/Step.lean`). Its obligation is to keep a running frame's assertion
`FnKept g` (`intrinsic_fnKept`).

All intrinsics but three keep `CallKept` from their start (`keeps_intrinsicExec`): they read values
and the memory, write bytes (`memcpy`, `memmove`, `memset`, the `checkEffect` poisoning,
`maskCopied`, a system call's copies out), emit an event, touch the OS state and draw the
environment's answers (a system call, `keeps_sysRaw`), or move a block of the innermost frame
between alive and dead (`lifetime`, docs: memory, "llvm.lifetime.start and llvm.lifetime.end").
`lifetime` needs nothing of the frame: it is a `setLive`, which keeps the frames, `used` and every
`hidden` flag, and `GRel` lets the alive set move (`callKept_lifetime`). The three others move the
innermost frame, which `FnKept` allows and `CallKept` does not:

* `stacksave` registers a fresh token block in the innermost frame (`fnKept_stacksave`);
* `stackrestore` ends the frame's blocks registered after the token (dead, not freed), drops them
  from the frame and sets `used` back (`fnKept_stackrestore`);
* `va_start`'s first run makes the variable argument areas in the innermost frame
  (`fnKept_vaStartExec`).

The memory lemmas (`callKept_lifetime`, `callKept_memcpy`, `fnKept_stacksave`, …) are
`IR/CallKept/Mem.lean`'s.

None of the three is a memory intrinsic (`Intrinsic.accessesMemory` is `false`), so a `tail`
memory intrinsic, run between `hideFrame true` and `hideFrame false` (`beginCall`), keeps
`CallKept` (`intrinsic_keeps_of_mem`), which is what `fnKept_hidden_bind`
(`IR/CallKept/Tail.lean`) needs.

`keeps_intrinsicExec` is proved one shape of the argument list at a time
(`keeps_intrinsicExec_0` … `keeps_intrinsicExec_5`; the four bulk memory intrinsics, and with two
arguments `llvm.ptrmask`, `llvm.load.relative`, the minimum and maximum family and the six
`with.overflow` intrinsics, apart): each case unfolds the call, whose `match` reduces on the
constructors, and runs the `Keeps` steps; one proof of all of them exceeds the default heartbeats,
and each proof here stays under half of them.
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

/-! ## Small computations -/

theorem keeps_immBool {v : Val} : Keeps (immBool v) := by
  unfold immBool
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asInt
    | ck_keeps_leaf)

theorem keeps_memLen {w : Nat} {v : Val} : Keeps (memLen w v) := by
  unfold memLen
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_getDefined
    | ck_keeps_leaf)

theorem keeps_checkInlineRanges {i : Intrinsic} {d s : PPtr} {n : Nat} :
    Keeps (checkInlineRanges i d s n) := by
  unfold checkInlineRanges
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkEffect
    | with_reducible exact keeps_checkRead
    | ck_keeps_leaf)

theorem keeps_copyOverlapUB {d s : PPtr} {n : Nat} : Keeps (copyOverlapUB d s n) := by
  unfold copyOverlapUB; ck_keeps

theorem keeps_volatileBulk {vol : Bool} {i : Intrinsic} {d : PPtr} {s : Option PPtr} {n : Nat} :
    Keeps (volatileBulk vol i d s n) := by
  unfold volatileBulk
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkInlineRanges
    | with_reducible exact keeps_copyOverlapUB
    | with_reducible exact keeps_checkEffect
    | with_reducible exact keeps_checkRead
    | with_reducible exact keeps_checkAtomicWrite
    | with_reducible exact Keeps.emit _
    | ck_keeps_leaf)

theorem keeps_volatileAfter {vol : Bool} : Keeps (volatileAfter vol) := by
  unfold volatileAfter
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.chooseEnv
    | ck_keeps_leaf)

theorem keeps_assumeAlignExec {aw ow : Nat} {p a o : Val} :
    Keeps (assumeAlignExec aw ow p a o) := by
  unfold assumeAlignExec
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_asPtr
    | ck_keeps_leaf)

theorem keeps_intLanes {t : Ty} {v : Val} : Keeps (intLanes t v) := by
  unfold intLanes
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_asIntLanes
    | ck_keeps_leaf)

theorem keeps_ofLanes {w : Nat} {isVec : Bool} {xs : List (PVal w)} :
    Keeps (ofLanes w isVec xs) := by
  unfold ofLanes; ck_keeps

theorem keeps_typeidFor {v : Val} : Keeps (Eh.typeidFor v) := by
  unfold Eh.typeidFor
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asPtr
    | with_reducible exact Keeps.getAddrs
    | ck_keeps_leaf)

/-! ## The obligation -/

/-- One step of a `Keeps` proof of an intrinsic's body: the structure, the value and memory
leaves of this module, `Ops`, `Attrs` and `Mem`. -/
syntax "intr_keeps_step" : tactic
macro_rules
  | `(tactic| intr_keeps_step) => `(tactic| first
    | keeps_struct
    | with_reducible exact keeps_asPtr
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_immBool
    | with_reducible exact keeps_memLen
    | with_reducible exact keeps_checkInlineRanges
    | with_reducible exact keeps_copyOverlapUB
    | with_reducible exact keeps_volatileBulk
    | with_reducible exact keeps_volatileAfter
    | with_reducible exact keeps_checkEffect
    | with_reducible exact keeps_checkRead
    | with_reducible exact keeps_poisonInits
    | with_reducible exact keeps_assumeAlignExec
    | with_reducible exact keeps_intLanes
    | with_reducible exact keeps_ofLanes
    | with_reducible exact keeps_asIntLanes
    | with_reducible exact keeps_typeidFor
    | with_reducible exact Keeps.emit _
    | ((with_reducible refine Keeps.memWrite ?_) <;> (intro mm mm' h; first
        | with_reducible exact callKept_lifetime h
        | with_reducible exact callKept_memcpy h
        | with_reducible exact callKept_memmove h
        | with_reducible exact callKept_memset h
        | (cases h; exact callKept_maskCopied _ _ _ _)))
    | ck_keeps_leaf)

theorem keeps_lanes1 {t : Ty} {f : {w : Nat} → PVal w → PVal w} {a : Val} :
    Keeps (lanes1 t f a) := by
  unfold lanes1; repeat' intr_keeps_step

theorem keeps_lanes2 {t : Ty} {f : {w : Nat} → PVal w → PVal w → PVal w} {a b : Val} :
    Keeps (lanes2 t f a b) := by
  unfold lanes2; repeat' intr_keeps_step

theorem keeps_lanes3 {t : Ty} {f : {w : Nat} → PVal w → PVal w → PVal w → PVal w} {a b c : Val} :
    Keeps (lanes3 t f a b c) := by
  unfold lanes3; repeat' intr_keeps_step

/-! ## The variable argument intrinsics (`Sem/VaList.lean`)

`va_end` stores the tag (`callKept_store`), `va_copy` is a `memcpy`; both record the live tags in
the innermost activation (`St.acts`), which `CallKept` does not read. `va_start` is the third intrinsic that moves the innermost frame: its first run makes the
areas there (`vaAreas`), which `FnKept` allows and `CallKept` does not (`fnKept_vaStartExec`). -/

/-- A `Keeps` proof of a variable argument intrinsic's body: `intr_keeps_step`, and the tag's
stores. -/
macro "va_keeps" : tactic => `(tactic| repeat' (first
    | intr_keeps_step
    | ((with_reducible refine Keeps.memWrite ?_) <;>
        (intro _ _ h; first | exact callKept_store h | exact callKept_storeVia h))))

theorem keeps_vaCopyBytes {d s : PPtr} : Keeps (vaCopyBytes d s) := by
  unfold vaCopyBytes; va_keeps
theorem keeps_vaEndExec {p : Val} : Keeps (vaEndExec p) := by
  unfold vaEndExec; va_keeps; all_goals exact Keeps.chooseInt
theorem keeps_vaCopyExec {d s : Val} : Keeps (vaCopyExec d s) := by
  unfold vaCopyExec
  repeat' (first | with_reducible exact keeps_vaCopyBytes | intr_keeps_step)

/-! ### IR/Sem/Sys/Raw.lean: the raw entry

`Intrinsic.syscall` runs a system call whole in its caller's step (`Sys.raw`): the registers'
words, the OS requests (`Keeps.osReq`), the environment's answers (`Keeps.draw_of`) and the
caller's bytes, read as `llvm.memcpy` reads them (`Sys.rawCopyIn`) and stored as
`Libc.storeBytes` stores them (`Sys.rawCopyOut`, `callKept_storeVia`). -/

/-- The registers' words (`Sys.rawWords`): reads of values. -/
theorem keeps_rawWords : ∀ vs : List Val, Keeps (Sys.rawWords vs : M (List Nat))
  | [] => Keeps.pure _
  | _ :: vs => by
    rw [Sys.rawWords]
    repeat' (first
      | with_reducible exact keeps_rawWords vs
      | with_reducible exact keeps_getDefined
      | intr_keeps_step)

/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
theorem keeps_rawDecode {mem : Bool} {num : Val} {args : List Val} :
    Keeps (Sys.rawDecode mem num args : M (OS.Linux.Call Val)) := by
  unfold Sys.rawDecode
  repeat' (first | with_reducible exact keeps_rawWords _ | intr_keeps_step)

/-- The caller's bytes read at the raw entry (`Sys.rawCopyIn`). -/
theorem keeps_rawCopyIn {bulk : Option Nat} {p : Val} {n : Nat} :
    Keeps (Sys.rawCopyIn bulk p n : M (List UInt8)) := by
  unfold Sys.rawCopyIn; repeat' intr_keeps_step

/-- The bytes stored for the caller at the raw entry (`Sys.rawCopyOut`), as `Libc.storeBytes`. -/
theorem keeps_rawCopyOut {bulk : Option Nat} {p : Val} {bs : List UInt8} :
    Keeps (Sys.rawCopyOut bulk p bs : M Unit) := by
  unfold Sys.rawCopyOut; repeat' intr_keeps_step
  all_goals (refine Keeps.memWrite ?_; intro _ _ h; exact callKept_storeVia h)

/-- The steps of a section run through an instance at the raw entry (`OSOps.run`). -/
macro "raw_run_keeps" : tactic => `(tactic| (
  have hD := Keeps.answer_of keeps_chooseEnvs
  have hS := Keeps.src_of keeps_chooseEnvs
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll
  ck_keeps
  all_goals first
    | with_reducible exact keeps_rawCopyIn
    | with_reducible exact keeps_rawCopyOut
    | with_reducible exact hD _ _
    | with_reducible exact hS _ _
    | with_reducible exact Keeps.emit _))

/-- A section through the instance at the raw entry (`OSOps.run` over `Sys.rawOps`). -/
theorem keeps_rawOpsRun {cfg : SemCfg} {A R : Type} {sp : OS.Spec PosixExt A Val R} {a : A} :
    Keeps ((Sys.rawOps cfg).run sp a : M (Option R)) := by
  unfold Sys.rawOps; raw_run_keeps
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
theorem keeps_quietOpsRun {cfg : SemCfg} {A R : Type} {sp : OS.Spec PosixExt A Val R} {a : A} :
    Keeps ((Sys.quietOps cfg).run sp a : M (Option R)) := by
  unfold Sys.quietOps Sys.rawOps; raw_run_keeps
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
theorem keeps_inOpsRun {cfg : SemCfg} {A R : Type} {sp : OS.Spec PosixExt A Val R} {a : A} :
    Keeps ((Sys.inOps cfg).run sp a : M (Option R)) := by
  unfold Sys.inOps Sys.rawOps; raw_run_keeps

/-- What a section's run gives (`Sys.retOf`). -/
theorem keeps_retOf {x : Option (OS.Linux.Next (OS.Linux.Call Val))} :
    Keeps (Sys.retOf x : M Sys.Ret) := by
  unfold Sys.retOf; ck_keeps

/-- The three sections of a call at the raw entry (`Sys.rawSection`, `Sys.quietSection`,
`Sys.inSection`). -/
theorem keeps_rawSection {cfg : SemCfg} {c : OS.Linux.Call Val} :
    Keeps (Sys.rawSection cfg c : M Sys.Ret) := by
  unfold Sys.rawSection; ck_keeps
  all_goals first | with_reducible exact keeps_rawOpsRun | with_reducible exact keeps_retOf
theorem keeps_quietSection {cfg : SemCfg} {c : OS.Linux.Call Val} :
    Keeps (Sys.quietSection cfg c : M Sys.Ret) := by
  unfold Sys.quietSection; ck_keeps
  all_goals first | with_reducible exact keeps_quietOpsRun | with_reducible exact keeps_retOf
theorem keeps_inSection {cfg : SemCfg} {c : OS.Linux.Call Val} :
    Keeps (Sys.inSection cfg c : M Sys.Ret) := by
  unfold Sys.inSection; ck_keeps
  all_goals first | with_reducible exact keeps_inOpsRun | with_reducible exact keeps_retOf

/-- The sections that copy nothing (`Sys.rawQuiet`), by induction on the fuel. -/
theorem keeps_rawQuiet {cfg : SemCfg} : ∀ k c, Keeps (Sys.rawQuiet cfg k c : M Sys.Ret)
  | 0, _ => by rw [Sys.rawQuiet]; exact Keeps.unsupported _
  | k + 1, _ => by
    have ih := keeps_rawQuiet (cfg := cfg) k
    rw [Sys.rawQuiet]; ck_keeps
    all_goals first | with_reducible exact keeps_quietSection | with_reducible exact ih _

/-- A call's sections from its first copying phase (`Sys.rawCopying`). -/
theorem keeps_rawCopying {cfg : SemCfg} {c : OS.Linux.Call Val} :
    Keeps (Sys.rawCopying cfg c : M Sys.Ret) := by
  have hQ := keeps_rawQuiet (w := w) (cfg := cfg) Sys.rawFuel
  unfold Sys.rawCopying; ck_keeps
  all_goals first
    | with_reducible exact keeps_inSection
    | with_reducible exact keeps_rawSection
    | with_reducible exact hQ _

/-- **A system call through the raw entry, whole in this step, keeps `CallKept`** (`Sys.raw`):
the decoding, the start (`Keeps.ensureStarted_of`), then every section (`Sys.rawWhole`). -/
theorem keeps_sysRaw {cfg : SemCfg} {mem : Bool} {num : Val} {args : List Val} :
    Keeps (Sys.raw cfg mem num args : M Sys.Ret) := by
  have hS := Keeps.ensureStarted_of keeps_chooseEnvs cfg
  have hQ := keeps_rawQuiet (w := w) (cfg := cfg) Sys.rawFuel
  have hP := Keeps.src_of keeps_chooseEnvs cfg
  unfold Sys.raw Sys.rawWhole; ck_keeps
  all_goals first
    | with_reducible exact keeps_rawDecode
    | with_reducible exact hS
    | with_reducible exact hQ _
    | with_reducible exact hP _
    | with_reducible exact keeps_rawCopying

/-- **A raw call that goes on in a later step keeps `CallKept`** (`Sys.rawResume`). -/
theorem keeps_rawResume {cfg : SemCfg} {c : OS.Linux.Call Val} :
    Keeps (Sys.rawResume cfg c : M Sys.Ret) := by
  have hP := Keeps.src_of keeps_chooseEnvs cfg
  unfold Sys.rawResume; ck_keeps
  all_goals first
    | with_reducible exact keeps_rawSection
    | with_reducible exact hP _

macro_rules | `(tactic| intr_keeps_step) => `(tactic| with_reducible exact keeps_sysRaw)

/-- The body of a `keeps_intrinsicExec` case: the call unfolded (its `match` reduces on the
constructors), then `intr_keeps_step`. -/
macro "intr_keeps_body" : tactic => `(tactic| (
  delta Intrinsic.exec; dsimp only
  repeat' (first
    | intr_keeps_step
    | with_reducible exact keeps_lanes1
    | with_reducible exact keeps_lanes2
    | with_reducible exact keeps_lanes3
    | with_reducible exact keeps_vaEndExec
    | with_reducible exact keeps_vaCopyExec
    | with_reducible exact keeps_fmaVal _ _ _ _ _
    | with_reducible exact keeps_fmuladdVal _ _ _ _ _
    | with_reducible exact keeps_pick _ _)))

/-- `keeps_intrinsicExec` at one shape of the argument list, a case per intrinsic. One shape per
theorem (and the costliest cases apart: the four bulk memory intrinsics, and the two-argument cases
`keeps_intrinsicExec_2` takes from lemmas) keeps each proof small. -/
macro "intr_keeps_cases" : tactic => `(tactic| (
  intro i h₁ h₂ h₃
  cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ | skip
  all_goals intr_keeps_body))

section Shapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem keeps_intrinsicExec_0 : ∀ i : Intrinsic, i ≠ .stacksave → i ≠ .stackrestore →
    i ≠ .vaStart → Keeps (Intrinsic.exec i [] fty cfg) := by intr_keeps_cases
theorem keeps_intrinsicExec_1 : ∀ i : Intrinsic, i ≠ .stacksave → i ≠ .stackrestore →
    i ≠ .vaStart → Keeps (Intrinsic.exec i [a] fty cfg) := by intr_keeps_cases
theorem keeps_intrinsicExec_ptrmask : Keeps (Intrinsic.exec .ptrmask [a, b] fty cfg) := by
  intr_keeps_body
theorem keeps_intrinsicExec_loadRelative :
    Keeps (Intrinsic.exec .loadRelative [a, b] fty cfg) := by
  intr_keeps_body
theorem keeps_intrinsicExec_fminmax {k : FMinMax} :
    Keeps (Intrinsic.exec (.fminmax k) [a, b] fty cfg) := by
  intr_keeps_body
/-- The six `with.overflow` intrinsics (`OvfIntr.ofIntrinsic`), the costliest two-argument cases. -/
theorem keeps_intrinsicExec_ovf : ∀ i : Intrinsic, (OvfIntr.ofIntrinsic i).isSome →
    Keeps (Intrinsic.exec i [a, b] fty cfg) := by
  intro i h
  cases i <;> first | exact absurd h (by decide) | intr_keeps_body
theorem keeps_intrinsicExec_2 : ∀ i : Intrinsic, i ≠ .stacksave → i ≠ .stackrestore →
    i ≠ .vaStart → Keeps (Intrinsic.exec i [a, b] fty cfg) := by
  intro i h₁ h₂ h₃
  cases i <;> first
    | exact absurd rfl h₁
    | exact absurd rfl h₂
    | exact absurd rfl h₃
    | with_reducible exact keeps_intrinsicExec_ptrmask
    | with_reducible exact keeps_intrinsicExec_loadRelative
    | with_reducible exact keeps_intrinsicExec_fminmax
    | exact keeps_intrinsicExec_ovf _ rfl
    | intr_keeps_body
theorem keeps_intrinsicExec_3 : ∀ i : Intrinsic, i ≠ .stacksave → i ≠ .stackrestore →
    i ≠ .vaStart → Keeps (Intrinsic.exec i [a, b, c] fty cfg) := by intr_keeps_cases
theorem keeps_intrinsicExec_memcpy :
    Keeps (Intrinsic.exec .memcpy [a, b, c, d] fty cfg) := by
  intr_keeps_body
theorem keeps_intrinsicExec_memcpyInline :
    Keeps (Intrinsic.exec .memcpyInline [a, b, c, d] fty cfg) := by
  intr_keeps_body
theorem keeps_intrinsicExec_memmove :
    Keeps (Intrinsic.exec .memmove [a, b, c, d] fty cfg) := by
  intr_keeps_body
theorem keeps_intrinsicExec_memset :
    Keeps (Intrinsic.exec .memset [a, b, c, d] fty cfg) := by
  intr_keeps_body
theorem keeps_intrinsicExec_4 : ∀ i : Intrinsic, i ≠ .stacksave → i ≠ .stackrestore →
    i ≠ .vaStart → Keeps (Intrinsic.exec i [a, b, c, d] fty cfg) := by
  intro i h₁ h₂ h₃
  cases i <;> first
    | exact absurd rfl h₁
    | exact absurd rfl h₂
    | exact absurd rfl h₃
    | with_reducible exact keeps_intrinsicExec_memcpy
    | with_reducible exact keeps_intrinsicExec_memcpyInline
    | with_reducible exact keeps_intrinsicExec_memmove
    | with_reducible exact keeps_intrinsicExec_memset
    | intr_keeps_body
theorem keeps_intrinsicExec_5 : ∀ i : Intrinsic, i ≠ .stacksave → i ≠ .stackrestore →
    i ≠ .vaStart → Keeps (Intrinsic.exec i (a :: b :: c :: d :: e :: rest) fty cfg) := by
      intr_keeps_cases

end Shapes

/-- **Every intrinsic but `stacksave`, `stackrestore` and `va_start` keeps `CallKept`.** -/
theorem keeps_intrinsicExec {i : Intrinsic} {args : List Val} {fty : FnTy} {cfg : SemCfg}
    (h₁ : i ≠ .stacksave) (h₂ : i ≠ .stackrestore) (h₃ : i ≠ .vaStart) :
    Keeps (Intrinsic.exec i args fty cfg) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · exact keeps_intrinsicExec_0 i h₁ h₂ h₃
  · exact keeps_intrinsicExec_1 i h₁ h₂ h₃
  · exact keeps_intrinsicExec_2 i h₁ h₂ h₃
  · exact keeps_intrinsicExec_3 i h₁ h₂ h₃
  · exact keeps_intrinsicExec_4 i h₁ h₂ h₃
  · exact keeps_intrinsicExec_5 i h₁ h₂ h₃

/-- **`va_start` keeps a running frame's assertion**: its checks keep `CallKept`, its first run
makes the areas in the frame (`fnKept_vaAreas`), then the tag's store. -/
theorem fnKept_vaStartExec (g : Glob) (p : Val) :
    KT (fun s => FnKept g (globOf s.mem)) (vaStartExec p : M Unit)
      (fun _ s => FnKept g (globOf s.mem)) := by
  unfold vaStartExec
  simp only [access_mem, memAccess_store]
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | ((with_reducible refine KT.modify ?_) <;> (intro _ h; exact h))
    | with_reducible exact KT.ub_bind _
    | with_reducible exact KT.ub _
    | with_reducible refine keeps_asPtr.kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible refine Keeps.get.kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible refine keeps_checkEffect.discard.kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible refine keeps_checkR.kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible refine (fnKept_vaAreas g).bind fun _ => ?_
    | with_reducible refine (fnKept_storeReq g _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine keeps_vaFill.kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible exact keeps_vaFill.kt fun _ _ _ h hk => h.callKept hk
    | split
    | dsimp only)

/-- **An intrinsic keeps a running frame's assertion** (docs: intrinsic functions, "An intrinsic
runs in its caller's frame"): it runs inline in the frame of the function that calls it
(`beginCall`). `stacksave`, `stackrestore` and `va_start` move that frame (`fnKept_stacksave`,
`fnKept_stackrestore`, `fnKept_vaStartExec`); every other intrinsic keeps `CallKept`
(`keeps_intrinsicExec`). -/
theorem intrinsic_fnKept (g : Glob) (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) :
    KT (fun s => FnKept g (globOf s.mem)) (Intrinsic.exec i args fty cfg)
      (fun _ s => FnKept g (globOf s.mem)) := by
  by_cases h₃ : i = .vaStart
  · subst h₃
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact (Keeps.throwIllFormed _).fnKept g
    · exact (fnKept_vaStartExec g a).bind fun _ => KT.pure _ fun _ h => h
    · exact (Keeps.throwIllFormed _).fnKept g
  by_cases h₁ : i = .stacksave
  · subst h₁
    rcases args with _ | ⟨a, rest⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact Keeps.chooseInt.kt_bind (fun _ _ h hk => h.callKept hk) fun c =>
        (KT.liftMem fun _ hs _ _ hm => fnKept_stacksave hs hm).bind fun _ =>
          KT.pure _ fun _ h => h
    · exact (Keeps.throwIllFormed _).fnKept g
  by_cases h₂ : i = .stackrestore
  · subst h₂
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact (Keeps.throwIllFormed _).fnKept g
    · exact keeps_asPtr.kt_bind (fun _ _ h hk => h.callKept hk) fun q =>
        (KT.memWrite fun _ hs _ hm => fnKept_stackrestore hs hm).bind fun _ =>
          KT.pure _ fun _ h => h
    · exact (Keeps.throwIllFormed _).fnKept g
  exact (keeps_intrinsicExec h₁ h₂ h₃).fnKept g

/-- **A memory intrinsic keeps `CallKept`**: the window of a `tail` memory intrinsic, between
`hideFrame true` and `hideFrame false` (`beginCall`, `fnKept_hidden_run`). The memory intrinsics
(`Intrinsic.accessesMemory`: `memcpy`, `memcpy.inline`, `memmove`, `memset`, `va_end`, `va_copy`,
`load.relative`) are none of the three that `keeps_intrinsicExec` leaves out (`stacksave`,
`stackrestore`, `va_start`). -/
theorem intrinsic_keeps_of_mem (i : Intrinsic) (args : List Val) (fty : FnTy) (cfg : SemCfg)
    (h : i.accessesMemory = true) : Keeps (Intrinsic.exec i args fty cfg) := by
  refine keeps_intrinsicExec ?_ ?_ ?_ <;> (rintro rfl; simp [Intrinsic.accessesMemory] at h)

end LLVM2Lean.IR.CallKept
