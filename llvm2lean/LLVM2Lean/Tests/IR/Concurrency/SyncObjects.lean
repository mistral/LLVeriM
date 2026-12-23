import LLVM2Lean.IR.Concurrency.ThreadLib

/-!
# LLVM's blocking primitives, written out (`IR/Concurrency/ThreadLib.lean`, `FVM.SyncObjects`)

The mutex, condition-variable and guard calls and steps are the library's protocols
(`FVM.SyncObjects`) at LLVM's accesses (`syncOps`): each is, by definition (`rfl`), the sequence of
LLVM instructions below, run as the machine runs them (`syncAcc`), with LLVM's decodings, checks,
UB messages and returns, in the same order. The owner words are LLVM's errors and words, at the
code of the thread's id (`Tid.enc`, `syncOps`'s owner code). A condition variable's destruction, and
a wait with another mutex, read its wait queue without an access (`syncQueues`): a waiter there is
blocked, and the call UB (`FVM.SyncObjects.Cond.blocked`, `FVM.SyncObjects.Cond.clashCounter`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.SyncObjects

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
variable {w : Who}

variable {H : Type} [LShared H] (m : Module) (i : Nat) (t : Tid) (e : EnvFrame)
  (st : List CallFrame)

/-! ## Owner words -/

example : (ownerWord? i : MG H (BitVec 32)) = (do
    unless i + 2 < 2 ^ 32 do unsupported "a mutex taken by a thread whose id does not fit 32 bits"
    return ownerWord i) := rfl

example : ownerWord i = BitVec.ofNat 32 (i + 1) := rfl

example : destroyedWord = BitVec.allOnes 32 := rfl

/-! ## The steps -/

example (q : Ptr) : syncStep (H := H) m t e st (.lock q) = (do
    match ← syncMutexKind q with
    | .unchecked =>
      let w ← ownerWord? t.enc
      let (old, ok) ← syncCasRes 32 (← syncAcc e #[.ptr (.val q), syncI32 0, syncI32 w]
        (syncCasI (.int 32) .acquire .acquire))
      if ok then return .cont (.sync (.ownerCheck q .lock) e st)
      else if ok then syncRet m e st (syncI32 0)
      else if old == w then
        match ← syncMutexKind q with
        | .posixDefault => ub "pthread_mutex_lock: the calling thread holds the mutex already"
        | .normal | .unchecked =>
          return .block (.cond (fun h => syncWordAt 32 (LShared.shHeap h) q != some w.toNat)
            (.sync (.lock q) e st))
        | .errorcheck dl _ => syncRet m e st (syncI32 dl)
      else if old == destroyedWord then ub "pthread_mutex_lock: a destroyed mutex"
      else return .block (.cond (fun h => syncWordAt 32 (LShared.shHeap h) q != some old.toNat)
        (.sync (.lock q) e st))
    | _ =>
      let w ← ownerWord? t.enc
      let (old, ok) ← syncCasRes 32 (← syncAcc e #[.ptr (.val q), syncI32 0, syncI32 w]
        (syncCasI (.int 32) .acquire .acquire))
      if ok then syncRet m e st (syncI32 0)
      else if old == w then
        match ← syncMutexKind q with
        | .posixDefault => ub "pthread_mutex_lock: the calling thread holds the mutex already"
        | .normal | .unchecked =>
          return .block (.cond (fun h => syncWordAt 32 (LShared.shHeap h) q != some w.toNat)
            (.sync (.lock q) e st))
        | .errorcheck dl _ => syncRet m e st (syncI32 dl)
      else if old == destroyedWord then ub "pthread_mutex_lock: a destroyed mutex"
      else return .block (.cond (fun h => syncWordAt 32 (LShared.shHeap h) q != some old.toNat)
        (.sync (.lock q) e st))) := rfl

example (q : Ptr) : syncStep (H := H) m t e st (.mutexUsers q) = (do
    let n ← syncInt 32 (← syncAcc e #[.ptr (.val (mutexUsersPtr q)), syncI32 0]
      (syncRmwI .add (.int 32) .monotonic))
    if n != 0 then ub "pthread_mutex_destroy: a mutex that a condition wait uses"
    syncRet m e st (syncI32 0)) := rfl

example (c q : Ptr) : syncStep (H := H) m t e st (.condWait c q) = (do
    let n ← syncInt 32 (← syncAcc e #[.ptr (.val (condWaitersPtr c)), syncI32 1]
      (syncRmwI .add (.int 32) .monotonic))
    if n == destroyedWord then ub "pthread_cond_wait: a destroyed condition variable"
    return .cont (.sync (.condRead c q (n == 0)) e st)) := rfl

example (c q : Ptr) (first : Bool) : syncStep (H := H) m t e st (.condRead c q first) = (do
    let v ← syncInt 32 (← syncAcc e #[.ptr (.val c)] (syncLoadI (.int 32) .monotonic))
    if v == destroyedWord then ub "pthread_cond_wait: a destroyed condition variable"
    return .cont (.sync (.condBind c q v first) e st)) := rfl

example (c q : Ptr) (v : BitVec 32) (first : Bool) :
    syncStep (H := H) m t e st (.condBind c q v first) = (do
    let tag ← mutexTag q
    if first then
      let _ ← syncAcc e #[.ptr (.val (condMutexPtr c)), syncI64 tag]
        (syncStoreI (.int 64) (some ⟨.monotonic, .system⟩))
    else
      let b ← syncInt 64 (← syncAcc e #[.ptr (.val (condMutexPtr c))]
        (syncLoadI (.int 64) .monotonic))
      unless b == tag do
        match ← syncMutexKind q with
        | .unchecked =>
          unsupported "pthread_cond_wait: a condition variable bound to another \
            mutex, or not yet to this one, which checks no owner: a wait by a thread that does not \
            hold it may run before the first waiter records the name"
        | _ => return .cont (.sync (.condClash c v) e st)
    return .cont (.sync (.condMark c q v) e st)) := rfl

example (c q : Ptr) (v : BitVec 32) : syncStep (H := H) m t e st (.condMark c q v) = (do
    let _ ← syncAcc e #[.ptr (.val (condMarkPtr c)), syncI32 v]
      (syncStoreI (.int 32) (some ⟨.monotonic, .system⟩))
    return .cont (.sync (.condUse c q v) e st)) := rfl

example (c : Ptr) (v : BitVec 32) : syncStep (H := H) m t e st (.condClash c v) = (do
    let r ← syncInt 32 (← syncAcc e #[.ptr (.val (condMarkPtr c))]
      (syncLoadI (.int 32) .monotonic))
    return .cont (.sync (.condClashCounter c v r) e st)) := rfl

example (c : Ptr) (v r : BitVec 32) : syncStep (H := H) m t e st (.condClashCounter c v r) = (do
    let n ← syncInt 32 (← syncAcc e #[.ptr (.val c)] (syncLoadI (.int 32) .monotonic))
    if n == destroyedWord then ub "pthread_cond_wait: a destroyed condition variable"
    let queued := !((← (syncQueues (H := H) e []).get).waiters (condKey c)).isEmpty
    if queued || r == v || n == r then
      ub "pthread_cond_wait: another thread waits on the condition variable with another mutex"
    unsupported "pthread_cond_wait: another thread counted as waiting on the \
      condition variable with another mutex, which may have been unblocked") := rfl

example (c q : Ptr) (v : BitVec 32) : syncStep (H := H) m t e st (.condSpur c q v) = (do
    let _ ← syncAcc e #[.ptr (.val (condMarkPtr c)), syncI32 v, syncI32 1]
      (syncCasI (.int 32) .monotonic .monotonic)
    return .cont (.sync (.relock c q) e st)) := rfl

example (c q : Ptr) (v : BitVec 32) : syncStep (H := H) m t e st (.condUse c q v) = (do
    let _ ← syncAcc e #[.ptr (.val (mutexUsersPtr q)), syncI32 1]
      (syncRmwI .add (.int 32) .monotonic)
    match ← syncMutexKind q with
    | .unchecked => return .cont (.sync (.condClear c q v) e st)
    | _ => return .cont (.sync (.condUnlock c q v) e st)) := rfl

example (c q : Ptr) (v : BitVec 32) : syncStep (H := H) m t e st (.condUnlock c q v) = (do
    match ← syncMutexKind q with
    | .unchecked =>
      (do
        let old ← syncInt 32 (← syncAcc e #[.ptr (.val q), syncI32 0]
          (syncRmwI .xchg (.int 32) .release))
        if old == destroyedWord then ub "pthread_mutex_unlock: a destroyed mutex")
    | _ =>
      (do
        let w ← ownerWord? t.enc
        let old ← syncInt 32 (← syncAcc e #[.ptr (.val q), syncI32 0]
          (syncRmwI .xchg (.int 32) .release))
        unless old == w do ub "pthread_mutex_unlock: the calling thread does not hold the mutex")
    if spuriousOf (← chooseInt) then return .cont (.sync (.condSpur c q v) e st)
    let qs ← (syncQueues (H := H) e [condKey c]).get
    (syncQueues (H := H) e [condKey c]).set (qs.enq (condKey c) t false)
    return .block (.cond (fun h => decide (t ∈ (LShared.shHeap h).queues.state.woken) || false ||
      false) (.sync (.condWake c q) e st))) := rfl

example (c q : Ptr) : syncStep (H := H) m t e st (.condWake c q) =
    FVM.SyncObjects.WaitQueue.resume (syncQueues e [condKey c]) FVM.SyncObjects.Cond.queueRules t c false
      (.sync (.condWake c q) e st) fun _ =>
        FVM.SyncObjects.Mutex.lockByKind (syncOps e) t q
          (fun _ => pure (.cont (.sync (.condUnuse c q) e st))) (.sync (.relock c q) e st)
          (.sync (.ownerCheck q (.retake c)) e st) := rfl

example (c q : Ptr) : syncStep (H := H) m t e st (.relock c q) = (do
    match ← syncMutexKind q with
    | .unchecked =>
      let w ← ownerWord? t.enc
      let (old, ok) ← syncCasRes 32 (← syncAcc e #[.ptr (.val q), syncI32 0, syncI32 w]
        (syncCasI (.int 32) .acquire .acquire))
      if ok then return .cont (.sync (.ownerCheck q (.retake c)) e st)
      else if ok then pure (.cont (.sync (.condUnuse c q) e st))
      else if old == w then
        match ← syncMutexKind q with
        | .posixDefault => ub "pthread_mutex_lock: the calling thread holds the mutex already"
        | .normal | .unchecked =>
          return .block (.cond (fun h => syncWordAt 32 (LShared.shHeap h) q != some w.toNat)
            (.sync (.relock c q) e st))
        | .errorcheck _ _ => pure (.cont (.sync (.condUnuse c q) e st))
      else if old == destroyedWord then ub "pthread_mutex_lock: a destroyed mutex"
      else return .block (.cond (fun h => syncWordAt 32 (LShared.shHeap h) q != some old.toNat)
        (.sync (.relock c q) e st))
    | _ =>
      let w ← ownerWord? t.enc
      let (old, ok) ← syncCasRes 32 (← syncAcc e #[.ptr (.val q), syncI32 0, syncI32 w]
        (syncCasI (.int 32) .acquire .acquire))
      if ok then pure (.cont (.sync (.condUnuse c q) e st))
      else if old == w then
        match ← syncMutexKind q with
        | .posixDefault => ub "pthread_mutex_lock: the calling thread holds the mutex already"
        | .normal | .unchecked =>
          return .block (.cond (fun h => syncWordAt 32 (LShared.shHeap h) q != some w.toNat)
            (.sync (.relock c q) e st))
        | .errorcheck _ _ => pure (.cont (.sync (.condUnuse c q) e st))
      else if old == destroyedWord then ub "pthread_mutex_lock: a destroyed mutex"
      else return .block (.cond (fun h => syncWordAt 32 (LShared.shHeap h) q != some old.toNat)
        (.sync (.relock c q) e st))) := rfl

example (c q : Ptr) : syncStep (H := H) m t e st (.condUnuse c q) = (do
    let n ← syncInt 32 (← syncAcc e #[.ptr (.val (mutexUsersPtr q)), syncI32 1]
      (syncRmwI .sub (.int 32) .monotonic))
    if n == 0 then ub "pthread_cond_wait: the mutex was initialised during the wait"
    return .cont (.sync (.condLeave c) e st)) := rfl

example (c : Ptr) : syncStep (H := H) m t e st (.condLeave c) = (do
    let n ← syncInt 32 (← syncAcc e #[.ptr (.val (condWaitersPtr c)), syncI32 1]
      (syncRmwI .sub (.int 32) .monotonic))
    if n == 0 then ub "pthread_cond_wait: the condition variable was initialised during the wait"
    if n == destroyedWord then
      unsupported "pthread_cond_wait: the condition variable was destroyed while \
        this waiter, woken, was counted"
    syncRet m e st (syncI32 0)) := rfl

example (c : Ptr) : syncStep (H := H) m t e st (.condInitRecord c) = (do
    let _ ← syncAcc e #[.ptr (.val (condMarkPtr c)), syncI32 1] (syncStoreI (.int 32) none)
    syncRet m e st (syncI32 0)) := rfl

example (c : Ptr) : syncStep (H := H) m t e st (.condCounter c) = (do
    let old ← syncInt 32 (← syncAcc e #[.ptr (.val c), syncI32 destroyedWord]
      (syncRmwI .xchg (.int 32) .monotonic))
    if old == destroyedWord then ub "pthread_cond_destroy: destroyed already"
    syncRet m e st (syncI32 0)) := rfl

example (c : Ptr) : syncStep (H := H) m t e st (.condBusy c) = (do
    let old ← syncInt 32 (← syncAcc e #[.ptr (.val c), syncI32 destroyedWord]
      (syncRmwI .xchg (.int 32) .monotonic))
    if old == destroyedWord then ub "pthread_cond_destroy: destroyed already"
    return .cont (.sync (.condBlocked c old) e st)) := rfl

example (c : Ptr) (old : BitVec 32) : syncStep (H := H) m t e st (.condBlocked c old) = (do
    let r ← syncInt 32 (← syncAcc e #[.ptr (.val (condMarkPtr c))]
      (syncLoadI (.int 32) .monotonic))
    let queued := !((← (syncQueues (H := H) e []).get).waiters (condKey c)).isEmpty
    if queued || r == old then ub "pthread_cond_destroy: threads wait on the condition variable"
    unsupported "pthread_cond_destroy: threads counted as waiting, which may have been unblocked")
    := rfl

example (g : Ptr) : syncStep (H := H) m t e st (.guardCheck g) = (do
    let d ← syncInt 8 (← syncAcc e #[.ptr (.val g)] (syncLoadI (.int 8) .acquire))
    if d != 0 then syncRet m e st (syncI32 0)
    else return .cont (.sync (.guardClaim g) e st)) := rfl

example (g : Ptr) : syncStep (H := H) m t e st (.guardClaim g) = (do
    let w ← ownerWord? t.enc
    let (old, ok) ← syncCasRes 32 (← syncAcc e #[.ptr (.val (guardOwnerPtr g)), syncI32 0,
      syncI32 w] (syncCasI (.int 32) .acquire .acquire))
    if ok then syncRet m e st (syncI32 1)
    else if old == w then
      ub "__cxa_guard_acquire: a recursive initialisation (the calling thread initialises it already)"
    else return .block (.cond (fun h => syncWordAt 8 (LShared.shHeap h) g != some 0 ||
        syncWordAt 32 (LShared.shHeap h) (guardOwnerPtr g) != some old.toNat)
      (.sync (.guardCheck g) e st))) := rfl

/-! ## The calls

Each call decodes its objects (`syncObj`: a poison one `unsupported`), is noted in the heap's
registry of initialised objects (`syncNoted`; not the guards), runs its first step, and raises its
`unsupported` answers last (`syncLate`): the registry's UB, then the step's, then the call's
`unsupported` answers. -/

example {α : Type} (f : ThreadFn) (args : List Val) (attr : Option Val) (x : MG H α) :
    syncLate m f e args attr x = (do
    let r ← x
    syncPending m f e args
    (match attr with
      | some a => syncNoAttr f.name a
      | none => pure ())
    return r) := rfl

example {α : Type} (f : ThreadFn) (n : FVM.SyncObjects.Note) (k : FVM.SyncObjects.ObjKind) (q : Ptr)
    (x : MG H α) : syncNoted e f n k q x = (do
    let seen ← syncNote f.name n k q
    let r ← x
    match seen, syncZeroReading with
    | some (.unknown why), _ => unsupported why
    | some .zero, some why => unsupported why
    | _, _ => pure r) := rfl

example (p attr : Val) : syncCall (H := H) m t .mutexInit [p, attr] e st = (do
    let some q ← syncObj (ThreadFn.name .mutexInit) p
      | unsupported (syncPoisonWhy .mutexInit)
    syncLate m .mutexInit e [p, attr] (some attr) <| syncNoted e .mutexInit .init .mutex q do
      let _ ← syncAcc e #[.ptr (.val q), syncI64 0] (syncStoreI (.int 64) none)
      match ← syncMutexKind q with
      | .unchecked => return .cont (.sync (.mutexFields q) e st)
      | _ => syncRet m e st (syncI32 0)) := rfl

example (p attr : Val) : syncCall (H := H) m t .condInit [p, attr] e st = (do
    let some q ← syncObj (ThreadFn.name .condInit) p
      | unsupported (syncPoisonWhy .condInit)
    syncLate m .condInit e [p, attr] (some attr) <| syncNoted e .condInit .init .cond q do
      let _ ← syncAcc e #[.ptr (.val q), syncI64 0] (syncStoreI (.int 64) none)
      return .cont (.sync (.condInitRecord q) e st)) := rfl

example (p : Val) : syncCall (H := H) m t .mutexDestroy [p] e st = (do
    let some q ← syncObj (ThreadFn.name .mutexDestroy) p
      | unsupported (syncPoisonWhy .mutexDestroy)
    syncLate m .mutexDestroy e [p] none <| syncNoted e .mutexDestroy .destroy .mutex q do
      if ← syncChecksNoOwner q then
        let n ← syncInt 32 (← syncAcc e #[.ptr (.val (mutexHoldersPtr q))]
          (syncLoadI (.int 32) .monotonic))
        if n == 0 then return .cont (.sync (.mutexMark q) e st)
        else syncRet m e st (syncI32 ebusy)
      else
        let old ← syncInt 32 (← syncAcc e #[.ptr (.val q), syncI32 destroyedWord]
          (syncRmwI .xchg (.int 32) .monotonic))
        if old == destroyedWord then ub s!"{ThreadFn.name .mutexDestroy}: destroyed already"
        if old != 0 then ub "pthread_mutex_destroy: a locked mutex"
        return .cont (.sync (.mutexUsers q) e st)) := rfl

example (p : Val) : syncCall (H := H) m t .condDestroy [p] e st = (do
    let some c ← syncObj (ThreadFn.name .condDestroy) p
      | unsupported (syncPoisonWhy .condDestroy)
    syncLate m .condDestroy e [p] none <| syncNoted e .condDestroy .destroy .cond c do
      let n ← syncInt 32 (← syncAcc e #[.ptr (.val (condWaitersPtr c)), syncI32 destroyedWord]
        (syncRmwI .xchg (.int 32) .monotonic))
      if n == destroyedWord then ub s!"{ThreadFn.name .condDestroy}: destroyed already"
      if n != 0 then return .cont (.sync (.condBusy c) e st)
      return .cont (.sync (.condCounter c) e st)) := rfl

example (p : Val) : syncCall (H := H) m t .mutexLock [p] e st = (do
    let some q ← syncObj (ThreadFn.name .mutexLock) p
      | unsupported (syncPoisonWhy .mutexLock)
    syncLate m .mutexLock e [p] none <| syncNoted e .mutexLock .use .mutex q <|
      syncStep m t e st (.lock q)) := rfl

example (p : Val) : syncCall (H := H) m t .mutexTrylock [p] e st = (do
    let some q ← syncObj (ThreadFn.name .mutexTrylock) p
      | unsupported (syncPoisonWhy .mutexTrylock)
    syncLate m .mutexTrylock e [p] none <| syncNoted e .mutexTrylock .use .mutex q do
      let w ← ownerWord? t.enc
      let (old, ok) ← syncCasRes 32 (← syncAcc e #[.ptr (.val q), syncI32 0, syncI32 w]
        (syncCasI (.int 32) .acquire .monotonic))
      if ok then
        match ← syncMutexKind q with
        | .unchecked => return .cont (.sync (.holdersRead q .trylock) e st)
        | _ => syncRet m e st (syncI32 0)
      else if old == destroyedWord then ub "pthread_mutex_trylock: a destroyed mutex"
      else syncRet m e st (syncI32 ebusy)) := rfl

example (p : Val) : syncCall (H := H) m t .mutexUnlock [p] e st = (do
    let some q ← syncObj (ThreadFn.name .mutexUnlock) p
      | unsupported (syncPoisonWhy .mutexUnlock)
    syncLate m .mutexUnlock e [p] none <| syncNoted e .mutexUnlock .use .mutex q do
      match ← syncMutexKind q with
      | .posixDefault | .normal =>
        (do
          let w ← ownerWord? t.enc
          let old ← syncInt 32 (← syncAcc e #[.ptr (.val q), syncI32 0]
            (syncRmwI .xchg (.int 32) .release))
          unless old == w do ub "pthread_mutex_unlock: the calling thread does not hold the mutex")
        syncRet m e st (syncI32 0)
      | .errorcheck _ ep =>
        let w ← ownerWord? t.enc
        let (old, ok) ← syncCasRes 32 (← syncAcc e #[.ptr (.val q), syncI32 w, syncI32 0]
          (syncCasI (.int 32) .release .monotonic))
        if ok then syncRet m e st (syncI32 0)
        else if old == destroyedWord then ub "pthread_mutex_unlock: a destroyed mutex"
        else syncRet m e st (syncI32 ep)
      | .unchecked =>
        let n ← syncInt 32 (← syncAcc e #[.ptr (.val (mutexHoldersPtr q))]
          (syncLoadI (.int 32) .monotonic))
        return .cont (.sync (.holdersWrite q (n - 1) .unlock) e st)) := rfl

example (c p : Val) : syncCall (H := H) m t .condWait [c, p] e st = (do
    let qc ← syncObj (ThreadFn.name .condWait) c
    let q ← syncObj (ThreadFn.name .condWait) p
    match qc, q with
    | some qc, some q =>
      syncLate m .condWait e [c, p] none <| syncNoted e .condWait .use .cond qc <|
        syncNoted e .condWait .use .mutex q do
          match ← syncMutexKind q with
          | .posixDefault | .normal | .unchecked =>
            let n ← syncInt 32 (← syncAcc e #[.ptr (.val (condWaitersPtr qc)), syncI32 1]
              (syncRmwI .add (.int 32) .monotonic))
            if n == destroyedWord then ub "pthread_cond_wait: a destroyed condition variable"
            return .cont (.sync (.condRead qc q (n == 0)) e st)
          | .errorcheck _ ep =>
            let w ← ownerWord? t.enc
            let old ← syncInt 32 (← syncAcc e #[.ptr (.val q)] (syncLoadI (.int 32) .monotonic))
            if old == w then return .cont (.sync (.condWait qc q) e st)
            else if old == destroyedWord then ub "pthread_cond_wait: a destroyed mutex"
            else syncRet m e st (syncI32 ep)
    | some qc, none => syncNoted e .condWait .use .cond qc (unsupported (syncPoisonWhy .condWait))
    | none, some q => syncNoted e .condWait .use .mutex q (unsupported (syncPoisonWhy .condWait))
    | none, none => unsupported (syncPoisonWhy .condWait)) := rfl

example (c : Val) (f : ThreadFn) (n? : Option Nat)
    (hf : f = .condSignal ∧ n? = some 1 ∨ f = .condBroadcast ∧ n? = none) :
    syncCall (H := H) m t f [c] e st = (do
    let some qc ← syncObj f.name c | unsupported (syncPoisonWhy f)
    syncLate m f e [c] none <| syncNoted e f .use .cond qc do
      let old ← syncInt 32 (← syncAcc e #[.ptr (.val qc), syncI32 2]
        (syncRmwI .add (.int 32) .release))
      if old == destroyedWord then ub s!"{f.name}: a destroyed condition variable"
      if old.toNat + 2 ≥ 2 ^ 32 then
        unsupported s!"{f.name}: the condition variable's counter wraps"
      let _ ← FVM.SyncObjects.WaitQueue.notify (syncQueues e [condKey qc]) FVM.SyncObjects.Cond.queueRules
        qc n?
      syncRet m e st (syncI32 0)) := by
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

example (g : Val) : syncCall (H := H) m t .guardAcquire [g] e st = (do
    let some q ← syncObj (ThreadFn.name .guardAcquire) g
      | unsupported (syncPoisonWhy .guardAcquire)
    syncLate m .guardAcquire e [g] none <| syncStep m t e st (.guardCheck q)) := rfl

example (g : Val) : syncCall (H := H) m t .guardRelease [g] e st = (do
    let some q ← syncObj (ThreadFn.name .guardRelease) g
      | unsupported (syncPoisonWhy .guardRelease)
    syncLate m .guardRelease e [g] none do
      let _ ← syncAcc e #[.ptr (.val q), syncI8 1] (syncStoreI (.int 8) (some ⟨.release, .system⟩))
      syncRet m e st .unit) := rfl

example (g : Val) : syncCall (H := H) m t .guardAbort [g] e st = (do
    let some q ← syncObj (ThreadFn.name .guardAbort) g
      | unsupported (syncPoisonWhy .guardAbort)
    syncLate m .guardAbort e [g] none do
      let _ ← syncAcc e #[.ptr (.val (guardOwnerPtr q)), syncI32 0]
        (syncStoreI (.int 32) (some ⟨.release, .system⟩))
      syncRet m e st .unit) := rfl

end LLVM2Lean.Tests.IR.Concurrency.SyncObjects
