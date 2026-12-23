import FVM.Libraries.Concurrency.Model.Scope
import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Scope`

Scoped modes over the tests' memory orders (`SM`, `Scoped Mo`), with places `[cluster, block]` and
scope levels `0` (the device), `1` (a cluster) and `2` (a block).

* **Apartness by scope and by proxy**: two accesses in different blocks of one cluster are apart
  at block scope, not at cluster scope; in different clusters, apart at cluster scope, not at device
  scope; at one place, in scope at every level; through different proxies, apart at every level.
  An access at block scope and one at device scope, from different blocks, are apart: the device
  scope includes the other's place, but the block scope does not.
* **Message passing across blocks** (`mpThr`): after the initial writes, thread `1` writes data,
  then a flag with release; thread `2`, in another block of the same cluster, reads the flag with
  acquire, then the old data. Under a toy model that synchronises through `rfS` (`mpCat`) the
  outcome is forbidden at device and cluster scope, and allowed at block scope, where the flag's
  write and read are apart.
* **A proxy fence** (`bridgeThr`): one thread writes through the generic proxy `0`, runs a fence,
  and reads the location through proxy `1`. Under a toy model that orders accesses through
  different proxies only along a bridging fence (`bridgeCat`), reading the old value is forbidden
  when the fence bridges `0` to `1`, and allowed when it bridges other proxies.
* The places of the message-passing graph's modes are those of the geometry `fun t => [0, t]`, so
  both readings of scope agree there (`RE.den_inScope_of_placesAgree`), and `Scoped.scopedApart`
  applies at `Mo`.
-/

open FVM.Concurrency.Check (holds_of_check not_holds_of_check verdict Allowed allowed_of_verdict not_allowed_of_verdict)

namespace FVM.Tests.Concurrency.Model.Scope

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

abbrev SM := Scoped Mo
abbrev SL := Lab SM Nat Nat Empty

/-- the device scope: every place -/
abbrev device : Nat := 0
/-- the cluster scope: the places of one cluster -/
abbrev cluster : Nat := 1
/-- the block scope: the places of one block -/
abbrev block : Nat := 2

/-- the mode of order `o` at scope `s`, issued from place `pl`, through proxy `px` -/
def sm (o : Mo) (s : Nat) (pl : Place) (px : Nat := 0) : SM := ⟨o, s, pl, px⟩

/-! ## Places, scopes and apartness -/

#guard Place.includes cluster [0, 0] [0, 1] && !Place.includes block [0, 0] [0, 1]
#guard Place.includes device [0, 0] [1, 1] && !Place.includes cluster [0, 0] [1, 0]
#guard Place.includes 5 [0, 1] [0, 1] && !Place.includes 5 [0, 1] [0, 2]

-- Different blocks of one cluster: apart at block scope, not at cluster scope.
#guard ModeClass.apart (sm .rlx block [0, 0]) (sm .rlx block [0, 1])
#guard !ModeClass.apart (sm .rlx cluster [0, 0]) (sm .rlx cluster [0, 1])

-- Different clusters: apart at cluster scope, not at device scope.
#guard ModeClass.apart (sm .rlx cluster [0, 0]) (sm .rlx cluster [1, 0])
#guard !ModeClass.apart (sm .rlx device [0, 0]) (sm .rlx device [1, 0])

-- One place: in scope, and not apart, at every level.
#guard (List.range 4).all fun s =>
  ModeClass.inScope (sm .rel s [1, 1]) (sm .acq s [1, 1]) &&
    !ModeClass.apart (sm .rel s [1, 1]) (sm .acq s [1, 1])

-- Different proxies: in scope, but apart, at every level.
#guard (List.range 4).all fun s =>
  ModeClass.inScope (sm .rlx s [0, 0]) (sm .rlx s [0, 0] 1) &&
    ModeClass.apart (sm .rlx s [0, 0]) (sm .rlx s [0, 0] 1)

-- Block scope against device scope, from different blocks: the device scope includes the other's
-- place, the block scope does not; the pair is apart, both ways.
#guard Place.includes device [0, 1] [0, 0] && !Place.includes block [0, 0] [0, 1]
#guard !ModeClass.inScope (sm .rlx block [0, 0]) (sm .rlx device [0, 1])
#guard ModeClass.apart (sm .rlx block [0, 0]) (sm .rlx device [0, 1]) &&
  ModeClass.apart (sm .rlx device [0, 1]) (sm .rlx block [0, 0])

-- The other classifiers are the base mode's; scope, place and proxy the record's.
#guard ModeClass.rel (sm .rel block [0, 0]) && ModeClass.atomic (sm .rlx block [0, 0]) &&
  !ModeClass.atomic (sm .na block [0, 0]) && ModeClass.orders (sm .sc device []) .write .read
#guard ModeClass.scope (sm .rlx block [0, 1] 3) == 2 &&
  ModeClass.place (sm .rlx block [0, 1] 3) == [0, 1] &&
  ModeClass.proxy (sm .rlx block [0, 1] 3) == 3

-- With the default classifiers (the tests' orders), every pair is in scope.
#guard ModeClass.inScope Mo.rlx Mo.sc && ModeClass.inScope Mo.na Mo.na

-- On labels: false without a mode; read off the modes' places, or off given places.
#guard (Lab.wr (sm .rel block [0, 0]) 1 1 : SL).inScope (.rd (sm .acq block [0, 0]) 1 1)
#guard !(Lab.wr (sm .rel block [0, 0]) 1 1 : SL).inScope (.rd (sm .acq block [0, 1]) 1 1)
#guard !(Lab.spawn 1 : SL).inScope (.rd (sm .acq device [0, 0]) 1 1)
#guard (Lab.wr (sm .rel block [0, 0]) 1 1 : SL).inScopeAt [0, 1] [0, 1]
  (.rd (sm .acq block [0, 0]) 1 1)

/-- **The law of scoped modes** holds at the tests' orders. -/
example : ModeClass.ScopedApart SM := Scoped.scopedApart

/-- Out of each other's scope, so apart, by the law. -/
example : ModeClass.apart (sm .rel block [0, 0]) (sm .acq block [0, 1]) = true :=
  Scoped.scopedApart _ _ (.inl (by decide))

/-- Through different proxies, so apart, by the law. -/
example : ModeClass.apart (sm .rel device [0, 0]) (sm .acq device [0, 0] 1) = true :=
  Scoped.scopedApart _ _ (.inr (by decide))

/-- The tests' orders are never apart, so a scoped pair is apart exactly when it does not act
together, definitionally; and apartness is symmetric. -/
example (m m' : SM) : ModeClass.apart m m' = !m.together m' := rfl
example (m m' : SM) : ModeClass.apart m m' = ModeClass.apart m' m :=
  Scoped.apart_comm (fun _ _ => rfl) m m'

/-- The law of symmetric apartness carries over from the tests' orders to their scoped modes. -/
example (m m' : SM) : ModeClass.apart m m' = ModeClass.apart m' m :=
  haveI : ModeClass.ApartSymm Mo := .of_noApart fun _ _ => rfl
  ModeClass.ApartSymm.apart_comm m m'

/-! ## Message passing across blocks -/

/-- Thread `0` (block `0` of cluster `0`) writes `x := 0` (`0`) and `y := 0` (`1`) and spawns
threads `1` and `2`. Thread `1` (block `1`) writes `x := 1`, then the flag `y := 1` with release;
thread `2` (block `2`) reads the flag with acquire, then `x = 0`. The accesses of threads `1` and
`2` have scope `s`. -/
def mpThr (s : Nat) : List (List SL) :=
  [[.wr (sm .na device [0, 0]) 0 0, .wr (sm .na device [0, 0]) 1 0, .spawn 1, .spawn 2],
   [.wr (sm .na s [0, 1]) 0 1, .wr (sm .rel s [0, 1]) 1 1],
   [.rd (sm .acq s [0, 2]) 1 1, .rd (sm .na s [0, 2]) 0 0]]

/-- release writes -/
def relW (l : SL) : Bool := l.isW && l.md ModeClass.rel
/-- acquire reads -/
def acqR (l : SL) : Bool := l.isR && l.md ModeClass.acq

/-- a toy happens-before: program order, and synchronising reads-from from a release write to an
acquire read -/
def mpHb : RE SM Nat Nat Empty := .plus (.union .po (.seq (.filt relW) (.seq .rfS (.filt acqR))))

/-- a toy model: no read reads a write that happens after it, or reads before a write that happens
before it -/
def mpCat : Cat SM Nat Nat Empty := ⟨[.irrefl (.seq mpHb (RE.opt RE.eco))], mpHb, []⟩

/-- **At cluster scope the old data cannot be read**: the flag's write and read are in each other's
scope, so reads-from synchronises. -/
theorem mp_cluster : ¬ Allowed .forbidden mpCat (mpThr cluster) [] :=
  not_allowed_of_verdict (by decide +kernel)

/-- **At block scope it can**: the two blocks differ, so the flag's write and read are apart and
reads-from does not synchronise. -/
theorem mp_block : Allowed .forbidden mpCat (mpThr block) [] :=
  allowed_of_verdict (by decide +kernel)

#guard verdict (mpThr device) .forbidden mpCat [] == some false

/-- the message-passing graph: the flag's read reads the flag's write, the data read reads the
initial write -/
abbrev mpG (s : Nat) : Graph SM Nat Nat Empty :=
  mkG (mpThr s) [(⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- the geometry: thread `t` is block `t` of cluster `0` -/
def geo (t : Nat) : Place := [0, t]

/-- every mode of a graph carries its thread's place under `geo`, checked on its events -/
def placesAgreeB {Md X V O : Type} [ModeClass Md] (G : Graph Md X V O) (geo : Nat → Place) :
    Bool :=
  G.events.all fun e => ((G.lab e).bind Lab.mode?).all fun m => ModeClass.place m == geo e.tid

theorem placesAgree_of_check {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O}
    {geo : Nat → Place} (h : placesAgreeB G geo = true) : G.PlacesAgree geo := by
  intro e l m hl hm
  have := List.all_eq_true.mp h e ((mem_events e).mpr (mem_of_lab hl))
  simpa [hl, hm] using this

theorem mpG_placesAgree (s : Nat) : (mpG s).PlacesAgree geo :=
  placesAgree_of_check rfl

/-- **Both readings of scope agree** on the message-passing graph, at every scope. -/
example (s : Nat) :
    (RE.inScope : RE SM Nat Nat Empty).den (mpG s) = (RE.inScopeOf geo).den (mpG s) :=
  RE.den_inScope_of_placesAgree (mpG_placesAgree s)

/-- Two events of one thread are in each other's scope, at block scope too. -/
example : (RE.inScope : RE SM Nat Nat Empty).den (mpG block) ⟨1, 0⟩ ⟨1, 1⟩ :=
  RE.inScope_of_tid_eq (mpG_placesAgree block) rfl rfl rfl rfl rfl

/-- At block scope no read is in its source write's scope (each read's block differs from its
write's); at cluster scope the flag's read is. -/
example : (Ax.empty (.inter .rf .inScope) : Ax SM Nat Nat Empty).holds (mpG block) :=
  holds_of_check (by decide +kernel) (by decide +kernel)
example : ¬ (Ax.empty (.inter .rf .inScope) : Ax SM Nat Nat Empty).holds (mpG cluster) :=
  not_holds_of_check (by decide +kernel) (by decide +kernel)

/-! ## A proxy fence -/

/-- the tests' memory orders, with the pair of proxies that a fence bridges, if any -/
structure FM where
  order : Mo
  bridge : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

instance : ModeClass FM where
  atomic m := ModeClass.atomic m.order
  rel m := ModeClass.rel m.order
  acq m := ModeClass.acq m.order
  sc m := ModeClass.sc m.order
  bridges m p p' := m.bridge == some (p, p')

abbrev BL := Lab (Scoped FM) Nat Nat Empty

/-- One thread: a write of `x := 1` through the generic proxy `0`, a fence bridging `bridge`, and a
read of `x = v` through proxy `1`. -/
def bridgeThr (bridge : Nat × Nat) (v : Nat) : List (List BL) :=
  [[.wr ⟨⟨.rlx, none⟩, device, [], 0⟩ 0 1, .fence ⟨⟨.rlx, some bridge⟩, device, [], 0⟩,
    .rd ⟨⟨.rlx, none⟩, device, [], 1⟩ 0 v]]

/-- the order of accesses through proxy `0` before accesses through proxy `1`, along program
order and a fence bridging them -/
def bridged : RE (Scoped FM) Nat Nat Empty := RE.bridgedBy RE.po 0 1

/-- a toy model: no read reads a write bridged after it, or reads before a write bridged before
it -/
def bridgeCat : Cat (Scoped FM) Nat Nat Empty :=
  ⟨[.irrefl (.seq bridged (RE.opt RE.eco))], bridged, []⟩

-- The scoped mode takes the bridges from its base mode.
#guard ModeClass.bridges (⟨⟨.rlx, some (0, 1)⟩, device, [], 0⟩ : Scoped FM) 0 1 &&
  !ModeClass.bridges (⟨⟨.rlx, some (0, 1)⟩, device, [], 0⟩ : Scoped FM) 1 0

-- And which accesses are untorn.
#guard ModeClass.untorn (sm .rlx block [0, 0]) && !ModeClass.untorn (sm .na block [0, 0])

/-- **A fence bridging the generic proxy to proxy `1` orders the write before the read**: the read
cannot read the old value. -/
theorem bridge_stale : ¬ Allowed .anyValue bridgeCat (bridgeThr (0, 1) 0) [] :=
  not_allowed_of_verdict (by decide +kernel)

/-- The read of the new value is allowed. -/
theorem bridge_fresh : Allowed .anyValue bridgeCat (bridgeThr (0, 1) 1) [] :=
  allowed_of_verdict (by decide +kernel)

/-- **A fence bridging other proxies orders nothing here**: the old value can be read. -/
theorem other_stale : Allowed .anyValue bridgeCat (bridgeThr (1, 0) 0) [] :=
  allowed_of_verdict (by decide +kernel)

#guard verdict (bridgeThr (0, 2) 0) .anyValue bridgeCat [] == some true

end FVM.Tests.Concurrency.Model.Scope
