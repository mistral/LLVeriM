import FVM.Tests.Memory.Binding.CohRC11.Basic

/-! Part of `FVM.Tests.Memory.Binding.CohRC11`: `GRmwL`, `GSBf0`, `GSBf1`. -/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_cons_of_check)

namespace FVM.Tests.Memory.Binding.CohRC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd FVM.Tests.Memory.WeakModels.Extension.JointUpd

/-! ### `GRmwL`: plain racing reads, a positive test

**Claim**: each plain load racing with the other thread's plain store, coherence-only accepts the
cyclic choice and RC11 rejects it; the choice where each load reads its thread's release store is
acyclic and RC11 accepts it (a logged graph with no `po ∪ rf` cycle whose racing reads are all plain
reads, with no sequentially consistent fence before them, has an acyclic accepted revaluation:
`Graph.RaceValOk.acyclicReval_of_plainRaces`, `FVM.Libraries.Memory.Binding.PlainRaces`). -/

abbrev GRmwL : FVM.Tests.Concurrency.Model.Gr := mkG
  [[.wr .rel 0 5, .rd .na 0 3, .wr .na 1 4], [.wr .rel 1 6, .rd .na 1 4, .wr .na 0 3]]
  [(⟨0, 1⟩, ⟨1, 2⟩), (⟨1, 1⟩, ⟨0, 2⟩)] [(⟨0, 0⟩, ⟨1, 2⟩), (⟨1, 0⟩, ⟨0, 2⟩)]
abbrev GRmwL0 : FVM.Tests.Concurrency.Model.Gr := mkG
  [[.wr .rel 0 5, .rd .na 0 5, .wr .na 1 4], [.wr .rel 1 6, .rd .na 1 6, .wr .na 0 3]]
  [(⟨0, 1⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨1, 0⟩)] [(⟨0, 0⟩, ⟨1, 2⟩), (⟨1, 0⟩, ⟨0, 2⟩)]

example : cohJ.cons .anyValue GRmwL := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcJ.cons .anyValue GRmwL :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : rcJ.cons .anyValue GRmwL0 := cons_of_check (by decide +kernel) (by decide +kernel)
example : cohJ.cons .anyValue GRmwL0 := cons_of_check (by decide +kernel) (by decide +kernel)

/-! ### `GSBf0`, `GSBf1`: a `seq_cst` fence before each racing read

**Claim**: store buffering with `seq_cst` fences and plain accesses; both loads race. The simple
choice (both sourceless) is rejected (`psc` cycle through the fences); the choice where one load
reads the other thread's store is acyclic and accepted, by RC11 and coherence-only. -/

abbrev GSBf0 : FVM.Tests.Concurrency.Model.Gr := mkG
  [[.wr .na 0 1, .fence .sc, .rd .na 1 0], [.wr .na 1 1, .fence .sc, .rd .na 0 0]] [] []
abbrev GSBf1 : FVM.Tests.Concurrency.Model.Gr := mkG
  [[.wr .na 0 1, .fence .sc, .rd .na 1 1], [.wr .na 1 1, .fence .sc, .rd .na 0 0]]
  [(⟨0, 2⟩, ⟨1, 0⟩)] []

example : ¬ cohJ.cons .anyValue GSBf0 :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : ¬ rcJ.cons .anyValue GSBf0 :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : rcJ.cons .anyValue GSBf1 := cons_of_check (by decide +kernel) (by decide +kernel)
example : cohJ.cons .anyValue GSBf1 := cons_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.CohRC11
