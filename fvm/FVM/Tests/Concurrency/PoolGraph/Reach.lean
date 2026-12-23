import FVM.Libraries.Concurrency.PoolGraph.Reach
import FVM.Tests.Concurrency.Graph.Construct

/-!
# Tests of `FVM.Libraries.Concurrency.PoolGraph.Reach`

A log of the spawn-and-join litmus graph (`FVM.Tests.Concurrency.Graph.Construct`, the fresh
read, thread `3` empty) that lists thread `2`'s join and its read of `x = 1` before thread `1`
spawns `3` and writes `x := 1`: SC (`FVM.Tests.Concurrency.Graph.sc`) is consistent on its graph,
so the log is in the log image of SC, and by `logCons_prefixReachable` it has a re-interleaving
every prefix of which is.
-/

namespace FVM.Tests.Concurrency.PoolGraph.Reach

open FVM.Concurrency Graph FVM.Tests.Concurrency.Graph
  FVM.Tests.Concurrency.Graph.Construct

/-- The log: thread `2` runs before thread `1`. -/
def logJ : List (Nat × Lbl) :=
  [(0, .wr () 0 0), (0, .wr () 1 0), (0, .spawn 1), (2, .join 3), (2, .rd () 0 1),
    (1, .spawn 2), (1, .wr () 0 1), (1, .spawn 3)]

theorem fits : Fits (fun p : Nat × Lbl => some p.2) Prod.fst logJ (freshJ []) := by
  intro t
  match t with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | t + 4 =>
    rw [(sig_nil_iff _ _ _ _).2 fun x hx hxt => ?_]
    · show (thrJ [] 1)[t + 4]?.getD [] = []
      simp [thrJ]
    · have : x.1 < 4 := by
        simp only [logJ, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h | h | h | h | h | h <;> subst h <;> decide
      omega

theorem fresh_wf : (freshJ []).Wf :=
  (check_sound (by decide : check (thrJ [] 1) [(⟨2, 1⟩, ⟨1, 1⟩)] coJ)).1

theorem fresh_sc : sc.cons (freshJ []) :=
  sc_of_checks (base := [0, 3, 6, 9]) (by decide) (by decide)

/-- **The log has a re-interleaving every prefix of which a consistent graph fits.** -/
example : ∃ L', SameThreads Prod.fst logJ L' ∧
    ∀ n, LogCons (fun p : Nat × Lbl => some p.2) Prod.fst sc (L'.take n) :=
  logCons_prefixReachable sc _ _ logJ ⟨_, fits, fresh_wf, fresh_sc⟩

end FVM.Tests.Concurrency.PoolGraph.Reach
