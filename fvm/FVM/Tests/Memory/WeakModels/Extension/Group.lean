import FVM.Tests.Concurrency.Model.Extension.Group
import FVM.Libraries.Memory.WeakModels.Extension.Group

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Extension.Group`

On the `Concurrency.Model` tests' groups (`FVM.Tests.Concurrency.Model.Extension.Group`): the read
group `rgrp` extends `GA` under RC11 with no tearing (`ExtList.snocs_pre_noTear_rc11`), and so does
an update group over two locations (`ugrp`, group `4`, acquire-release); the read access `rw2`
extends `GW` under RC11 without tearing among joint sources (`ExtList.snocs_pre_noTearJ_rc11`).
RC11 with no tearing in coherence is truncation-exact (`TruncExact.withNoTearC`).
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels.Extension.Group

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.NoTear
open FVM.Tests.Concurrency.Model.Extension.Group

/-- RC11 with initial values `0`, the release sequence `rs11`, and no tearing. -/
abbrev rcT : SplitModel GM Nat Nat Empty :=
  (RC11.splitInit (fun _ => 0) RC11.rs11).withNoTear grp gpos

theorem GA_pre11 : rcT.pre GA :=
  ⟨RC11.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel)), GA_noTear⟩

/-- **The read group extends `GA` under RC11 with no tearing.** -/
example : rcT.pre (GA.snocs 1 rgrp) :=
  (rgrp_ext.snocs_pre_noTear_rc11 (a := (3, 1, 0)) (h := (1, 0, 0)) RC11.rs11_loops GA_wf
    GA_pre11 GA_live (srcReads_of_next (by decide) _) (hes_of (by decide))
    (hsrc_of (by decide))).2

/-! ## An update group -/

/-- thread `1` updates `x` and `y` from `1` to `5`, acquire-release, as the group `4`, from the
group `1` -/
def ugrp : List (GL × Option Eid) :=
  [(.upd (.ar, 4, 0) 0 1 5, some ⟨0, 0⟩), (.upd (.ar, 4, 1) 1 1 5, some ⟨0, 1⟩)]

theorem ugrp_ext : ExtList (fun _ => 0) 1 GA ugrp :=
  ExtList.of_distinct (by decide) fun e he => by
    simp only [ugrp, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨0, ExtOk.update (GA_src 0 (by decide))⟩
    · exact ⟨1, ExtOk.update (GA_src 1 (by decide))⟩

/-- **The update group extends `GA` under RC11 with no tearing.** -/
example : (GA.snocs 1 ugrp).Wf ∧ rcT.pre (GA.snocs 1 ugrp) :=
  ugrp_ext.snocs_pre_noTear_rc11 (a := (4, 1, 0)) (h := (1, 0, 0)) RC11.rs11_loops GA_wf GA_pre11
    GA_live (srcReads_of_next (by decide) _) (hes_of (by decide)) (hsrc_of (by decide))

theorem GW_pre11 :
    ((RC11.splitInit (fun _ => 0) RC11.rs11 : SplitModel GM Nat Nat Empty).withNoTearJ grp
      gpos).pre GW :=
  ⟨RC11.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel)),
    noTearJ_of_events (by decide)⟩

/-- **The read access extends `GW` under RC11 without tearing among joint sources.** -/
example : ((RC11.splitInit (fun _ => 0) RC11.rs11 : SplitModel GM Nat Nat Empty).withNoTearJ
    grp gpos).pre (GW.snocs 2 rw2) :=
  (rw2_ext.snocs_pre_noTearJ_rc11 (a := (3, 2, 0)) (h := (2, 1, 0)) RC11.rs11_loops GW_wf GW_pre11
    GW_live (accReads_of_next (by decide) _) (hes_of (by decide)) (hsrc_of' (by decide))).2

/-- **RC11 with no tearing in coherence is truncation-exact.** -/
example : ((RC11.split .anyValue RC11.rs11 : SplitModel GM Nat Nat Empty).withNoTearC grp
    gpos).TruncExact :=
  (RC11.truncExact .anyValue RC11.rs11).withNoTearC

end FVM.Tests.Memory.WeakModels.Extension.Group
