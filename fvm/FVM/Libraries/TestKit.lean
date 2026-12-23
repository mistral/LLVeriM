import FVM.Libraries.TestKit.Case
import FVM.Libraries.TestKit.Driver
import FVM.Libraries.TestKit.GuardCase
import FVM.Libraries.TestKit.LightInit

/-!
# The test kit

Provisional: the kit may change in any release, without a deprecated alias.

A compiled test runner for a package's heavy checks: the checks that the build's interpreter would
run for minutes, run instead by an executable, compiled code, in seconds (docs: test kit,
"Why a compiled runner").

- `FVM.Libraries.TestKit.Case`: a case, the place of a check in its source file and a Boolean
  computed when called.
- `FVM.Libraries.TestKit.Driver`: the driver that a runner's `main` calls: it runs the cases, times
  each, and exits 1 if one fails.
- `FVM.Libraries.TestKit.GuardCase`: `#guard_case`, a `#guard` that the build elaborates and does
  not run, and `guard_cases%`, the cases of the modules a runner imports.
- `FVM.Libraries.TestKit.LightInit`: `#check_light_init`, the lint that the modules a runner
  imports hold no definition without arguments whose initialisation computes.
-/
