import FVM.Tests.TestKit.LightInit.Heavy

/-! Tests of `FVM.Libraries.TestKit.LightInit`: the lint reports exactly the heavy definitions of the
fixture `FVM.Tests.TestKit.LightInit.Heavy`, and passes on a module without one. -/

namespace FVM.Tests.TestKit.LightInit

open FVM.TestKit

/--
error: definitions without arguments that compute when an executable starts:
  FVM.Tests.TestKit.LightInit.Heavy.heavyRun (module FVM.Tests.TestKit.LightInit.Heavy)
  FVM.Tests.TestKit.LightInit.Heavy.startsLifted (module FVM.Tests.TestKit.LightInit.Heavy)
  FVM.Tests.TestKit.LightInit.Heavy.viaThunk (module FVM.Tests.TestKit.LightInit.Heavy)
give each an argument, or mark it @[light_init] if it is cheap
-/
#guard_msgs in
#check_light_init FVM.Tests.TestKit.LightInit.Heavy

-- The library's own modules hold none.
#check_light_init FVM.Libraries.TestKit

end FVM.Tests.TestKit.LightInit
