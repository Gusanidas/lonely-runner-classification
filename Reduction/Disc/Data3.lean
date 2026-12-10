module

public import Reduction.Disc.Defs

/-! Kernel check of `discOK` for `825 ≤ q < 1008`. -/

@[expose] public section

namespace Reduction.Disc

set_option maxHeartbeats 0 in
theorem data3 : allDiscOK 825 183 = true := by decide +kernel

end Reduction.Disc
