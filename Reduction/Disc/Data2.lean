module

public import Reduction.Disc.Defs

/-! Kernel check of `discOK` for `586 ≤ q < 825`. -/

@[expose] public section

namespace Reduction.Disc

set_option maxHeartbeats 0 in
theorem data2 : allDiscOK 586 239 = true := by decide +kernel

end Reduction.Disc
