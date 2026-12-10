module

public import Reduction.Disc.Defs

/-! Kernel check of `discOK` for `1008 ≤ q < 1163`. -/

@[expose] public section

namespace Reduction.Disc

set_option maxHeartbeats 0 in
theorem data4 : allDiscOK 1008 155 = true := by decide +kernel

end Reduction.Disc
