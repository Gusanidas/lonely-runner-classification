module

public import Reduction.Disc.Defs

/-! Kernel check of `discOK` for `86 ≤ q < 586`. -/

@[expose] public section

namespace Reduction.Disc

set_option maxHeartbeats 0 in
theorem data1 : allDiscOK 86 500 = true := by decide +kernel

end Reduction.Disc
