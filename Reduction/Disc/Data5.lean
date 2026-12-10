module

public import Reduction.Disc.Defs

/-! Kernel check of `discOK` for `q = 2310` and `q = 2730`. -/

@[expose] public section

namespace Reduction.Disc

set_option maxHeartbeats 0 in
theorem data5 : discOK 2310 = true ∧ discOK 2730 = true := by decide +kernel

end Reduction.Disc
