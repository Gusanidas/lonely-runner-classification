module

public import Spectrum.Task3.Classification
public import Spectrum.Task3.ShiftRestore
public import Spectrum.Task3.Middle

@[expose] public section

namespace Spectrum.Work3

theorem result : Task3 := ⟨classification, middle, shiftRestore⟩

end Spectrum.Work3
