import Main
import Outer

namespace A365236

/-- Neither the positions nor the two outer dimensions are required to be integers. -/
theorem minimum10_arbitrary_rectangle {α : Type} (c : Axis α) :
    c.GeneralMinimum 10 3 :=
  (c.iffGeneralMin 10 3).mpr minimum10

#print axioms minimum10_arbitrary_rectangle
end A365236

