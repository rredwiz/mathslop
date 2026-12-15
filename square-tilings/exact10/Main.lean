import Equiv
import Exact

namespace A365236
theorem minimum10_any_coordinates {α : Type} (c : Axis α) :
    c.Minimum 10 3 :=
  (c.iffMin 10 3).mpr minimum10

#print axioms minimum10_any_coordinates
end A365236

