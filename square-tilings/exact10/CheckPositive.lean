import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem positiveControl : sweep [10,9,8,7,6,6,5,5,4,3,2,2,1] 15 30 = true := by
  decide +kernel
#print axioms positiveControl


end TenProjection
