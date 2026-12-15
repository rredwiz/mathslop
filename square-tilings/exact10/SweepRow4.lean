import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row4 : testA 4 = true := by decide +kernel
#print axioms row4
end TenProjection
