import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row3 : testA 3 = true := by decide +kernel
#print axioms row3
end TenProjection
