import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row53 : testA 53 = true := by decide +kernel
#print axioms row53
end TenProjection
