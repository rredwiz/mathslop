import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row17 : testA 17 = true := by decide +kernel
#print axioms row17
end TenProjection
