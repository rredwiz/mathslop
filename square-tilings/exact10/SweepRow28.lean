import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row28 : testA 28 = true := by decide +kernel
#print axioms row28
end TenProjection
