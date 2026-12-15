import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row11 : testA 11 = true := by decide +kernel
#print axioms row11
end TenProjection
