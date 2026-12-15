import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row5 : testA 5 = true := by decide +kernel
#print axioms row5
end TenProjection
