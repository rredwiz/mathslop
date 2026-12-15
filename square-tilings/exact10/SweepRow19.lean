import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row19 : testA 19 = true := by decide +kernel
#print axioms row19
end TenProjection
