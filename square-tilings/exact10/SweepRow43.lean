import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row43 : testA 43 = true := by decide +kernel
#print axioms row43
end TenProjection
