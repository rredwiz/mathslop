import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row6 : testA 6 = true := by decide +kernel
#print axioms row6
end TenProjection
