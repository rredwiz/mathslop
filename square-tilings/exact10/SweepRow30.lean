import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row30 : testA 30 = true := by decide +kernel
#print axioms row30
end TenProjection
