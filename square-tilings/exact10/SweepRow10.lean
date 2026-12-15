import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row10 : testA 10 = true := by decide +kernel
#print axioms row10
end TenProjection
