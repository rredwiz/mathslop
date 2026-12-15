import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row45 : testA 45 = true := by decide +kernel
#print axioms row45
end TenProjection
