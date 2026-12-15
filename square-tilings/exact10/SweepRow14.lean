import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row14 : testA 14 = true := by decide +kernel
#print axioms row14
end TenProjection
