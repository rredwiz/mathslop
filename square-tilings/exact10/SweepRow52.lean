import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row52 : testA 52 = true := by decide +kernel
#print axioms row52
end TenProjection
