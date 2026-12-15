import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row35 : testA 35 = true := by decide +kernel
#print axioms row35
end TenProjection
