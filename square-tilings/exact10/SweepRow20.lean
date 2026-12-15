import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row20 : testA 20 = true := by decide +kernel
#print axioms row20
end TenProjection
