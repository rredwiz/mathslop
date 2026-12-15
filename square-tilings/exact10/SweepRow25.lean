import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row25 : testA 25 = true := by decide +kernel
#print axioms row25
end TenProjection
