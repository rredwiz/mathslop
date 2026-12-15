import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row55 : testA 55 = true := by decide +kernel
#print axioms row55
end TenProjection
