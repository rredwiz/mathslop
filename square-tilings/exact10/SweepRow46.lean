import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row46 : testA 46 = true := by decide +kernel
#print axioms row46
end TenProjection
