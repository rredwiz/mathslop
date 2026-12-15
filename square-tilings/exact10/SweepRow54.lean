import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row54 : testA 54 = true := by decide +kernel
#print axioms row54
end TenProjection
