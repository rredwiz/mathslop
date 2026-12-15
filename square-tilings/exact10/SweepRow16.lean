import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row16 : testA 16 = true := by decide +kernel
#print axioms row16
end TenProjection
