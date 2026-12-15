import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row2 : testA 2 = true := by decide +kernel
#print axioms row2
end TenProjection
