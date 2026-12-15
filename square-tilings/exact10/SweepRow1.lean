import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row1 : testA 1 = true := by decide +kernel
#print axioms row1
end TenProjection
