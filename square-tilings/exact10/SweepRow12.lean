import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row12 : testA 12 = true := by decide +kernel
#print axioms row12
end TenProjection
