import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row8 : testA 8 = true := by decide +kernel
#print axioms row8
end TenProjection
