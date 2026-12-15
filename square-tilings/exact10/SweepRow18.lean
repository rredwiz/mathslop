import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row18 : testA 18 = true := by decide +kernel
#print axioms row18
end TenProjection
