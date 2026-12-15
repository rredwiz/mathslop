import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row15 : testA 15 = true := by decide +kernel
#print axioms row15
end TenProjection
