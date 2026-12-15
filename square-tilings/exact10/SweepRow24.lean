import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row24 : testA 24 = true := by decide +kernel
#print axioms row24
end TenProjection
