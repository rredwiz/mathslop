import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row49 : testA 49 = true := by decide +kernel
#print axioms row49
end TenProjection
