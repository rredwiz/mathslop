import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row41 : testA 41 = true := by decide +kernel
#print axioms row41
end TenProjection
