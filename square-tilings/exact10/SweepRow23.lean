import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row23 : testA 23 = true := by decide +kernel
#print axioms row23
end TenProjection
