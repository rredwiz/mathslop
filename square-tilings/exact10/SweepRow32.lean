import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row32 : testA 32 = true := by decide +kernel
#print axioms row32
end TenProjection
