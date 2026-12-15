import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row7 : testA 7 = true := by decide +kernel
#print axioms row7
end TenProjection
