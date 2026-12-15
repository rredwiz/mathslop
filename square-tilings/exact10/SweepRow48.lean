import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row48 : testA 48 = true := by decide +kernel
#print axioms row48
end TenProjection
