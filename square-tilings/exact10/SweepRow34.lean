import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row34 : testA 34 = true := by decide +kernel
#print axioms row34
end TenProjection
