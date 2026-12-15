import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row33 : testA 33 = true := by decide +kernel
#print axioms row33
end TenProjection
