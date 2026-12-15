import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row31 : testA 31 = true := by decide +kernel
#print axioms row31
end TenProjection
