import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row13 : testA 13 = true := by decide +kernel
#print axioms row13
end TenProjection
