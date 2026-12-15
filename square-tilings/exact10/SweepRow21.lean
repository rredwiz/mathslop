import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row21 : testA 21 = true := by decide +kernel
#print axioms row21
end TenProjection
