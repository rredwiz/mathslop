import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row50 : testA 50 = true := by decide +kernel
#print axioms row50
end TenProjection
