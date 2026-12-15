import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row40 : testA 40 = true := by decide +kernel
#print axioms row40
end TenProjection
