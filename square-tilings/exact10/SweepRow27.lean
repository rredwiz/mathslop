import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row27 : testA 27 = true := by decide +kernel
#print axioms row27
end TenProjection
