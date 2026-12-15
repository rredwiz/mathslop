import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row51 : testA 51 = true := by decide +kernel
#print axioms row51
end TenProjection
