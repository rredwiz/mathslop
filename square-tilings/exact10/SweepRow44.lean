import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row44 : testA 44 = true := by decide +kernel
#print axioms row44
end TenProjection
