import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row37 : testA 37 = true := by decide +kernel
#print axioms row37
end TenProjection
