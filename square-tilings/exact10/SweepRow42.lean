import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row42 : testA 42 = true := by decide +kernel
#print axioms row42
end TenProjection
