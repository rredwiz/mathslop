import SweepCore
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row22 : testA 22 = true := by decide +kernel
#print axioms row22
end TenProjection
