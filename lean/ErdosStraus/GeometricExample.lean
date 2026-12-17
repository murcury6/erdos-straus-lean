import ErdosStraus.GeometricSearch

namespace ErdosStraus.Geometric

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Kernel evaluation over every rational base and every gap permitted by
    the carry theorem. No search result from an external program is used. -/
theorem no_quartet_shape_538561 : ¬ Shape 5 538561 4 := by
  have cert : check 5 538561 4 = false := by decide +kernel
  intro h
  rw [check_complete (by decide) h] at cert
  contradiction

theorem no_quintet_shape_538561 : ¬ Shape 6 538561 5 := by
  have cert : check 6 538561 5 = false := by decide +kernel
  intro h
  rw [check_complete (by decide) h] at cert
  contradiction

#print axioms no_quartet_shape_538561
#print axioms no_quintet_shape_538561

end ErdosStraus.Geometric
