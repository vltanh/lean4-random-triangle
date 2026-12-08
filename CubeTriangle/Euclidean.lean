module

public import CubeTriangle.Geometry
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

@[expose] public section

/-! The coordinate formula for area agrees with the Euclidean norm and the angle formula. -/

noncomputable section
open Matrix
namespace CubeTriangle

/-- Read one of the three vertices from the nine sample coordinates. -/
def vertex (x : Fin 9 → ℝ) (v : Fin 3) : Fin 3 → ℝ :=
  ![![x 0, x 1, x 2], ![x 3, x 4, x 5], ![x 6, x 7, x 8]] v

/-- The area in the recorded theorem is half the L² length of the edge cross product. -/
theorem triangleArea_eq_cross_norm (x : Fin 9 → ℝ) :
    triangleArea x =
      ‖WithLp.toLp 2 ((vertex x 1 - vertex x 0) ⨯₃ (vertex x 2 - vertex x 0))‖ / 2 := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (areaSq_nonneg x), div_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (1 / 4 : ℝ) * minorSquares x =
    (((x 4 - x 1) * (x 8 - x 2) - (x 5 - x 2) * (x 7 - x 1))^2 +
     ((x 5 - x 2) * (x 6 - x 0) - (x 3 - x 0) * (x 8 - x 2))^2 +
     ((x 3 - x 0) * (x 7 - x 1) - (x 4 - x 1) * (x 6 - x 0))^2) / 2^2
  unfold minorSquares planarDet
  ring

/-- Equivalently, the usual half-product of two edge lengths and the sine of their angle. -/
theorem triangleArea_eq_sine (x : Fin 9 → ℝ) :
    let u := WithLp.toLp 2 (vertex x 1 - vertex x 0)
    let v := WithLp.toLp 2 (vertex x 2 - vertex x 0)
    triangleArea x = ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) / 2 := by
  dsimp only
  rw [triangleArea_eq_cross_norm, InnerProductGeometry.norm_toLp_symm_crossProduct]

end CubeTriangle
