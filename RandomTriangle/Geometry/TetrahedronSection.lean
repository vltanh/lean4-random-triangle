module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Quadrilateral sections of a tetrahedron

The two triangles with a common diagonal from the origin to (a,b) give
explicit iterated-integral formulas for the six raw moments of a section.
The determinant of their moment matrix depends only on a+b and ab.
-/
namespace RandomTriangle.Tetrahedron

open MeasureTheory Matrix

noncomputable section

/-- The integral on the reference triangle with vertices (0,0), (1,0), (0,1). -/
def reference (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1-x, f x y

/-- The pullback along the two affine triangles of the quadrilateral
(0,0), (1,0), (a,b), (0,1). Their oriented Jacobians are b and a. -/
def sectionIntegral (a b : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  b * reference (fun r s => f (r+a*s) (b*s)) +
  a * reference (fun r s => f (a*r) (b*r+s))

private theorem interval_cubic (u c₀ c₁ c₂ c₃ : ℝ) :
    (∫ t in (0 : ℝ)..u, c₀ + c₁*t + c₂*t^2 + c₃*t^3) =
    u*c₀ + u^2*c₁/2 + u^3*c₂/3 + u^4*c₃/4 := by
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul c₁ (fun t : ℝ => t), integral_id]
  ring

/-- Evaluate any quadratic polynomial on the reference triangle. -/
theorem reference_quadratic (c x y xx xy yy : ℝ) :
    reference (fun r s => c + x*r + y*s + xx*r^2 + xy*r*s + yy*s^2) =
      c/2 + (x+y)/6 + (xx+yy)/12 + xy/24 := by
  unfold reference
  have inner (r : ℝ) :
      (∫ s in (0 : ℝ)..1-r, c + x*r + y*s + xx*r^2 + xy*r*s + yy*s^2) =
      (1-r)*(c+x*r+xx*r^2) + (1-r)^2*(y+xy*r)/2 + (1-r)^3*yy/3 := by
    convert interval_cubic (1-r) (c+x*r+xx*r^2) (y+xy*r) yy 0 using 1
    · apply intervalIntegral.integral_congr
      intro s _
      ring
    · ring
  simp_rw [inner]
  let C₀ := c + y/2 + yy/3
  let C₁ := -c + x - y + xy/2 - yy
  let C₂ := -x + xx + y/2 - xy + yy
  let C₃ := -xx + xy/2 - yy/3
  calc
    _ = ∫ r in (0 : ℝ)..1, C₀ + C₁*r + C₂*r^2 + C₃*r^3 := by
      apply intervalIntegral.integral_congr
      intro r _
      dsimp [C₀, C₁, C₂, C₃]
      ring
    _ = _ := by rw [interval_cubic]; dsimp [C₀, C₁, C₂, C₃]; ring

/-- Six entries of the symmetric raw moment matrix in the order 1,x,y. -/
def sectionMatrix (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let m := sectionIntegral a b
  !![m (fun _ _ => 1), m (fun x _ => x), m (fun _ y => y);
     m (fun x _ => x), m (fun x _ => x^2), m (fun x y => x*y);
     m (fun _ y => y), m (fun x y => x*y), m (fun _ y => y^2)]

private theorem affine_quadratic (u v w t c x y xx xy yy : ℝ) :
    reference (fun r s =>
      c + x*(u*r+v*s) + y*(w*r+t*s) + xx*(u*r+v*s)^2 +
      xy*(u*r+v*s)*(w*r+t*s) + yy*(w*r+t*s)^2) =
      c/2 + (x*u+y*w+x*v+y*t)/6 +
      (xx*u^2+xy*u*w+yy*w^2 + xx*v^2+xy*v*t+yy*t^2)/12 +
      (2*xx*u*v+xy*(u*t+v*w)+2*yy*w*t)/24 := by
  convert reference_quadratic c (x*u+y*w) (x*v+y*t)
    (xx*u^2+xy*u*w+yy*w^2) (2*xx*u*v+xy*(u*t+v*w)+2*yy*w*t)
    (xx*v^2+xy*v*t+yy*t^2) using 1
  · congr 1
    funext r s
    ring
  · ring

/-- Quadratic integrals on the two triangles, computed by their affine pullbacks. -/
theorem section_quadratic (a b c x y xx xy yy : ℝ) :
    sectionIntegral a b (fun r s => c+x*r+y*s+xx*r^2+xy*r*s+yy*s^2) =
      c*(a+b)/2 +
      x*(b*(1+a)+a^2)/6 + y*(b^2+a*(1+b))/6 +
      xx*(b*(1+a+a^2)+a^3)/12 + xy*(a^2+b^2+2*a*b*(a+b))/24 +
      yy*(b^3+a*(1+b+b^2))/12 := by
  unfold sectionIntegral
  have first := affine_quadratic 1 a 0 b c x y xx xy yy
  have second := affine_quadratic a 0 b 1 c x y xx xy yy
  simp only [one_mul, zero_mul, zero_add, add_zero] at first second
  rw [first, second]
  ring

/-- Determinant of the actual iterated-integral moment matrix of the section. -/
theorem section_det (a b : ℝ) :
    3456 * (sectionMatrix a b).det =
      (a+b)^5 - 4*(a+b)*a*b*(a+b-1) := by
  have m₀ := section_quadratic a b 1 0 0 0 0 0
  have m₁ := section_quadratic a b 0 1 0 0 0 0
  have m₂ := section_quadratic a b 0 0 1 0 0 0
  have m₁₁ := section_quadratic a b 0 0 0 1 0 0
  have m₁₂ := section_quadratic a b 0 0 0 0 1 0
  have m₂₂ := section_quadratic a b 0 0 0 0 0 1
  simp only [zero_mul, one_mul, add_zero, zero_add, zero_div] at m₀ m₁ m₂ m₁₁ m₁₂ m₂₂
  rw [Matrix.det_fin_three]
  simp [sectionMatrix, m₀, m₁, m₂, m₁₁, m₁₂, m₂₂]
  ring


/-- Three height slabs at slopes (1/3,2/3) in the standard right tetrahedron.
On 0 ≤ t ≤ 1 the two end triangles have affine Jacobian t²/2 (one is reversed
in height). In the middle slab the two axis vertices have lengths L and H and
the fourth vertex is (1-t,t). The fifth power of the planar Jacobian accounts
for the three factors of area measure and two factors of coordinate scaling
in the moment determinant. Each slab has height 1/3. -/
def rightSectionAtThirds : ℝ :=
  (∫ t in (0 : ℝ)..1,
    let L := (2-t)/2
    let H := (1+t)/2
    2*(t^2/2)^5/3456 + (L*H)^5*(sectionMatrix ((1-t)/L) (t/H)).det) / 3

private def samplePolynomial (t : ℝ) : ℝ :=
  2*t^0 + 20*t^1 + 36*t^2 + (-24)*t^3 + (-102)*t^4 + (-108)*t^5 +
    288*t^6 + 96*t^7 + (-414)*t^8 + 260*t^9 + (-48)*t^10

/-- Exact integrated section weight for the plane family z=h−x/3−2y/3. -/
theorem rightSectionAtThirds_value : rightSectionAtThirds = 1613/127733760 := by
  unfold rightSectionAtThirds
  have hpoly :
      (∫ t in (0 : ℝ)..1,
        let L := (2-t)/2
        let H := (1+t)/2
        2*(t^2/2)^5/3456 + (L*H)^5*(sectionMatrix ((1-t)/L) (t/H)).det) =
      ∫ t in (0 : ℝ)..1, (1/221184 : ℝ)*samplePolynomial t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    have hL : 2-t ≠ 0 := by linarith [ht.2]
    have hH : 1+t ≠ 0 := by linarith [ht.1]
    have hd (u v : ℝ) : (sectionMatrix u v).det =
        ((u+v)^5 - 4*(u+v)*u*v*(u+v-1))/3456 := by
      linarith only [section_det u v]
    dsimp only
    rw [hd]
    unfold samplePolynomial
    field_simp [hL, hH]
    ring
  rw [hpoly, intervalIntegral.integral_const_mul]
  unfold samplePolynomial
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

end
end RandomTriangle.Tetrahedron
