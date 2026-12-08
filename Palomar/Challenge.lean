module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Mean triangle area in three-dimensional polytopes

Group nine independent uniform coordinates in `[0,1]` into three vertices in the unit cube.
Mean area is the integral of half the Euclidean norm of the edge cross product.
The rational series evaluates this mean with explicit bounds for each partial sum.
The box results apply diagonal scaling to the same sample and give sharp face-area bounds
and uniqueness at fixed volume.

The orientation and section results give a nonvanishing denominator along an anchored
stereographic segment and a determinant formula for a tetrahedron section.
The probability results give determinacy by even moments, a binomial bound for the
cumulative distribution function, and a truncation bound for a continuous bounded density.
-/
open MeasureTheory Set MvPolynomial Matrix
open scoped BigOperators

noncomputable section
namespace CubeTriangle

/-- Twice the signed area of a projected triangle. -/
def planarDet {R : Type*} [CommRing R] (a u b v c w : R) : R :=
  (b - a) * (w - u) - (c - a) * (v - u)

/-- Squared length of the cross product in Cartesian coordinates. -/
def minorSquares {R : Type*} [CommRing R] (x : Fin 9 → R) : R :=
  planarDet (x 1) (x 2) (x 4) (x 5) (x 7) (x 8) ^ 2 +
  planarDet (x 2) (x 0) (x 5) (x 3) (x 8) (x 6) ^ 2 +
  planarDet (x 0) (x 1) (x 3) (x 4) (x 6) (x 7) ^ 2

/-- The squared Euclidean area, as a rational polynomial in the nine coordinates. -/
def areaPoly : MvPolynomial (Fin 9) ℚ :=
  C (1 / 4 : ℚ) * minorSquares X

/-- One quarter of the squared cross-product length at the nine real coordinates. -/
def areaSq (x : Fin 9 → ℝ) : ℝ := (1 / 4 : ℝ) * minorSquares x

/-- Euclidean area is half the length of the cross product of two edges. -/
def triangleArea (x : Fin 9 → ℝ) : ℝ := Real.sqrt (areaSq x)

/-- Read one of the three vertices from the nine sample coordinates. -/
def vertex (x : Fin 9 → ℝ) (v i : Fin 3) : ℝ :=
  x (finProdFinEquiv (v, i))

/-- The area in the recorded theorem is half the L² length of the edge cross product. -/
theorem triangleArea_eq_cross_norm (x : Fin 9 → ℝ) :
    triangleArea x =
      ‖WithLp.toLp 2 ((vertex x 1 - vertex x 0) ⨯₃ (vertex x 2 - vertex x 0))‖ / 2 := by
  sorry

/-- Three cube points, with the coordinates of each point stored consecutively. -/
abbrev Sample := Fin 9 → unitInterval

/-- The product of nine copies of Lebesgue probability measure on the unit interval. -/
def cubeMeasure : Measure Sample :=
  Measure.pi (fun _ : Fin 9 => (volume : Measure unitInterval))

/-- The rational moment functional. Its inputs are the actual monomials and coefficients
of the polynomial and its definition only uses finite sums, finite products and rational arithmetic. -/
def cubeMoment (p : MvPolynomial (Fin 9) ℚ) : ℚ :=
  ∑ d ∈ p.support, p.coeff d * ∏ i : Fin 9, ((d i : ℚ) + 1)⁻¹

/-- The mean with respect to nine independent uniform coordinates. -/
def meanArea : ℝ := ∫ x : Sample, triangleArea (fun i => (x i : ℝ)) ∂cubeMeasure

/-- Each term is rational and uses the coefficients of a finite polynomial. -/
def seriesTerm (n : ℕ) : ℚ :=
  ((n.centralBinom : ℚ) / 4 ^ n) * cubeMoment (areaPoly * (1 - areaPoly) ^ n)

/-- The rational series sums to the Euclidean mean area for product-uniform vertices. -/
theorem meanArea_hasSum : HasSum (fun n : ℕ => (seriesTerm n : ℝ)) meanArea := by
  sorry

/-- Both endpoints of the enclosure at any truncation degree are rational. -/
theorem meanArea_bounds (N : ℕ) :
    let L : ℚ := ∑ n ∈ Finset.range N, seriesTerm n
    let R : ℚ := (N.centralBinom : ℚ) / 4 ^ N * cubeMoment ((1 - areaPoly) ^ N)
    (L : ℝ) ≤ meanArea ∧ meanArea ≤ ((L + R : ℚ) : ℝ) := by
  sorry

/-- A degree can be selected in advance for any specified error tolerance. -/
theorem meanArea_error_le (N : ℕ) :
    |meanArea - ((∑ n ∈ Finset.range N, seriesTerm n : ℚ) : ℝ)| ≤
      1 / Real.sqrt ((N : ℝ) + 1) := by
  sorry

/-- Stretch each of the three vertices by the diagonal map with entries `a,b,c`. -/
def boxCoordinates (a b c : ℝ) (x : Sample) (i : Fin 9) : ℝ :=
  ![a, b, c] ((finProdFinEquiv (m := 3) (n := 3)).symm i).2 * (x i : ℝ)

/-- Mean Euclidean area for independent uniform points in the box with the given side lengths. -/
def boxMeanArea (a b c : ℝ) : ℝ :=
  ∫ x : Sample, triangleArea (boxCoordinates a b c x) ∂cubeMeasure

/-- Lower bound in terms of the box surface area, sharp at every cube. -/
theorem boxMeanArea_surface_lower (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (b*c+c*a+a*b)/3 * meanArea ≤ boxMeanArea a b c := by sorry

/-- The root mean square of the three face areas gives the complementary upper bound. -/
theorem boxMeanArea_surface_upper (a b c : ℝ) : boxMeanArea a b c ≤
    Real.sqrt (((b*c)^2+(c*a)^2+(a*b)^2)/3) * meanArea := by sorry

/-- Among positive rectangular boxes with the volume of the side-`t` cube,
the cube uniquely minimizes mean area. -/
theorem boxMeanArea_fixed_volume (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 0 < t) (hvol : a*b*c = t^3) :
    boxMeanArea t t t ≤ boxMeanArea a b c ∧
    (boxMeanArea a b c = boxMeanArea t t t ↔ a=t ∧ b=t ∧ c=t) := by sorry

namespace Polytope
open Complex
open scoped ComplexConjugate

/-- Numerator of a real affine slope form after stereographic substitution. -/
noncomputable def lineForm (c : ℝ) (a z w : ℂ) : ℂ :=
  c * (1 - z*w) + a*z + (conj a)*w

/-- An interior anchor prevents poles even above a chamber boundary until the endpoint. -/
theorem lineForm_segment_ne_zero {c t : ℝ} (a z : ℂ) (hc : 0 < c)
    (ht : 0 ≤ t) (ht' : t < 1) (hz : 0 ≤ (lineForm c a z (conj z)).re) :
    lineForm c a z ((t : ℂ) * conj z) ≠ 0 := by sorry

end Polytope

namespace Tetrahedron

/-- The integral on the reference triangle with vertices (0,0), (1,0), (0,1). -/
def reference (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1-x, f x y

/-- The pullback along the two affine triangles of the quadrilateral
(0,0), (1,0), (a,b), (0,1). Their oriented Jacobians are b and a. -/
def sectionIntegral (a b : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  b * reference (fun r s => f (r+a*s) (b*s)) +
  a * reference (fun r s => f (a*r) (b*r+s))

/-- Six entries of the symmetric raw moment matrix in the order 1,x,y. -/
def sectionMatrix (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let m := sectionIntegral a b
  !![m (fun _ _ => 1), m (fun x _ => x), m (fun _ y => y);
     m (fun x _ => x), m (fun x _ => x^2), m (fun x y => x*y);
     m (fun _ y => y), m (fun x y => x*y), m (fun _ y => y^2)]

/-- Determinant of the actual iterated-integral moment matrix of the section. -/
theorem section_det (a b : ℝ) :
    3456 * (sectionMatrix a b).det =
      (a+b)^5 - 4*(a+b)*a*b*(a+b-1) := by sorry

end Tetrahedron

/-- The even moments determine the probability law of a nonnegative area bounded by s. -/
theorem areaLaw_eq_of_even_moments (s : ℝ) (hs : 0 ≤ s)
    (μ ν : Measure (Icc (0 : ℝ) s)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ j : ℕ, (∫ x, (x : ℝ)^(2*j) ∂μ) = ∫ x, (x : ℝ)^(2*j) ∂ν) :
    μ = ν := by sorry

namespace PolytopeDistribution

/-- Cumulative polynomial for fewer than j successes in n Bernoulli trials. -/
def binomialTail (n j : ℕ) (t : ℝ) : ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ)
    (fun k => Nat.casesOn k 0 (fun _ => 1))
    (fun _ tail k => Nat.casesOn k 0 (fun i => (1-t)*tail (i+1) + t*tail i)) n j

/-- Comparing a binomial tail on each side of the threshold bounds the CDF of every law
on [0,1]. The executable solves these inequalities for the desired probability. -/
theorem binomial_cdf_enclosure (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ]
    (t : ℝ) (ht : t ∈ Icc 0 1) (n j : ℕ) :
    let F := μ.real {x | (x : ℝ) ≤ t}
    let b := binomialTail n j t
    let M := ∫ x, binomialTail n j (x : ℝ) ∂μ
    F*b ≤ M ∧ M ≤ b + F*(1-b) := by
  sorry

end PolytopeDistribution

/-- An interval-integral certificate for the expected square root under any continuous
nonnegative density on the unit interval. The bound does not require normalization. -/
theorem integral_sqrt_density_error (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (L : ℝ) (hcap : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ L) (N : ℕ) :
    let S := ∑ n ∈ Finset.range N, ((n.centralBinom : ℝ) / 4^n) *
      ∫ x in (0 : ℝ)..1, x * (1-x)^n * g x
    0 ≤ (∫ x in (0 : ℝ)..1, Real.sqrt x * g x) - S ∧
      (∫ x in (0 : ℝ)..1, Real.sqrt x * g x) - S ≤
        2 * L * ((N.centralBinom : ℝ) / 4^N) / (3*((N : ℝ)+1)) := by
  sorry

end CubeTriangle
