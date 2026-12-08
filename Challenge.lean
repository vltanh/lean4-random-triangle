module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Mean area of a uniform random triangle in the unit cube

Three independent uniform vertices are represented by nine product-uniform real coordinates.
The Euclidean area is half the norm of the cross product of the two edges. Each rational
series coefficient is given solely by finite polynomial arithmetic. All definitions
appearing in the compared statement are specified below.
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
def vertex (x : Fin 9 → ℝ) (v : Fin 3) : Fin 3 → ℝ :=
  ![![x 0, x 1, x 2], ![x 3, x 4, x 5], ![x 6, x 7, x 8]] v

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

end CubeTriangle
