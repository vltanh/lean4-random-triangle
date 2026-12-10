module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Triangle area, moments and probability bounds

For bounded laws the square-root series and binomial polynomials give integral and
probability bounds. Even moments determine the law. A bounded continuous density gives
a sharper truncation bound for the square-root series.
The geometric results give an anchored stereographic denominator, signed pullback
formulas for tetrahedron sections, and quadrature exactness through degree ten.
For positive-volume rational hulls, the cubature theorem bounds the calls made by
the rational orientation evaluator and proves that its returned interval contains
the volume-uniform mean. The hypotheses give the plane-chart volume formula, the
exact rational section coefficient, continuity and midpoint Taylor bounds for the
sector profiles, and a validated rule for the requested degree.

For the unit cube, nine independent uniform coordinates form three vertices. The area is
half the Euclidean norm of the edge cross product. Polynomial integration gives exact
even moments and a rational series for the mean with finite truncation bounds. Diagonal
scaling gives face-area bounds for rectangular boxes and uniqueness at fixed volume.
-/
open MeasureTheory Set MvPolynomial Matrix
open scoped BigOperators Matrix

noncomputable section
namespace RandomTriangle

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

/-- The area is half the product of two edge lengths and the sine of their angle. -/
theorem triangleArea_eq_sine (x : Fin 9 → ℝ) :
    let u := WithLp.toLp 2 (vertex x 1 - vertex x 0)
    let v := WithLp.toLp 2 (vertex x 2 - vertex x 0)
    triangleArea x = ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) / 2 := by
  sorry

/-- The squared area of a triangle in the unit cube lies in [0,3/4]. -/
theorem areaSq_mem (x : Fin 9 → ℝ) (hx : ∀ i, x i ∈ Icc 0 1) :
    areaSq x ∈ Icc 0 (3/4) := by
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

/-- Every rational polynomial integrates to its rational moment functional. -/
theorem integral_eval_cube (p : MvPolynomial (Fin 9) ℚ) :
    (∫ x : Sample, MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => (x i : ℝ)) p ∂cubeMeasure) =
      (cubeMoment p : ℝ) := by
  sorry

/-- The exact second area moment is 1/32. -/
theorem second_area_moment :
    (∫ x : Sample, triangleArea (fun i => (x i : ℝ)) ^ 2 ∂cubeMeasure) = 1/32 := by
  sorry

/-- The exact fourth area moment is 11/4800. -/
theorem fourth_area_moment :
    (∫ x : Sample, triangleArea (fun i => (x i : ℝ)) ^ 4 ∂cubeMeasure) = 11/4800 := by
  sorry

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

/-- Uniform scaling multiplies the mean area by the square of the scale. -/
theorem boxMeanArea_cube (t : ℝ) : boxMeanArea t t t = t^2 * meanArea := by
  sorry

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

/-- The real part of the denominator along the anchored segment. -/
theorem lineForm_segment_re (c t : ℝ) (a z : ℂ) :
    2 * (lineForm c a z ((t : ℂ) * conj z)).re =
      (1-t) * c * (1 + normSq z) + (1+t) * (lineForm c a z (conj z)).re := by
  sorry

/-- An interior anchor prevents poles even above a chamber boundary until the endpoint. -/
theorem lineForm_segment_ne_zero {c t : ℝ} (a z : ℂ) (hc : 0 < c)
    (ht : 0 ≤ t) (ht' : t < 1) (hz : 0 ≤ (lineForm c a z (conj z)).re) :
    lineForm c a z ((t : ℂ) * conj z) ≠ 0 := by sorry

end Polytope

namespace Tetrahedron

/-- The integral on the reference triangle with vertices (0,0), (1,0), (0,1). -/
def reference (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1-x, f x y

/-- The integral of an arbitrary quadratic on the unit reference triangle. -/
theorem reference_quadratic (c x y xx xy yy : ℝ) :
    reference (fun r s => c + x*r + y*s + xx*r^2 + xy*r*s + yy*s^2) =
      c/2 + (x+y)/6 + (xx+yy)/12 + xy/24 := by
  sorry

/-- Signed pullbacks along the affine maps `(r,s) ↦ (r+a*s,b*s)` and
`(r,s) ↦ (a*r,b*r+s)`, weighted by their Jacobian determinants `b` and `a`.
For `0 ≤ a`, `0 ≤ b`, and `1 ≤ a+b`, the triangle images cover the convex hull
of `(0,0)`, `(1,0)`, `(a,b)`, and `(0,1)` and overlap only on a set of area zero.
For integrable `f` on this hull, the manuscript identifies the pullbacks with the
unsigned planar area integral. Strict inequalities give a convex quadrilateral. -/
def sectionIntegral (a b : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  b * reference (fun r s => f (r+a*s) (b*s)) +
  a * reference (fun r s => f (a*r) (b*r+s))

/-- Symmetric matrix of signed pullbacks of products of the basis functions `1`, `x`, `y`. -/
def sectionMatrix (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let m := sectionIntegral a b
  !![m (fun _ _ => 1), m (fun x _ => x), m (fun _ y => y);
     m (fun x _ => x), m (fun x _ => x^2), m (fun x y => x*y);
     m (fun _ y => y), m (fun x y => x*y), m (fun _ y => y^2)]

/-- Evaluate the signed pullbacks of a quadratic for arbitrary real `a` and `b`. -/
theorem section_quadratic (a b c x y xx xy yy : ℝ) :
    sectionIntegral a b (fun r s => c+x*r+y*s+xx*r^2+xy*r*s+yy*s^2) =
      c*(a+b)/2 +
      x*(b*(1+a)+a^2)/6 + y*(b^2+a*(1+b))/6 +
      xx*(b*(1+a+a^2)+a^3)/12 + xy*(a^2+b^2+2*a*b*(a+b))/24 +
      yy*(b^3+a*(1+b+b^2))/12 := by
  sorry

/-- Evaluate the determinant of the signed pullback matrix for arbitrary real `a` and `b`. -/
theorem section_det (a b : ℝ) :
    3456 * (sectionMatrix a b).det =
      (a+b)^5 - 4*(a+b)*a*b*(a+b-1) := by sorry

/-- The three-slab height expression at slopes `(1/3,2/3)` in the coordinate tetrahedron. -/
def rightSectionAtThirds : ℝ :=
  (∫ t in (0 : ℝ)..1,
    let L := (2-t)/2
    let H := (1+t)/2
    2*(t^2/2)^5/3456 + (L*H)^5*(sectionMatrix ((1-t)/L) (t/H)).det) / 3

/-- The three-slab height expression evaluates to `1613/127733760`. -/
theorem rightSectionAtThirds_value : rightSectionAtThirds = 1613/127733760 := by
  sorry

end Tetrahedron

/-- The square-root series integrates termwise over any finite measure. -/
theorem hasSum_integral_sqrt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hbound : ∀ᵐ u ∂μ, 0 ≤ f u ∧ f u ≤ 1) :
    HasSum (fun n : ℕ => ((n.centralBinom : ℝ) / 4 ^ n) *
      ∫ u, f u * (1 - f u) ^ n ∂μ) (∫ u, Real.sqrt (f u) ∂μ) := by
  sorry

/-- Polynomial integrals bound the square-root integral at every truncation degree. -/
theorem integral_sqrt_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hbound : ∀ᵐ u ∂μ, 0 ≤ f u ∧ f u ≤ 1) (N : ℕ) :
    let L := ∑ n ∈ Finset.range N, ((n.centralBinom : ℝ) / 4 ^ n) *
      ∫ u, f u * (1 - f u) ^ n ∂μ
    L ≤ (∫ u, Real.sqrt (f u) ∂μ) ∧
      (∫ u, Real.sqrt (f u) ∂μ) ≤ L + ((N.centralBinom : ℝ) / 4 ^ N) *
        ∫ u, (1 - f u)^N ∂μ := by
  sorry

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

namespace PolytopeCubature

/-- The geometric panel and sector counts and the integrand bound determine the
degree, number of orientation evaluations, and arithmetic width budget. -/
theorem cubature_nodes_at_precision (bound target : ℚ) (panels sectors bits : ℕ)
    (htarget : 1 / (2 : ℚ) ^ bits ≤ target) :
    let degreeAt (width : ℚ) := Nat.clog 2 (16 * bound / width).ceil.toNat
    let initialDegree := degreeAt 1
    let degree := degreeAt target
    let scale := max 1 (2 * (sectors : ℚ) / target).ceil.toNat
    degree ≤ initialDegree + bits ∧
      Nat.pow (degree + 1) 2 * panels ≤ Nat.pow (initialDegree + bits + 1) 2 * panels ∧
      2 * (4 * bound / (2 : ℚ) ^ degree) + (sectors : ℚ) / scale ≤ target := by
  sorry

/-- A sector's Duffy chart and its exact rational coefficient before the slope radical.
The coefficient takes the radial coordinate and both evaluated slopes. -/
structure OrientationJob where
  axis : Fin 3
  v : Rat × Rat
  b : Rat × Rat
  c : Rat × Rat
  nr : Nat
  nt : Nat
  bound : Rat
  coefficient : Rat → Rat → Rat → Rat

/-- Duffy slopes, with the same formula over the rationals and the reals. -/
def orientationSlopes {R : Type*} [CommRing R] (cast : Rat → R)
    (job : OrientationJob) (r t : R) : R × R :=
  let p := cast job.v.1
  let q := cast job.v.2
  (p + r * (cast job.b.1 + t * (cast job.c.1 - cast job.b.1) - p),
   q + r * (cast job.b.2 + t * (cast job.c.2 - cast job.b.2) - q))

def orientationJacobian {R : Type*} [CommRing R] [LinearOrder R] (cast : Rat → R)
    (job : OrientationJob) : R :=
  |(cast job.b.1 - cast job.v.1) * (cast job.c.2 - cast job.v.2) -
    (cast job.b.2 - cast job.v.2) * (cast job.c.1 - cast job.v.1)|

def orientationDegree (jobs : List OrientationJob) (target : Rat) : Nat :=
  Nat.clog 2 (16 * (jobs.map OrientationJob.bound).sum / target).ceil.toNat

def orientationPanels (jobs : List OrientationJob) : Nat :=
  (jobs.map fun job => job.nr * job.nt).sum

/-- Nodes in the open unit interval, with natural numerators and a common denominator. -/
structure OrientationRule where
  nodes : List (Rat × Nat)
  denominator : Nat

def OrientationRule.valid (rule : OrientationRule) (degree : Nat) : Prop :=
  0 < rule.denominator ∧ rule.nodes.length = degree + 1 ∧
    (∀ x ∈ rule.nodes, 0 < x.1 ∧ x.1 < 1) ∧
    ∀ k ≤ degree, (rule.nodes.map (fun node => (node.2 : Rat) * node.1^k)).sum =
      (rule.denominator : Rat) / (k + 1 : Nat)

structure OrientationResult where
  lower : Rat
  upper : Rat
  evaluations : Nat
deriving Repr

def orientationNode (panels i : Nat) (x : Rat) : Rat := ((i : Rat) + x) / panels

def orientationGrid (panels : Nat) (rule : OrientationRule) : List (Rat × Nat) :=
  (List.range panels).flatMap fun i =>
    rule.nodes.map fun node => (orientationNode panels i node.1, node.2)

def orientationRounded (job : OrientationJob) (scale : Nat) (r t : Rat) : Bool × Nat :=
  let slopes := orientationSlopes id job r t
  let coefficient := job.coefficient r slopes.1 slopes.2
  (decide (0 ≤ coefficient),
    Nat.sqrt ((1+slopes.1^2+slopes.2^2)*(coefficient * scale)^2).floor.toNat)

/-- Weighted integer accumulation. The counter advances at the call to the section evaluator. -/
def orientationSum (grid : List (Rat × Nat)) (f : Rat → Bool × Nat × Nat) :
    Bool × Nat × Nat :=
  grid.foldl (fun (ok, total, count) (x,w) =>
    let (valid, value, calls) := f x
    (ok && valid, total + w * value, count + calls)) (true, 0, 0)

def orientationSector (job : OrientationJob) (scale : Nat) (rule : OrientationRule) :
    Bool × Nat × Nat :=
  let ts := orientationGrid job.nt rule
  orientationSum (orientationGrid job.nr rule) fun r =>
    orientationSum ts fun t =>
      let (ok, value) := orientationRounded job scale r t
      (ok, value, 1)

def orientationTally (rule : OrientationRule) (scale : Nat)
    (jobs : List OrientationJob) (total : Rat) (count : Nat) :
    Except String (Rat × Nat) :=
  match jobs with
  | [] => .ok (total, count)
  | job :: rest =>
    let (ok, value, calls) := orientationSector job scale rule
    if ok then
      orientationTally rule scale rest
        (total + (value : Rat) / (rule.denominator^2 * job.nr * job.nt : Nat)) (count + calls)
    else .error "section determinant unexpectedly negative"

/-- The orientation evaluator after geometric preprocessing and rule construction. -/
def evaluateOrientations (jobs : List OrientationJob) (target : Rat) (rule : OrientationRule) :
    Except String OrientationResult := do
  let degree := orientationDegree jobs target
  let error := 4 * (jobs.map OrientationJob.bound).sum / (2 : Rat)^degree
  let scale := max 1 (2 * (jobs.length : Rat) / target).ceil.toNat
  let (total, count) ← orientationTally rule scale jobs 0 0
  return ⟨max 0 (total/scale-error), (total+jobs.length)/scale+error, count⟩

/-- A slice on a unit panel has a midpoint series with geometrically bounded terms.
The local coordinate `2*x-1` ranges from `-1` to `1`. -/
def OrientationTaylor (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ k, |a k| ≤ M * (1 / ((2 : Nat) : ℝ))^k) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, HasSum (fun k => a k * (((2 : Nat) : ℝ)*x-1)^k) (f x)

/-- The solid specified by a finite list of rational vertices. -/
def orientationHull (vertices : List (Fin 3 → Rat)) : Set (Fin 3 → ℝ) :=
  convexHull ℝ {v | ∃ w ∈ vertices, v = fun i => (w i : ℝ)}

/-- The three triples of sample coordinates belong to the same solid. -/
def orientationSamples (K : Set (Fin 3 → ℝ)) : Set (Fin 9 → ℝ) :=
  {x | ∀ j : Fin 3, (fun i => x (finProdFinEquiv (j,i))) ∈ K}

/-- The volume-normalized integral over the Cartesian cube of the solid. -/
def orientationMean (K : Set (Fin 3 → ℝ)) : ℝ :=
  (∫ x in orientationSamples K, triangleArea x) / (volume K).toReal^3

/-- Projected coordinates of three points, ordered as x₀,y₀,x₁,y₁,x₂,y₂. -/
abbrev ProjectedSample := Fin 6 → ℝ

def projectedDet (x : ProjectedSample) : ℝ :=
  planarDet (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- Lift the projected triple to the plane with slopes p,q and height h.
The chart axis is the coordinate eliminated by the plane equation. -/
def orientationLift (axis : Fin 3) (p q h : ℝ) (x : ProjectedSample) : Fin 9 → ℝ :=
  let a := h-p*x 0-q*x 1
  let b := h-p*x 2-q*x 3
  let c := h-p*x 4-q*x 5
  match axis.val with
  | 0 => ![a,x 0,x 1,b,x 2,x 3,c,x 4,x 5]
  | 1 => ![x 1,a,x 0,x 3,b,x 2,x 5,c,x 4]
  | _ => ![x 0,x 1,a,x 2,x 3,b,x 4,x 5,c]

def orientationFiber (K : Set (Fin 3 → ℝ)) (job : OrientationJob) (r t : ℝ) :
    Set (ℝ × ProjectedSample) :=
  let slopes := orientationSlopes (fun x => (x : ℝ)) job r t
  {z | orientationLift job.axis slopes.1 slopes.2 z.1 z.2 ∈ orientationSamples K}

/-- The charts transport Lebesgue volume of triples with plane Jacobian
given by the absolute projected determinant and the Duffy factor. -/
def OrientationVolumeFormula (K : Set (Fin 3 → ℝ)) (jobs : List OrientationJob) : Prop :=
  ∀ g : (Fin 9 → ℝ) → ℝ, Continuous g →
    (∫ x in orientationSamples K, g x) =
      (jobs.map fun job =>
        ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (orientationJacobian (fun x => (x : ℝ)) job * r) *
            ∫ z in orientationFiber K job r t,
              let slopes := orientationSlopes (fun x => (x : ℝ)) job r t
              |projectedDet z.2| * g (orientationLift job.axis slopes.1 slopes.2 z.1 z.2)).sum

/-- The exact coefficient of the slope radical from the squared projected determinant. -/
def orientationCoefficient (K : Set (Fin 3 → ℝ)) (job : OrientationJob) (r t : ℝ) : ℝ :=
  (orientationJacobian (fun x => (x : ℝ)) job * r) /
    (((2 : Nat) : ℝ) * (volume K).toReal^3) * ∫ z in orientationFiber K job r t, projectedDet z.2 ^ 2

def orientationProfile (K : Set (Fin 3 → ℝ)) (job : OrientationJob) (r t : ℝ) : ℝ :=
  let slopes := orientationSlopes (fun x => (x : ℝ)) job r t
  orientationCoefficient K job r t * Real.sqrt (1+slopes.1^2+slopes.2^2)

/-- Analytic conditions on a geometric sector, at the panel sizes used by the evaluator. -/
def OrientationPanelsValid (K : Set (Fin 3 → ℝ)) (job : OrientationJob) : Prop :=
  let f := orientationProfile K job
  0 < job.nr ∧ 0 < job.nt ∧
    ContinuousOn (fun x : ℝ × ℝ => f x.1 x.2) (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ i < job.nr,
      OrientationTaylor (fun x => f (((i : ℝ)+x)/job.nr) t) job.bound) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ i < job.nt,
      OrientationTaylor (fun x => f r (((i : ℝ)+x)/job.nt)) job.bound)

/-- The rational section algorithm computes the geometric section coefficient
at interior slope nodes. -/
def OrientationSectionsExact (K : Set (Fin 3 → ℝ)) (job : OrientationJob) : Prop :=
  ∀ r t : Rat, (r : ℝ) ∈ Ioo 0 1 → (t : ℝ) ∈ Ioo 0 1 →
    let slopes := orientationSlopes id job r t
    (job.coefficient r slopes.1 slopes.2 : ℝ) = orientationCoefficient K job r t

/-- For a positive-volume rational hull with valid volume charts, exact rational
section coefficients and bounded panel Taylor series, the evaluator counts its
orientation calls and encloses the volume-uniform mean at the requested precision. -/
theorem evaluateOrientations_encloses_mean (vertices : List (Fin 3 → Rat))
    (jobs : List OrientationJob) (target : Rat) (bits : Nat) (rule : OrientationRule)
    (hpositive : 0 < (volume (orientationHull vertices)).toReal)
    (hcharts : OrientationVolumeFormula (orientationHull vertices) jobs)
    (hpanels : ∀ job ∈ jobs, OrientationPanelsValid (orientationHull vertices) job)
    (hsections : ∀ job ∈ jobs, OrientationSectionsExact (orientationHull vertices) job)
    (htarget : 1 / (2 : Rat)^bits ≤ target)
    (hrule : rule.valid (orientationDegree jobs target)) :
    ∃ result : OrientationResult, evaluateOrientations jobs target rule = .ok result ∧
      result.evaluations = (orientationDegree jobs target + 1)^2 * orientationPanels jobs ∧
      result.evaluations ≤ (orientationDegree jobs 1 + bits + 1)^2 * orientationPanels jobs ∧
      (result.lower : ℝ) ≤ orientationMean (orientationHull vertices) ∧
      orientationMean (orientationHull vertices) ≤ (result.upper : ℝ) ∧
      result.upper - result.lower ≤ target := by
  sorry

end PolytopeCubature

namespace SectionAlgebra

/-- The rational rule at the nodes j/10 integrates monomials through degree ten. -/
theorem quadrature_rule_monomials : ∀ k : Fin 11,
    let weights : List Rat :=
      [16067, 106300, -48525, 272400, -260550, 427368,
        -260550, 272400, -48525, 106300, 16067]
    (weights.zipIdx.map (fun node => node.1 * ((node.2 : Rat) / 10) ^ k.val)).sum / 598752 =
      1 / ((k.val : Rat) + 1) := by
  sorry

end SectionAlgebra

end RandomTriangle
