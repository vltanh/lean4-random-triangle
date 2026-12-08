module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Euclidean triangle area in the unit cube

Entries `0,1,2`, `3,4,5`, and `6,7,8` are the three Cartesian vertices.
The three determinants below are the coordinates of their edge cross product.
-/

namespace RandomTriangle

open Set MvPolynomial

noncomputable section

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

def areaSq (x : Fin 9 → ℝ) : ℝ := (1 / 4 : ℝ) * minorSquares x

/-- Euclidean area is half the length of the cross product of two edges. -/
def triangleArea (x : Fin 9 → ℝ) : ℝ := Real.sqrt (areaSq x)

theorem areaPoly_eval (x : Fin 9 → ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) x areaPoly = areaSq x := by
  norm_num [areaPoly, areaSq, minorSquares, planarDet, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_C]

theorem areaSq_continuous : Continuous areaSq := by
  unfold areaSq minorSquares planarDet
  fun_prop

theorem triangleArea_continuous : Continuous triangleArea :=
  Real.continuous_sqrt.comp areaSq_continuous

private theorem diff_abs_le {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    |a - b| ≤ 1 := by
  rcases ha with ⟨ha₀, ha₁⟩
  rcases hb with ⟨hb₀, hb₁⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sorting the horizontal coordinates expresses the determinant as a sum over
two horizontal gaps. Each gap is multiplied by a vertical difference of size at most one. -/
private theorem planarDet_ordered {a u b v c w : ℝ}
    (ha : a ∈ Icc 0 1) (hc : c ∈ Icc 0 1)
    (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (hw : w ∈ Icc 0 1)
    (hab : a ≤ b) (hbc : b ≤ c) : planarDet a u b v c w ^ 2 ≤ 1 := by
  apply (sq_le_one_iff_abs_le_one _).mpr
  rw [show planarDet a u b v c w = (b-a)*(w-v) + (c-b)*(u-v) by
    unfold planarDet; ring]
  calc
    _ ≤ |(b-a)*(w-v)| + |(c-b)*(u-v)| := abs_add_le _ _
    _ = (b-a)*|w-v| + (c-b)*|u-v| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab),
        abs_of_nonneg (sub_nonneg.mpr hbc)]
    _ ≤ (b-a)*1 + (c-b)*1 := add_le_add
      (mul_le_mul_of_nonneg_left (diff_abs_le hw hv) (sub_nonneg.mpr hab))
      (mul_le_mul_of_nonneg_left (diff_abs_le hu hv) (sub_nonneg.mpr hbc))
    _ ≤ 1 := by linarith [ha.1, hc.2]

/-- Every triangle projected to a coordinate square has doubled area at most one. -/
theorem planarDet_sq_le {a u b v c w : ℝ}
    (ha : a ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hv : v ∈ Icc 0 1) (hc : c ∈ Icc 0 1) (hw : w ∈ Icc 0 1) :
    planarDet a u b v c w ^ 2 ≤ 1 := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact planarDet_ordered ha hc hu hv hw hab hbc
    · rcases le_total a c with hac | hca
      · convert planarDet_ordered ha hb hu hw hv hac hcb using 1
        unfold planarDet
        ring
      · convert planarDet_ordered hc hb hw hu hv hca hab using 1
        unfold planarDet
        ring
  · rcases le_total a c with hac | hca
    · convert planarDet_ordered hb hc hv hu hw hba hac using 1
      unfold planarDet
      ring
    · rcases le_total b c with hbc | hcb
      · convert planarDet_ordered hb ha hv hw hu hbc hca using 1
        unfold planarDet
        ring
      · convert planarDet_ordered hc ha hw hv hu hcb hba using 1
        unfold planarDet
        ring

theorem areaSq_nonneg (x : Fin 9 → ℝ) : 0 ≤ areaSq x := by
  unfold areaSq minorSquares
  positivity

theorem areaSq_mem (x : Fin 9 → ℝ) (hx : ∀ i, x i ∈ Icc 0 1) :
    areaSq x ∈ Icc 0 (3/4) := by
  refine ⟨areaSq_nonneg x, ?_⟩
  unfold areaSq minorSquares
  linarith [planarDet_sq_le (hx 1) (hx 2) (hx 4) (hx 5) (hx 7) (hx 8),
    planarDet_sq_le (hx 2) (hx 0) (hx 5) (hx 3) (hx 8) (hx 6),
    planarDet_sq_le (hx 0) (hx 1) (hx 3) (hx 4) (hx 6) (hx 7)]

theorem triangleArea_sq (x : Fin 9 → ℝ) : triangleArea x ^ 2 = areaSq x :=
  Real.sq_sqrt (areaSq_nonneg x)

end

end RandomTriangle
