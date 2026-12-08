module

public import RandomTriangle.Geometry.Area
public import RandomTriangle.Cube.Moments
public import RandomTriangle.Probability.SqrtSeriesTail

@[expose] public section

/-! The exact coefficient formula for the expected Euclidean area. -/

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace RandomTriangle

/-- The mean with respect to nine independent uniform coordinates. -/
def meanArea : ℝ := ∫ x : Sample, triangleArea (fun i => (x i : ℝ)) ∂cubeMeasure

/-- Each term is rational and uses the coefficients of a finite polynomial. -/
def seriesTerm (n : ℕ) : ℚ :=
  ((n.centralBinom : ℚ) / 4 ^ n) * cubeMoment (areaPoly * (1 - areaPoly) ^ n)

private theorem integrate_polynomial_term (n : ℕ) :
    (∫ x : Sample, areaSq (fun i => (x i : ℝ)) *
      (1 - areaSq (fun i => (x i : ℝ))) ^ n ∂cubeMeasure) =
      (cubeMoment (areaPoly * (1 - areaPoly) ^ n) : ℝ) := by
  simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_one, areaPoly_eval] using
    integral_eval_cube (areaPoly * (1 - areaPoly) ^ n)

private def sampledSquare (x : Sample) : ℝ := areaSq (fun i => (x i : ℝ))

private theorem sqrt_mean : (∫ x, Real.sqrt (sampledSquare x) ∂cubeMeasure) = meanArea := rfl

private theorem sampledSquare_measurable : Measurable sampledSquare :=
  (areaSq_continuous.comp (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i))).measurable

private theorem sampledSquare_bound :
    ∀ᵐ x ∂cubeMeasure, 0 ≤ sampledSquare x ∧ sampledSquare x ≤ 1 := by
  apply Filter.Eventually.of_forall
  intro x
  have h := areaSq_mem (fun i => (x i : ℝ)) (fun i => (x i).property)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem integrate_series_term (n : ℕ) :
    (n.centralBinom : ℝ) / 4 ^ n *
      (∫ x, sampledSquare x * (1 - sampledSquare x) ^ n ∂cubeMeasure) =
      (seriesTerm n : ℝ) := by
  unfold sampledSquare
  rw [integrate_polynomial_term]
  simp [seriesTerm]

/-- The rational series sums to the Euclidean mean area for product-uniform vertices. -/
theorem meanArea_hasSum : HasSum (fun n : ℕ => (seriesTerm n : ℝ)) meanArea := by
  simpa only [integrate_series_term, sqrt_mean] using
    hasSum_integral_sqrt cubeMeasure sampledSquare sampledSquare_measurable sampledSquare_bound

private theorem integrate_tail (N : ℕ) : (∫ x, (1 - sampledSquare x) ^ N ∂cubeMeasure) =
    (cubeMoment ((1 - areaPoly) ^ N) : ℝ) := by
  simpa only [sampledSquare, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_one, areaPoly_eval] using integral_eval_cube ((1 - areaPoly) ^ N)

/-- Both endpoints of the enclosure at any truncation degree are rational. -/
theorem meanArea_bounds (N : ℕ) :
    let L : ℚ := ∑ n ∈ Finset.range N, seriesTerm n
    let R : ℚ := (N.centralBinom : ℚ) / 4 ^ N * cubeMoment ((1 - areaPoly) ^ N)
    (L : ℝ) ≤ meanArea ∧ meanArea ≤ ((L + R : ℚ) : ℝ) := by
  have h := integral_sqrt_bounds cubeMeasure sampledSquare sampledSquare_measurable
    sampledSquare_bound N
  dsimp only at h ⊢
  push_cast
  simpa only [integrate_series_term, integrate_tail, sqrt_mean] using h

/-- A degree can be selected in advance for any specified error tolerance. -/
theorem meanArea_error_le (N : ℕ) :
    |meanArea - ((∑ n ∈ Finset.range N, seriesTerm n : ℚ) : ℝ)| ≤
      1 / Real.sqrt ((N : ℝ) + 1) := by
  have h := meanArea_bounds N
  dsimp only at h
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  have hmoment : (cubeMoment ((1 - areaPoly) ^ N) : ℝ) ≤ 1 := by
    rw [← integrate_tail]
    calc
      _ ≤ ∫ _ : Sample, (1 : ℝ) ∂cubeMeasure := by
        apply integral_mono_ae
        · apply integrable_cube_of_continuous
          exact (continuous_const.sub (areaSq_continuous.comp
            (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)))).pow N
        · exact integrable_const _
        · filter_upwards [sampledSquare_bound] with x hx
          exact pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1)
      _ = 1 := by simp
  have hu := h.2
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] at hu
  norm_num only [Rat.cast_ofNat] at hu
  calc
    _ ≤ (N.centralBinom : ℝ) / 4 ^ N * (cubeMoment ((1-areaPoly)^N) : ℝ) := by linarith only [hu]
    _ ≤ (N.centralBinom : ℝ) / 4 ^ N := mul_le_of_le_one_right (by positivity) hmoment
    _ ≤ _ := centralBinom_weight_le N

end RandomTriangle
