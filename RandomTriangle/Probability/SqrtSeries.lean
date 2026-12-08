module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

public section

/-! Integrating the series for the square root, including the endpoint zero. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace RandomTriangle

/-- The generalized binomial coefficients at exponent one half. -/
private theorem halfCoefficient (n : ℕ) :
    Ring.choose (1 / 2 + (n : ℝ) - 1) n = (n.centralBinom : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a : ℝ := 1 / 2 + n
    have hchoose : ((n : ℝ) + 1) * Ring.choose a (n + 1) =
        a * ((n.centralBinom : ℝ) / 4 ^ n) := by
      have h := Ring.choose_smul_choose a (n := n + 1) (k := 1) (by omega)
      simpa only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        Ring.choose_one_right, Nat.add_sub_cancel, a, ih] using h
    have hprod : ((n : ℝ) + 1) * Ring.choose a (n + 1) * 4 ^ n =
        a * (n.centralBinom : ℝ) := by
      rw [hchoose]
      field_simp
    have hn : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.cast_succ, show 1 / (2 : ℝ) + ((n : ℝ) + 1) - 1 = a by dsimp [a]; ring,
      pow_succ, eq_div_iff (by positivity)]
    apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    calc
      _ = 4 * (((n : ℝ) + 1) * Ring.choose a (n + 1) * 4 ^ n) := by ring
      _ = _ := by rw [hprod, hn]; dsimp [a]; ring

/-- Multiplication by x makes every term zero at the singular endpoint x = 0. -/
theorem hasSum_sqrt {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun n : ℕ => ((n.centralBinom : ℝ) / 4 ^ n) * (x * (1 - x) ^ n))
      (Real.sqrt x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hy : 1 - x ∈ Metric.eball (0 : ℝ) (1 : ℝ≥0∞) := by
    change 1 - x ∈ Metric.eball (0 : ℝ) ((1 : ℝ≥0) : ℝ≥0∞)
    rw [Metric.eball_coe, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr hx1)]
    change 1 - x < 1
    linarith
  have h : HasSum (fun n : ℕ => ((n.centralBinom : ℝ) / 4 ^ n) * (1 - x) ^ n)
      (1 / Real.sqrt x) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, halfCoefficient,
      zero_add, sub_sub_cancel, ← Real.sqrt_eq_rpow] using
      (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hy
  have hvalue : x * (1 / Real.sqrt x) = Real.sqrt x := by
    rw [one_div, ← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hx).ne']
    nlinarith only [Real.sq_sqrt hx.le]
  simpa only [hvalue, mul_left_comm x] using h.mul_left x

/-- The expected value of the square root under any finite measure, with its
central binomial coefficients and all scalar factor integrations explicit. -/
theorem hasSum_integral_sqrt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hbound : ∀ᵐ u ∂μ, 0 ≤ f u ∧ f u ≤ 1) :
    HasSum (fun n : ℕ => ((n.centralBinom : ℝ) / 4 ^ n) *
      ∫ u, f u * (1 - f u) ^ n ∂μ) (∫ u, Real.sqrt (f u) ∂μ) := by
  let F : ℕ → Ω → ℝ := fun n u => ((n.centralBinom : ℝ) / 4 ^ n) * (f u * (1 - f u) ^ n)
  have hsum : ∀ᵐ u ∂μ, HasSum (fun n => F n u) (Real.sqrt (f u)) := by
    filter_upwards [hbound] with u hu
    exact hasSum_sqrt hu.1 hu.2
  have hsqrt : Integrable (fun u => Real.sqrt (f u)) μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono' (Real.continuous_sqrt.measurable.comp hf).aestronglyMeasurable
    filter_upwards [hbound] with u hu
    change ‖Real.sqrt (f u)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr hu.2
  have hI : HasSum (fun n => ∫ u, F n u ∂μ) (∫ u, Real.sqrt (f u) ∂μ) := by
    apply hasSum_integral_of_dominated_convergence F
    · intro n
      exact (measurable_const.mul (hf.mul ((measurable_const.sub hf).pow_const n))).aestronglyMeasurable
    · intro n
      filter_upwards [hbound] with u hu
      have hnonneg : 0 ≤ F n u :=
        mul_nonneg (by positivity) (mul_nonneg hu.1 (pow_nonneg (sub_nonneg.mpr hu.2) n))
      exact (Real.norm_of_nonneg hnonneg).le
    · filter_upwards [hsum] with u hu using hu.summable
    · apply hsqrt.congr
      filter_upwards [hsum] with u hu using hu.tsum_eq.symm
    · exact hsum
  simpa only [F, integral_const_mul] using hI

open scoped BigOperators

/-- The positive weights for the binomial expansion of the reciprocal square root. -/
private noncomputable def weight (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

private theorem weight_antitone : Antitone weight := by
  apply antitone_nat_of_succ_le
  intro n
  have hn : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hnum : ((n + 1).centralBinom : ℝ) ≤ 4 * (n.centralBinom : ℝ) := by
    apply le_of_mul_le_mul_left (a := (n : ℝ) + 1) _ (by positivity)
    have hp : (0 : ℝ) ≤ n.centralBinom := by positivity
    nlinarith only [hn, hp]
  unfold weight
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (4 * (n.centralBinom : ℝ)) * 4 ^ n := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := by ring

/-- Two-sided polynomial approximants whose coefficients are rational. -/
theorem sqrt_partial_sum_bounds (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    let L := ∑ n ∈ Finset.range N, ((n.centralBinom : ℝ) / 4 ^ n) * (x * (1-x)^n)
    L ≤ Real.sqrt x ∧ Real.sqrt x ≤ L + ((N.centralBinom : ℝ)/4^N) * (1-x)^N := by
  let F := fun n : ℕ => weight n * (x * (1 - x) ^ n)
  have hsum : HasSum F (Real.sqrt x) := hasSum_sqrt hx hx1
  have hr : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  constructor
  · exact sum_le_hasSum _ (fun i _ => mul_nonneg (by change 0 ≤ (i.centralBinom : ℝ) / 4 ^ i; positivity)
      (mul_nonneg hx (pow_nonneg hr _))) hsum
  · change Real.sqrt x ≤ ∑ n ∈ Finset.range N, F n + weight N * (1-x)^N
    by_cases hx0 : x = 0
    · subst x
      simp [F, weight]
      positivity
    have ht := (hasSum_nat_add_iff' N).mpr hsum
    have hg := (hasSum_geometric_of_lt_one hr (show 1 - x < 1 by linarith [lt_of_le_of_ne hx (Ne.symm hx0)])).mul_left
      ((weight N * (1-x)^N) * x)
    have hz : ((weight N * (1-x)^N) * x) * (1-(1-x))⁻¹ = weight N * (1-x)^N := by
      rw [sub_sub_cancel, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
    rw [hz] at hg
    have hcomp : ∀ i, F (i + N) ≤ ((weight N * (1-x)^N) * x) * (1-x)^i := by
      intro i
      calc
        F (i+N) ≤ weight N * (x * (1-x)^(i+N)) :=
          mul_le_mul_of_nonneg_right (weight_antitone (Nat.le_add_left N i)) (mul_nonneg hx (pow_nonneg hr _))
        _ = _ := by rw [pow_add]; ring
    linarith [hasSum_le hcomp ht hg]

/-- A finite enclosure using just expectations of polynomials. The two endpoints can be
computed in rational arithmetic whenever the moments of f are rational. -/
theorem integral_sqrt_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hbound : ∀ᵐ u ∂μ, 0 ≤ f u ∧ f u ≤ 1) (N : ℕ) :
    let L := ∑ n ∈ Finset.range N, ((n.centralBinom : ℝ) / 4 ^ n) *
      ∫ u, f u * (1 - f u) ^ n ∂μ
    L ≤ (∫ u, Real.sqrt (f u) ∂μ) ∧
      (∫ u, Real.sqrt (f u) ∂μ) ≤ L + ((N.centralBinom : ℝ) / 4 ^ N) *
        ∫ u, (1 - f u)^N ∂μ := by
  let F : ℕ → Ω → ℝ := fun n u => weight n * (f u * (1-f u)^n)
  let U := fun u => weight N * (1-f u)^N
  let S := fun u => ∑ n ∈ Finset.range N, F n u
  have hpow (n : ℕ) : ∀ᵐ u ∂μ, (1-f u)^n ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hbound] with u hu
    exact ⟨pow_nonneg (sub_nonneg.mpr hu.2) n,
      pow_le_one₀ (sub_nonneg.mpr hu.2) (sub_le_self _ hu.1)⟩
  have hF (n : ℕ) : Integrable (F n) μ := by
    apply Integrable.const_mul
    apply Integrable.of_mem_Icc 0 1 (hf.mul ((measurable_const.sub hf).pow_const n)).aemeasurable
    filter_upwards [hbound, hpow n] with u hu hp
    exact ⟨mul_nonneg hu.1 hp.1, (mul_le_mul_of_nonneg_right hu.2 hp.1).trans ((one_mul _).le.trans hp.2)⟩
  have hS : Integrable S μ := integrable_finsetSum _ fun n _ => hF n
  have hU : Integrable U μ := (Integrable.of_mem_Icc 0 1
    ((measurable_const.sub hf).pow_const N).aemeasurable (hpow N)).const_mul _
  have hsqrt : Integrable (fun u => Real.sqrt (f u)) μ := by
    apply Integrable.of_mem_Icc 0 1 (Real.continuous_sqrt.measurable.comp hf).aemeasurable
    filter_upwards [hbound] with u hu
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hu.2⟩
  have hs : ∀ᵐ u ∂μ, S u ≤ Real.sqrt (f u) ∧ Real.sqrt (f u) ≤ S u + U u := by
    filter_upwards [hbound] with u hu using sqrt_partial_sum_bounds N hu.1 hu.2
  have hlow := integral_mono_ae hS hsqrt (hs.mono (fun _ h => h.1))
  have hhigh := integral_mono_ae hsqrt (hS.add hU) (hs.mono (fun _ h => h.2))
  have hinter : (∫ u, S u ∂μ) = ∑ n ∈ Finset.range N, weight n * ∫ u, f u * (1 - f u)^n ∂μ := by
    dsimp only [S]
    rw [integral_finsetSum _ (fun n _ => hF n)]
    simp only [F, integral_const_mul]
  rw [show (∫ u, (S + U) u ∂μ) = (∫ u, S u ∂μ) + ∫ u, U u ∂μ from integral_add hS hU,
    hinter] at hhigh
  rw [hinter] at hlow
  simpa only [U, integral_const_mul, weight] using And.intro hlow hhigh

end RandomTriangle
