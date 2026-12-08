module

public import RandomTriangle.Probability.SqrtSeriesTail
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section

/-! A sharp finite binomial-series tail bound for a bounded density on [0,1]. -/

namespace RandomTriangle

open MeasureTheory Filter
open scoped BigOperators

/-- A beta integral bounds each coefficient for a continuous density bounded by L. -/
theorem density_sqrt_term_bounds (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (L : ℝ) (hcap : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ L) (n : ℕ) :
    let u := ∫ x in (0 : ℝ)..1, x * (1-x)^n * g x
    0 ≤ u ∧ u ≤ L / (((n : ℝ)+1)*((n : ℝ)+2)) := by
  let f : ℝ → ℝ := fun x => x * (1-x)^n
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfg : IntervalIntegrable (fun x => f x * g x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hf.continuousOn.mul hg
  have hpos (x : ℝ) (hx : x ∈ Set.Icc 0 1) : 0 ≤ f x :=
    mul_nonneg hx.1 (pow_nonneg (sub_nonneg.mpr hx.2) _)
  have hpow (m : ℕ) : (∫ x in (0 : ℝ)..1, (1-x)^m) = 1 / ((m : ℝ)+1) := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x^m) 1]
    simp [integral_pow]
  have heval : (∫ x in (0 : ℝ)..1, f x) = 1 / (((n : ℝ)+1)*((n : ℝ)+2)) := by
    have h : f = fun x => (1-x)^n - (1-x)^(n+1) := by
      funext x
      dsimp [f]
      rw [pow_succ]
      ring
    rw [h, intervalIntegral.integral_sub, hpow, hpow, Nat.cast_succ]
    · field_simp
      ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun x hx => mul_nonneg (hpos x hx) (hcap x hx).1)
  · calc
      _ ≤ ∫ x in (0 : ℝ)..1, L * f x :=
        intervalIntegral.integral_mono_on zero_le_one hfg ((hf.const_mul L).intervalIntegrable _ _)
          (fun x hx => by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (hcap x hx).2 (hpos x hx))
      _ = _ := by rw [intervalIntegral.integral_const_mul, heval]; ring

/-- The positive central-binomial series truncated before N has remainder at most
2 L c_N / (3(N+1)) whenever its nonnegative moment factors satisfy the beta bound. -/
theorem centralBinom_density_tail {u : ℕ → ℝ} {L s : ℝ} (hL : 0 ≤ L)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ L / (((n : ℝ)+1)*((n : ℝ)+2)))
    (hs : HasSum (fun n : ℕ => ((n.centralBinom : ℝ) / 4^n) * u n) s) (N : ℕ) :
    let partialSum := ∑ n ∈ Finset.range N, ((n.centralBinom : ℝ) / 4^n) * u n
    0 ≤ s - partialSum ∧ s - partialSum ≤
      2 * L * ((N.centralBinom : ℝ) / 4^N) / (3*((N : ℝ)+1)) := by
  let c : ℕ → ℝ := fun n => (n.centralBinom : ℝ) / 4^n
  let R : ℕ → ℝ := fun n => 2 * L * c n / (3*((n : ℝ)+1))
  have hc (n : ℕ) : (0 : ℝ) ≤ c n := by dsimp only [c]; positivity
  have hrec (n : ℕ) : ((n : ℝ)+1) * c (n+1) = ((n : ℝ)+1/2) * c n := by
    have h : ((n : ℝ)+1) * ((n+1).centralBinom : ℝ) =
        2*(2*(n : ℝ)+1)*(n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    dsimp only [c]
    rw [pow_succ]
    field_simp
    nlinarith only [h]
  have hstep (n : ℕ) : c n * u n ≤ R n - R (n+1) := by
    calc
      _ ≤ c n * (L / (((n : ℝ)+1)*((n : ℝ)+2))) :=
        mul_le_mul_of_nonneg_left (hu n).2 (hc n)
      _ = _ := by
        dsimp only [R]
        rw [Nat.cast_succ]
        have hn : c (n+1) = (((n : ℝ)+1/2) * c n) / ((n : ℝ)+1) := by
          apply (eq_div_iff (by positivity)).mpr
          rw [mul_comm, hrec]
        rw [hn]
        field_simp
        ring
  have hfinite (k : ℕ) :
      ∑ i ∈ Finset.range k, c (i+N) * u (i+N) ≤ R N - R (k+N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.succ_add]
      change _ ≤ R N - R (k+N+1)
      exact (add_le_add ih (hstep (k+N))).trans_eq (by ring)
  change 0 ≤ s - ∑ n ∈ Finset.range N, c n * u n ∧ s - _ ≤ R N
  constructor
  · exact sub_nonneg.mpr (sum_le_hasSum _ (fun n _ => mul_nonneg (hc n) (hu n).1) hs)
  · have ht := (hasSum_nat_add_iff' N).mpr hs
    apply le_of_tendsto' ht.tendsto_sum_nat
    intro k
    apply (hfinite k).trans
    apply sub_le_self
    dsimp only [R]
    positivity

/-- An interval-integral certificate for the expected square root under any continuous
nonnegative density on the unit interval. The bound does not require normalization. -/
theorem integral_sqrt_density_error (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (L : ℝ) (hcap : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ L) (N : ℕ) :
    let S := ∑ n ∈ Finset.range N, ((n.centralBinom : ℝ) / 4^n) *
      ∫ x in (0 : ℝ)..1, x * (1-x)^n * g x
    0 ≤ (∫ x in (0 : ℝ)..1, Real.sqrt x * g x) - S ∧
      (∫ x in (0 : ℝ)..1, Real.sqrt x * g x) - S ≤
        2 * L * ((N.centralBinom : ℝ) / 4^N) / (3*((N : ℝ)+1)) := by
  apply centralBinom_density_tail
    ((hcap 0 ⟨le_rfl, zero_le_one⟩).1.trans (hcap 0 ⟨le_rfl, zero_le_one⟩).2)
    (density_sqrt_term_bounds g hg L hcap)
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F (n : ℕ) (x : ℝ) := ((n.centralBinom : ℝ)/4^n) * (x * (1-x)^n * g x)
  have inIcc : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Set.Ioc_subset_Icc_self hx
  have hpoint : ∀ᵐ x ∂μ, HasSum (fun n => F n x) (Real.sqrt x * g x) := by
    filter_upwards [inIcc] with x hx
    simpa only [F, mul_assoc] using (hasSum_sqrt hx.1 hx.2).mul_right (g x)
  have integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) : Integrable f μ := by
    have H : IntervalIntegrable f volume 0 1 :=
      (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hf).intervalIntegrable
    exact H.1
  have sum := hasSum_integral_of_dominated_convergence (μ := μ) (F := F) F
    (fun n => (integrable (by
      dsimp [F]
      exact continuousOn_const.mul ((continuous_id.mul
        ((continuous_const.sub continuous_id).pow _)).continuousOn.mul hg))).aestronglyMeasurable)
    (fun n => inIcc.mono fun x hx => by
      dsimp [F]
      rw [abs_of_nonneg (mul_nonneg (show (0 : ℝ) ≤ (n.centralBinom : ℝ)/4^n by positivity)
        (mul_nonneg (mul_nonneg hx.1 (pow_nonneg (sub_nonneg.mpr hx.2) _)) (hcap x hx).1))])
    (hpoint.mono fun _ h => h.summable)
    ((integrable (Real.continuous_sqrt.continuousOn.mul hg)).congr
      (hpoint.mono fun _ h => h.tsum_eq.symm))
    hpoint
  simpa only [F, μ, intervalIntegral.integral_of_le zero_le_one, integral_const_mul] using sum

end RandomTriangle
