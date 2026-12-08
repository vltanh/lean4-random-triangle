module

public import RandomTriangle.Probability.SqrtSeries

public section

namespace RandomTriangle

/-- The central binomial coefficient gives a universal a priori error rate. -/
theorem centralBinom_weight_sq_le (N : ℕ) :
    ((N : ℝ) + 1) * ((N.centralBinom : ℝ) / 4^N)^2 ≤ 1 := by
  let c : ℕ → ℝ := fun n => (n.centralBinom : ℝ) / 4^n
  change ((N : ℝ)+1) * (c N)^2 ≤ 1
  have recurrence (n : ℕ) : ((n : ℝ)+1) * c (n+1) = ((n : ℝ)+1/2) * c n := by
    have hn : ((n : ℝ)+1) * ((n+1).centralBinom : ℝ) =
        2*(2*(n : ℝ)+1)*(n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    dsimp only [c]
    rw [pow_succ]
    field_simp
    nlinarith only [hn]
  induction N with
  | zero => norm_num [c]
  | succ n ih =>
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left (a := ((n : ℝ)+1)^2) _ (by positivity)
    calc
      _ = ((n : ℝ)+1+1) * (((n : ℝ)+1) * c (n+1))^2 := by ring
      _ = (((n : ℝ)+1+1) * ((n : ℝ)+1/2)^2) * (c n)^2 := by rw [recurrence]; ring
      _ ≤ ((n : ℝ)+1)^3 * (c n)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have : (0 : ℝ) ≤ n := by positivity
        nlinarith
      _ = ((n : ℝ)+1)^2 * (((n : ℝ)+1) * (c n)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sq_nonneg _)


/-- A truncation at index N has a coefficient at most the reciprocal square root of N+1. -/
theorem centralBinom_weight_le (N : ℕ) :
    (N.centralBinom : ℝ) / 4^N ≤ 1 / Real.sqrt ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hN)]
  apply (sq_le_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow, Real.sq_sqrt hN.le, one_pow, mul_comm]
  exact centralBinom_weight_sq_le N

end RandomTriangle
