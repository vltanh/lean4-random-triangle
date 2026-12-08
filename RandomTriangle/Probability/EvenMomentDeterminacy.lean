module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Linarith

public section

/-! Bounded nonnegative random areas are determined by their even moments. -/

namespace RandomTriangle

open MeasureTheory Set

/-- The even moments determine the entire probability law of any nonnegative area bounded
by s. The type of each measure records its support. -/
theorem areaLaw_eq_of_even_moments (s : ℝ) (hs : 0 ≤ s)
    (μ ν : Measure (Icc (0 : ℝ) s)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ j : ℕ, (∫ x, (x : ℝ)^(2*j) ∂μ) = ∫ x, (x : ℝ)^(2*j) ∂ν) :
    μ = ν := by
  let X := Icc (0 : ℝ) s
  have hint (m : Measure X) [IsProbabilityMeasure m] (p : Polynomial ℝ) :
      Integrable (fun x : X => p.eval ((x : ℝ)^2)) m :=
    (p.continuous.comp (continuous_subtype_val.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoly (p : Polynomial ℝ) :
      (∫ x, p.eval ((x : ℝ)^2) ∂μ) = ∫ x, p.eval ((x : ℝ)^2) ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      exact (integral_add (hint μ p) (hint μ q)).trans <|
        (congrArg₂ (· + ·) hp hq).trans (integral_add (hint ν p) (hint ν q)).symm
    | monomial n c =>
      simp only [Polynomial.eval_monomial, ← pow_mul, integral_const_mul, hm]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra hne
  let d := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  let rootMap : C(Icc (0 : ℝ) (s^2), X) :=
    ⟨fun y => ⟨Real.sqrt (y : ℝ), Real.sqrt_nonneg _, (Real.sqrt_le_left hs).mpr y.2.2⟩,
      (Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _⟩
  let g := f.toContinuousMap.comp rootMap
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap _ _ g (d/3) (by linarith)
  have approx (x : X) : |p.eval ((x : ℝ)^2) - f x| ≤ d/3 := by
    let y : Icc (0 : ℝ) (s^2) := ⟨(x : ℝ)^2, sq_nonneg _, pow_le_pow_left₀ x.2.1 x.2.2 2⟩
    have he : rootMap y = x := Subtype.ext (Real.sqrt_sq x.2.1)
    have h := (ContinuousMap.norm_lt_iff _ (show 0 < d/3 by linarith)).mp hp y
    change |p.eval ((x : ℝ)^2) - f (rootMap y)| < d/3 at h
    rw [he] at h
    exact h.le
  have estimate (m : Measure X) [IsProbabilityMeasure m] :
      |(∫ x, p.eval ((x : ℝ)^2) ∂m) - ∫ x, f x ∂m| ≤ d/3 := by
    have h := norm_integral_le_of_norm_le_const (μ := m)
      (f := fun x : X => p.eval ((x : ℝ)^2) - f x) (C := d/3)
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using approx x)
    rw [integral_sub (hint m p) (f.integrable _)] at h
    simpa using h
  have hμ := estimate μ
  have hν := estimate ν
  rw [← hpoly] at hν
  have triangle := abs_sub_le (∫ x, f x ∂μ) (∫ x, p.eval ((x : ℝ)^2) ∂μ) (∫ x, f x ∂ν)
  rw [abs_sub_comm (∫ x, f x ∂μ) (∫ x, p.eval ((x : ℝ)^2) ∂μ)] at triangle
  change d ≤ _ at triangle
  linarith

end RandomTriangle
