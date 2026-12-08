module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! Integration of rational polynomials over nine independent uniform coordinates. -/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace RandomTriangle

/-- Three cube points, with the coordinates of each point stored consecutively. -/
abbrev Sample := Fin 9 → unitInterval

/-- The product of nine copies of Lebesgue probability measure on the unit interval. -/
def cubeMeasure : Measure Sample :=
  Measure.pi (fun _ : Fin 9 => (volume : Measure unitInterval))

instance : IsProbabilityMeasure cubeMeasure := by
  unfold cubeMeasure
  infer_instance

/-- The rational moment functional. Its inputs are the actual monomials and coefficients
of the polynomial and its definition only uses finite sums, finite products and rational arithmetic. -/
def cubeMoment (p : MvPolynomial (Fin 9) ℚ) : ℚ :=
  ∑ d ∈ p.support, p.coeff d * ∏ i : Fin 9, ((d i : ℚ) + 1)⁻¹

theorem integrable_cube_of_continuous {f : Sample → ℝ} (hf : Continuous f) :
    Integrable f cubeMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_unitInterval_pow (k : ℕ) :
    (∫ t : unitInterval, (t : ℝ) ^ k) = ((k : ℝ) + 1)⁻¹ := by
  calc
    _ = ∫ t in Set.Icc (0 : ℝ) 1, t ^ k :=
      integral_subtype measurableSet_Icc (fun t : ℝ => t ^ k)
    _ = ∫ t in Set.Ioc (0 : ℝ) 1, t ^ k := integral_Icc_eq_integral_Ioc
    _ = ∫ t in (0 : ℝ)..1, t ^ k := (intervalIntegral.integral_of_le zero_le_one).symm
    _ = _ := by simp [integral_pow, one_div]

theorem integral_cube_monomial (d : Fin 9 → ℕ) :
    (∫ x : Sample, ∏ i : Fin 9, (x i : ℝ) ^ d i ∂cubeMeasure) =
      ∏ i : Fin 9, ((d i : ℝ) + 1)⁻¹ := by
  calc
    _ = ∏ i : Fin 9, ∫ t : unitInterval, (t : ℝ) ^ d i :=
      integral_fintype_prod_eq_prod (μ := fun _ : Fin 9 => (volume : Measure unitInterval))
        (fun (i : Fin 9) (t : unitInterval) => (t : ℝ) ^ d i)
    _ = _ := by simp_rw [integral_unitInterval_pow]

/-- Exact integration of every rational polynomial under the uniform cube law. -/
theorem integral_eval_cube (p : MvPolynomial (Fin 9) ℚ) :
    (∫ x : Sample, MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => (x i : ℝ)) p ∂cubeMeasure) =
      (cubeMoment p : ℝ) := by
  classical
  change _ = (algebraMap ℚ ℝ) (cubeMoment p)
  have hInt (d : Fin 9 →₀ ℕ) :
      Integrable (fun x : Sample => (algebraMap ℚ ℝ) (p.coeff d) *
        ∏ i : Fin 9, (x i : ℝ) ^ d i) cubeMeasure :=
    integrable_cube_of_continuous (by fun_prop)
  simp_rw [MvPolynomial.eval₂_eq']
  rw [integral_finsetSum p.support (fun d _ => hInt d)]
  simp only [integral_const_mul, integral_cube_monomial, cubeMoment, map_sum, map_mul, map_prod,
    map_inv₀, map_add, map_natCast, map_one]

end RandomTriangle
