module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Linarith

public section

/-! A distribution-function bound from the binomial cumulative polynomial.
The recursion conditions on the last Bernoulli trial. The index j denotes S < j. -/

namespace RandomTriangle.PolytopeDistribution

open MeasureTheory Set

/-- Cumulative polynomial for fewer than j successes in n Bernoulli trials. -/
def binomialTail (n j : ℕ) (t : ℝ) : ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ)
    (fun k => Nat.casesOn k 0 (fun _ => 1))
    (fun _ tail k => Nat.casesOn k 0 (fun i => (1-t)*tail (i+1) + t*tail i)) n j

private theorem tail_mem (n j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    binomialTail n j t ∈ Icc 0 1 := by
  induction n generalizing j with
  | zero => cases j <;> simp [binomialTail]
  | succ n ih =>
    cases j with
    | zero => simp [binomialTail]
    | succ j =>
      obtain ⟨a,b⟩ := ih (j+1)
      obtain ⟨c,d⟩ := ih j
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) a) (mul_nonneg ht.1 c)
      · change (1-t)*binomialTail n (j+1) t + t*binomialTail n j t ≤ 1
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr b),
          mul_nonneg ht.1 (sub_nonneg.mpr d)]

private theorem tail_count_mono (n j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    binomialTail n j t ≤ binomialTail n (j+1) t := by
  induction n generalizing j with
  | zero => cases j <;> simp [binomialTail]
  | succ n ih =>
    cases j with
    | zero => exact (tail_mem (n+1) 1 ht).1
    | succ j =>
      exact add_le_add (mul_le_mul_of_nonneg_left (ih (j+1)) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (ih j) ht.1)

private theorem tail_antitone (n j : ℕ) {p q : ℝ} (hp : p ∈ Icc 0 1)
    (hq : q ∈ Icc 0 1) (hpq : p ≤ q) : binomialTail n j q ≤ binomialTail n j p := by
  induction n generalizing j with
  | zero => cases j <;> simp [binomialTail]
  | succ n ih =>
    cases j with
    | zero => simp [binomialTail]
    | succ j =>
      calc
        _ ≤ (1-p)*binomialTail n (j+1) q + p*binomialTail n j q := by
          change (1-q)*binomialTail n (j+1) q + q*binomialTail n j q ≤ _
          nlinarith only [mul_nonneg (sub_nonneg.mpr hpq)
            (sub_nonneg.mpr (tail_count_mono n j hq))]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih (j+1)) (sub_nonneg.mpr hp.2))
          (mul_le_mul_of_nonneg_left (ih j) hp.1)

private theorem continuous_tail (n j : ℕ) : Continuous (binomialTail n j) := by
  induction n generalizing j with
  | zero => cases j <;> exact continuous_const
  | succ n ih =>
    cases j with
    | zero => exact continuous_const
    | succ j =>
      exact ((continuous_const.sub continuous_id).mul (ih (j+1))).add
        (continuous_id.mul (ih j))

/-- Comparing a binomial tail on each side of the threshold bounds the CDF of every law
on [0,1]. The executable solves these inequalities for the desired probability. -/
theorem binomial_cdf_enclosure (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ]
    (t : ℝ) (ht : t ∈ Icc 0 1) (n j : ℕ) :
    let F := μ.real {x | (x : ℝ) ≤ t}
    let b := binomialTail n j t
    let M := ∫ x, binomialTail n j (x : ℝ) ∂μ
    F*b ≤ M ∧ M ≤ b + F*(1-b) := by
  let E : Set (Icc (0 : ℝ) 1) := {x | (x : ℝ) ≤ t}
  have hE : MeasurableSet E := measurableSet_le measurable_subtype_coe measurable_const
  let b := binomialTail n j t
  have hG : Integrable (fun x : Icc (0 : ℝ) 1 => binomialTail n j (x : ℝ)) μ :=
    ((continuous_tail n j).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have low (x : Icc (0 : ℝ) 1) :
      E.indicator (fun _ => b) x ≤ binomialTail n j (x : ℝ) := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact tail_antitone n j x.2 ht hx
    · rw [indicator_of_notMem hx]
      exact (tail_mem n j x.2).1
  have high (x : Icc (0 : ℝ) 1) :
      binomialTail n j (x : ℝ) ≤ b + E.indicator (fun _ => 1-b) x := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      linarith [(tail_mem n j x.2).2]
    · rw [indicator_of_notMem hx, add_zero]
      exact tail_antitone n j ht x.2 (le_of_not_ge hx)
  have l := integral_mono ((integrable_const b).indicator hE) hG low
  have r := integral_mono hG ((integrable_const b).add ((integrable_const (1-b)).indicator hE)) high
  rw [integral_indicator_const _ hE] at l
  rw [integral_add' (integrable_const b) ((integrable_const (1-b)).indicator hE),
    integral_indicator_const _ hE, integral_const] at r
  simpa [b, E, smul_eq_mul] using And.intro l r

end RandomTriangle.PolytopeDistribution
