module

public import CubeTriangle.Geometry
public import CubeTriangle.Moments
public import Mathlib.Algebra.BigOperators.Fin

public section

/-! Direct kernel-computable checks of the second area moment. -/

open MeasureTheory
open scoped BigOperators
namespace CubeTriangle

private abbrev Word := List (Fin 9)

/-- A word lists one coordinate index for each factor of a monomial. -/
private noncomputable def wordValue (w : Word) (x : Sample) : ℝ :=
  ∏ i : Fin 9, (x i : ℝ) ^ w.count i

private def wordMoment (w : Word) : ℚ :=
  ((((List.ofFn (fun i : Fin 9 => w.count i + 1)).prod : ℕ) : ℚ))⁻¹

private theorem word_integral (w : Word) :
    (∫ x, wordValue w x ∂cubeMeasure) = (wordMoment w : ℝ) := by
  unfold wordValue
  rw [integral_cube_monomial (fun i => w.count i)]
  rw [wordMoment, Fin.prod_ofFn, Finset.prod_inv_distrib]
  push_cast
  rfl

private theorem word_cons (k : Fin 9) (w : Word) (x : Sample) :
    wordValue (k :: w) x = wordValue w x * (x k : ℝ) := by
  unfold wordValue
  calc
    _ = ∏ i : Fin 9, (x i : ℝ) ^ w.count i * (if k = i then (x i : ℝ) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases he : k = i
      · subst i; simp [pow_succ]
      · simp [List.count_cons_of_ne he, he]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- Arithmetic expressions encode signed sums of coordinate products without a classical
equality test on functions. -/
private inductive Formula where
  | coord (i : Fin 9)
  | add (p q : Formula)
  | sub (p q : Formula)
  | mul (p q : Formula)

private noncomputable def Formula.value : Formula → Sample → ℝ
  | .coord i, x => x i
  | .add p q, x => p.value x + q.value x
  | .sub p q, x => p.value x - q.value x
  | .mul p q, x => p.value x * q.value x

/-- Expand into monomials. A pending factor is recorded by changing the function
which consumes completed words. -/
private def Formula.expand : Formula → (Word → ℚ) → Word → ℚ
  | .coord i, k, w => k (i :: w)
  | .add p q, k, w => p.expand k w + q.expand k w
  | .sub p q, k, w => p.expand k w - q.expand k w
  | .mul p q, k, w => p.expand (q.expand k) w

private theorem Formula.continuous_value (p : Formula) : Continuous p.value := by
  induction p with
  | coord i => exact continuous_subtype_val.comp (continuous_apply i)
  | add p q hp hq => exact hp.add hq
  | sub p q hp hq => exact hp.sub hq
  | mul p q hp hq => exact hp.mul hq

private theorem word_continuous (w : Word) : Continuous (wordValue w) := by
  unfold wordValue
  fun_prop

private theorem expand_sound (p : Formula) (g : Sample → ℝ) (k : Word → ℚ)
    (hg : Continuous g)
    (hk : ∀ w, (∫ x, wordValue w x * g x ∂cubeMeasure) = (k w : ℝ))
    (w : Word) :
    (∫ x, wordValue w x * (p.value x * g x) ∂cubeMeasure) = (p.expand k w : ℝ) := by
  induction p generalizing w g k with
  | coord i =>
    simpa only [Formula.value, Formula.expand, word_cons, mul_assoc] using hk (i :: w)
  | add p q hp hq =>
    simp only [Formula.value, Formula.expand, add_mul, mul_add, Rat.cast_add]
    rw [integral_add (f := fun x => wordValue w x * (p.value x * g x))
      (g := fun x => wordValue w x * (q.value x * g x))
      (integrable_cube_of_continuous ((word_continuous w).mul (p.continuous_value.mul hg)))
      (integrable_cube_of_continuous ((word_continuous w).mul (q.continuous_value.mul hg))),
      hp g k hg hk w, hq g k hg hk w]
  | sub p q hp hq =>
    simp only [Formula.value, Formula.expand, sub_mul, mul_sub, Rat.cast_sub]
    rw [integral_sub (f := fun x => wordValue w x * (p.value x * g x))
      (g := fun x => wordValue w x * (q.value x * g x))
      (integrable_cube_of_continuous ((word_continuous w).mul (p.continuous_value.mul hg)))
      (integrable_cube_of_continuous ((word_continuous w).mul (q.continuous_value.mul hg))),
      hp g k hg hk w, hq g k hg hk w]
  | mul p q hp hq =>
    simpa only [Formula.value, Formula.expand, mul_assoc] using
      hp (fun x => q.value x * g x) (q.expand k) (q.continuous_value.mul hg) (hq g k hg hk) w

private theorem formula_integral (p : Formula) :
    (∫ x, p.value x ∂cubeMeasure) = (p.expand wordMoment [] : ℝ) := by
  simpa [wordValue] using expand_sound p (fun _ => 1) wordMoment continuous_const
    (fun w => by simpa using word_integral w) []

private def detFormula (a u b v c w : Fin 9) : Formula :=
  let pair (i j : Fin 9) := Formula.mul (.coord i) (.coord j)
  .sub (.add (.add (pair b w) (pair a v)) (pair c u))
       (.add (.add (pair b u) (pair a w)) (pair c v))

private theorem det_value (a u b v c w : Fin 9) (x : Sample) :
    (detFormula a u b v c w).value x =
      planarDet (x a : ℝ) (x u : ℝ) (x b : ℝ) (x v : ℝ) (x c : ℝ) (x w : ℝ) := by
  simp only [detFormula, Formula.value, planarDet]
  ring

private def crossSquares : Formula :=
  let p := detFormula 1 2 4 5 7 8
  let q := detFormula 2 0 5 3 8 6
  let r := detFormula 0 1 3 4 6 7
  .add (.add (.mul p p) (.mul q q)) (.mul r r)

private theorem cross_value (x : Sample) :
    crossSquares.value x = minorSquares (fun i => (x i : ℝ)) := by
  simp only [crossSquares, Formula.value, det_value, minorSquares, pow_two]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem second_check : crossSquares.expand wordMoment [] = 1/8 := by decide +kernel

theorem second_area_moment :
    (∫ x : Sample, triangleArea (fun i => (x i : ℝ)) ^ 2 ∂cubeMeasure) = 1/32 := by
  simp_rw [triangleArea_sq, areaSq, ← cross_value]
  rw [integral_const_mul, formula_integral, second_check]
  norm_num

end CubeTriangle
