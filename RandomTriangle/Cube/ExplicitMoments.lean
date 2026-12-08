module

public import RandomTriangle.Geometry.Area
public import RandomTriangle.Cube.Moments
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

public section

/-! Direct kernel-computable checks of the second and fourth area moments. -/

open MeasureTheory
open scoped BigOperators
namespace RandomTriangle

/-- Exponents of the Cartesian coordinates of vertices A, B and C. Fixed fields keep
the closed rational calculations small during kernel replay. -/
private structure Exponents where
  ax : ℕ := 0
  ay : ℕ := 0
  az : ℕ := 0
  bx : ℕ := 0
  byExp : ℕ := 0
  bz : ℕ := 0
  cx : ℕ := 0
  cy : ℕ := 0
  cz : ℕ := 0

private def increment (i : Fin 9) (w : Exponents) : Exponents :=
  match i.val with
  | 0 => { w with ax := w.ax + 1 }
  | 1 => { w with ay := w.ay + 1 }
  | 2 => { w with az := w.az + 1 }
  | 3 => { w with bx := w.bx + 1 }
  | 4 => { w with byExp := w.byExp + 1 }
  | 5 => { w with bz := w.bz + 1 }
  | 6 => { w with cx := w.cx + 1 }
  | 7 => { w with cy := w.cy + 1 }
  | _ => { w with cz := w.cz + 1 }

private def monomialMoment (w : Exponents) : ℚ :=
  ((((w.ax + 1) * (w.ay + 1) * (w.az + 1) * (w.bx + 1) * (w.byExp + 1) *
     (w.bz + 1) * (w.cx + 1) * (w.cy + 1) * (w.cz + 1) : ℕ) : ℚ))⁻¹

private def Exponents.get (w : Exponents) (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => w.ax
  | 1 => w.ay
  | 2 => w.az
  | 3 => w.bx
  | 4 => w.byExp
  | 5 => w.bz
  | 6 => w.cx
  | 7 => w.cy
  | _ => w.cz

private theorem get_increment (w : Exponents) (k i : Fin 9) :
    (increment k w).get i = w.get i + (if k = i then 1 else 0) := by
  fin_cases k <;> fin_cases i <;> rfl

@[simp] private theorem empty_get (i : Fin 9) : ({} : Exponents).get i = 0 := by
  fin_cases i <;> rfl

private noncomputable def monomialValue (w : Exponents) (x : Sample) : ℝ :=
  ∏ i : Fin 9, (x i : ℝ) ^ w.get i

private theorem monomial_integral (w : Exponents) :
    (∫ x, monomialValue w x ∂cubeMeasure) = (monomialMoment w : ℝ) := by
  unfold monomialValue
  rw [integral_cube_monomial w.get, monomialMoment, Finset.prod_inv_distrib]
  push_cast
  congr 1
  simp [Fin.prod_univ_succ, Exponents.get]
  ring

private theorem monomial_increment (k : Fin 9) (w : Exponents) (x : Sample) :
    monomialValue (increment k w) x = monomialValue w x * (x k : ℝ) := by
  unfold monomialValue
  calc
    _ = ∏ i : Fin 9, (x i : ℝ) ^ w.get i * (if k = i then (x i : ℝ) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases he : k = i
      · subst i; simp [get_increment, pow_succ]
      · simp [get_increment, he]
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
which consumes completed exponent vectors. -/
private def Formula.expand : Formula → (Exponents → ℚ) → Exponents → ℚ
  | .coord i, k, w => k (increment i w)
  | .add p q, k, w => p.expand k w + q.expand k w
  | .sub p q, k, w => p.expand k w - q.expand k w
  | .mul p q, k, w => p.expand (q.expand k) w

private theorem Formula.continuous_value (p : Formula) : Continuous p.value := by
  induction p with
  | coord i => exact continuous_subtype_val.comp (continuous_apply i)
  | add p q hp hq => exact hp.add hq
  | sub p q hp hq => exact hp.sub hq
  | mul p q hp hq => exact hp.mul hq

private theorem monomial_continuous (w : Exponents) : Continuous (monomialValue w) := by
  unfold monomialValue
  fun_prop

private theorem expand_sound (p : Formula) (g : Sample → ℝ) (k : Exponents → ℚ)
    (hg : Continuous g)
    (hk : ∀ w, (∫ x, monomialValue w x * g x ∂cubeMeasure) = (k w : ℝ))
    (w : Exponents) :
    (∫ x, monomialValue w x * (p.value x * g x) ∂cubeMeasure) = (p.expand k w : ℝ) := by
  induction p generalizing w g k with
  | coord i =>
    simpa only [Formula.value, Formula.expand, monomial_increment, mul_assoc] using hk (increment i w)
  | add p q hp hq =>
    simp only [Formula.value, Formula.expand, add_mul, mul_add, Rat.cast_add]
    rw [integral_add (f := fun x => monomialValue w x * (p.value x * g x))
      (g := fun x => monomialValue w x * (q.value x * g x))
      (integrable_cube_of_continuous ((monomial_continuous w).mul (p.continuous_value.mul hg)))
      (integrable_cube_of_continuous ((monomial_continuous w).mul (q.continuous_value.mul hg))),
      hp g k hg hk w, hq g k hg hk w]
  | sub p q hp hq =>
    simp only [Formula.value, Formula.expand, sub_mul, mul_sub, Rat.cast_sub]
    rw [integral_sub (f := fun x => monomialValue w x * (p.value x * g x))
      (g := fun x => monomialValue w x * (q.value x * g x))
      (integrable_cube_of_continuous ((monomial_continuous w).mul (p.continuous_value.mul hg)))
      (integrable_cube_of_continuous ((monomial_continuous w).mul (q.continuous_value.mul hg))),
      hp g k hg hk w, hq g k hg hk w]
  | mul p q hp hq =>
    simpa only [Formula.value, Formula.expand, mul_assoc] using
      hp (fun x => q.value x * g x) (q.expand k) (q.continuous_value.mul hg) (hq g k hg hk) w

private theorem formula_integral (p : Formula) :
    (∫ x, p.value x ∂cubeMeasure) = (p.expand monomialMoment {} : ℝ) := by
  simpa [monomialValue] using expand_sound p (fun _ => 1) monomialMoment continuous_const
    (fun w => by simpa using monomial_integral w) {}

private def detFormula (a u b v c w : Fin 9) : Formula :=
  let pair (i j : Fin 9) := Formula.mul (.coord i) (.coord j)
  .sub (.add (.add (pair b w) (pair a v)) (pair c u))
       (.add (.add (pair b u) (pair a w)) (pair c v))

private theorem det_value (a u b v c w : Fin 9) (x : Sample) :
    (detFormula a u b v c w).value x =
      planarDet (x a : ℝ) (x u : ℝ) (x b : ℝ) (x v : ℝ) (x c : ℝ) (x w : ℝ) := by
  simp only [detFormula, Formula.value, planarDet]
  ring

private def projX : Formula := let d := detFormula 1 2 4 5 7 8; .mul d d
private def projY : Formula := let d := detFormula 2 0 5 3 8 6; .mul d d
private def projZ : Formula := let d := detFormula 0 1 3 4 6 7; .mul d d

private def crossSquares : Formula := .add (.add projX projY) projZ

private theorem cross_value (x : Sample) :
    crossSquares.value x = minorSquares (fun i => (x i : ℝ)) := by
  simp only [crossSquares, projX, projY, projZ, Formula.value, det_value, minorSquares, pow_two]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem second_check : crossSquares.expand monomialMoment {} = 1/8 := by decide +kernel

private theorem expand_additive (p : Formula) (k l : Exponents → ℚ) (w : Exponents) :
    p.expand (fun v => k v + l v) w = p.expand k w + p.expand l w := by
  induction p generalizing k l w with
  | coord i => rfl
  | add p q hp hq => simp only [Formula.expand, hp, hq]; ring
  | sub p q hp hq => simp only [Formula.expand, hp, hq]; ring
  | mul p q hp hq =>
    change p.expand (q.expand (fun v => k v + l v)) w = _
    rw [show q.expand (fun v => k v + l v) = fun v => q.expand k v + q.expand l v by
      funext v; exact hq k l v]
    exact hp _ _ w

private theorem square_expansion (a b c : Formula) (k : Exponents → ℚ) (w : Exponents) :
    (Formula.mul (.add (.add a b) c) (.add (.add a b) c)).expand k w =
      ((Formula.mul a a).expand k w + (Formula.mul a b).expand k w + (Formula.mul a c).expand k w) +
      ((Formula.mul b a).expand k w + (Formula.mul b b).expand k w + (Formula.mul b c).expand k w) +
      ((Formula.mul c a).expand k w + (Formula.mul c b).expand k w + (Formula.mul c c).expand k w) := by
  have h (t : Formula) :
      t.expand ((Formula.add (.add a b) c).expand k) w =
        (Formula.mul t a).expand k w + (Formula.mul t b).expand k w + (Formula.mul t c).expand k w := by
    change t.expand (fun v => (a.expand k v + b.expand k v) + c.expand k v) w = _
    rw [expand_additive, expand_additive]
    rfl
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h a) (h b)) (h c)

-- D_i is the doubled projected area for axis i. Check E[D_i² D_j²]
-- one ordered pair at a time to bound the memory used by kernel reduction.
section ProjectionPairCertificates

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private theorem checkXX : (Formula.mul projX projX).expand monomialMoment {} = 1/150 := by
  decide +kernel

private theorem checkXY : (Formula.mul projX projY).expand monomialMoment {} = 1/360 := by
  decide +kernel

private theorem checkXZ : (Formula.mul projX projZ).expand monomialMoment {} = 1/360 := by
  decide +kernel

private theorem checkYX : (Formula.mul projY projX).expand monomialMoment {} = 1/360 := by
  decide +kernel

private theorem checkYY : (Formula.mul projY projY).expand monomialMoment {} = 1/150 := by
  decide +kernel

private theorem checkYZ : (Formula.mul projY projZ).expand monomialMoment {} = 1/360 := by
  decide +kernel

private theorem checkZX : (Formula.mul projZ projX).expand monomialMoment {} = 1/360 := by
  decide +kernel

private theorem checkZY : (Formula.mul projZ projY).expand monomialMoment {} = 1/360 := by
  decide +kernel

private theorem checkZZ : (Formula.mul projZ projZ).expand monomialMoment {} = 1/150 := by
  decide +kernel

end ProjectionPairCertificates

private theorem fourth_check : (Formula.mul crossSquares crossSquares).expand monomialMoment {} = 11/300 := by
  rw [crossSquares, square_expansion, checkXX, checkXY, checkXZ,
    checkYX, checkYY, checkYZ, checkZX, checkZY, checkZZ]
  norm_num

theorem second_area_moment :
    (∫ x : Sample, triangleArea (fun i => (x i : ℝ)) ^ 2 ∂cubeMeasure) = 1/32 := by
  simp_rw [triangleArea_sq, areaSq, ← cross_value]
  rw [integral_const_mul, formula_integral, second_check]
  norm_num

theorem fourth_area_moment :
    (∫ x : Sample, triangleArea (fun i => (x i : ℝ)) ^ 4 ∂cubeMeasure) = 11/4800 := by
  have h (x : Sample) : triangleArea (fun i => (x i : ℝ)) ^ 4 =
      (1/16 : ℝ) * (Formula.mul crossSquares crossSquares).value x := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, triangleArea_sq, areaSq]
    simp only [Formula.value, cross_value]
    ring
  simp_rw [h]
  rw [integral_const_mul, formula_integral, fourth_check]
  norm_num

end RandomTriangle
