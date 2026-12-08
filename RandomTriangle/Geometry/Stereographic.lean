module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Denominators in the stereographic calculation for a polytope orientation chamber. -/

namespace RandomTriangle.Polytope

open Complex
open scoped ComplexConjugate

/-- Numerator of a real affine slope form after stereographic substitution. -/
noncomputable def lineForm (c : ℝ) (a z w : ℂ) : ℂ :=
  c * (1 - z*w) + a*z + (conj a)*w

/-- On the anchored segment the real part interpolates between two chamber bounds. -/
theorem lineForm_segment_re (c t : ℝ) (a z : ℂ) :
    2 * (lineForm c a z ((t : ℂ) * conj z)).re =
      (1-t) * c * (1 + normSq z) + (1+t) * (lineForm c a z (conj z)).re := by
  simp [lineForm, Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, Complex.sub_im]
  ring

/-- An interior anchor prevents poles even above a chamber boundary until the endpoint. -/
theorem lineForm_segment_ne_zero {c t : ℝ} (a z : ℂ) (hc : 0 < c)
    (ht : 0 ≤ t) (ht' : t < 1) (hz : 0 ≤ (lineForm c a z (conj z)).re) :
    lineForm c a z ((t : ℂ) * conj z) ≠ 0 := by
  have hpos : 0 < (1-t) * c * (1 + normSq z) :=
    mul_pos (mul_pos (sub_pos.mpr ht') hc) (by linarith [normSq_nonneg z])
  have hnonneg : 0 ≤ (1+t) * (lineForm c a z (conj z)).re :=
    mul_nonneg (by linarith) hz
  have h := lineForm_segment_re c t a z
  intro hzero
  rw [hzero, Complex.zero_re, mul_zero] at h
  linarith

end RandomTriangle.Polytope
