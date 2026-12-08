module

public import RandomTriangle.Cube.ExplicitMoments
public import RandomTriangle.Cube.Mean
public import RandomTriangle.Geometry.CrossProduct
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Expected triangle area under axis scalings of the unit cube. -/
noncomputable section
open MeasureTheory Matrix

namespace RandomTriangle

/-- Stretch each of the three vertices by the diagonal map with entries `a,b,c`. -/
def boxCoordinates (a b c : ℝ) (x : Sample) (i : Fin 9) : ℝ :=
  ![a, b, c] ((finProdFinEquiv (m := 3) (n := 3)).symm i).2 * (x i : ℝ)

/-- Mean Euclidean area for independent uniform points in the box with the given side lengths. -/
def boxMeanArea (a b c : ℝ) : ℝ :=
  ∫ x : Sample, triangleArea (boxCoordinates a b c x) ∂cubeMeasure

private def nx (x : Sample) : ℝ := planarDet (x 1 : ℝ) (x 2) (x 4) (x 5) (x 7) (x 8)
private def ny (x : Sample) : ℝ := planarDet (x 2 : ℝ) (x 0) (x 5) (x 3) (x 8) (x 6)
private def nz (x : Sample) : ℝ := planarDet (x 0 : ℝ) (x 1) (x 3) (x 4) (x 6) (x 7)

private def weighted (u v w : ℝ) (x : Sample) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u * nx x, v * ny x, w * nz x]

private def halfNorm (u v w : ℝ) (x : Sample) := ‖weighted u v w x‖ / 2

private theorem halfNorm_sq (u v w : ℝ) (x : Sample) :
    halfNorm u v w x ^ 2 =
      ((u * nx x)^2 + (v * ny x)^2 + (w * nz x)^2) / 4 := by
  rw [halfNorm, div_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  norm_num [weighted]

private theorem halfNorm_nonneg (u v w : ℝ) (x : Sample) : 0 ≤ halfNorm u v w x := by
  unfold halfNorm
  positivity

private theorem area_stretch (a b c : ℝ) (x : Sample) :
    triangleArea (boxCoordinates a b c x) = halfNorm (b*c) (c*a) (a*b) x := by
  apply (sq_eq_sq₀ (show 0 ≤ triangleArea _ from Real.sqrt_nonneg _) (halfNorm_nonneg _ _ _ _)).mp
  rw [triangleArea_sq, halfNorm_sq, areaSq, minorSquares]
  change (1/4 : ℝ) *
    (planarDet (b * x 1) (c * x 2) (b * x 4) (c * x 5) (b * x 7) (c * x 8) ^ 2 +
     planarDet (c * x 2) (a * x 0) (c * x 5) (a * x 3) (c * x 8) (a * x 6) ^ 2 +
     planarDet (a * x 0) (b * x 1) (a * x 3) (b * x 4) (a * x 6) (b * x 7) ^ 2) = _
  unfold nx ny nz planarDet
  ring

private theorem halfNorm_cont (u v w : ℝ) : Continuous (halfNorm u v w) := by
  have eq_sqrt (x : Sample) : halfNorm u v w x =
      Real.sqrt (((u * nx x)^2 + (v * ny x)^2 + (w * nz x)^2) / 4) := by
    rw [← halfNorm_sq, Real.sqrt_sq (halfNorm_nonneg _ _ _ _)]
  simp_rw [funext eq_sqrt]
  unfold nx ny nz planarDet
  fun_prop

private noncomputable def cyc : Fin 9 ≃ Fin 9 :=
  (finProdFinEquiv (m := 3) (n := 3)).symm.trans
    (((Equiv.refl (Fin 3)).prodCongr (Equiv.addRight (1 : Fin 3))).trans finProdFinEquiv)

private theorem cycle_integral (f : Sample → ℝ) :
    (∫ x : Sample, f (fun i => x (cyc i)) ∂cubeMeasure) = ∫ x, f x ∂cubeMeasure := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 9 => unitInterval) cyc.symm
  have h : MeasurePreserving e cubeMeasure cubeMeasure :=
    measurePreserving_piCongrLeft (fun _ : Fin 9 => (volume : Measure unitInterval)) cyc.symm
  convert h.integral_comp' f using 1
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  funext i
  simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

private theorem cycle_halfNorm (u v w : ℝ) (x : Sample) :
    halfNorm u v w (fun i => x (cyc i)) = halfNorm w u v x := by
  apply (sq_eq_sq₀ (halfNorm_nonneg _ _ _ _) (halfNorm_nonneg _ _ _ _)).mp
  rw [halfNorm_sq, halfNorm_sq]
  change ((u * ny x)^2 + (v * nz x)^2 + (w * nx x)^2)/4 = _
  ring

private theorem cyclic_mean (u v w : ℝ) :
    (∫ x, halfNorm w u v x ∂cubeMeasure) = ∫ x, halfNorm u v w x ∂cubeMeasure := by
  simpa only [cycle_halfNorm] using cycle_integral (halfNorm u v w)

private theorem halfNorm_three (u v w : ℝ) (hs : 0 ≤ u+v+w) (x : Sample) :
    (u+v+w) * halfNorm 1 1 1 x ≤
      halfNorm u v w x + halfNorm w u v x + halfNorm v w u x := by
  have hv : (u+v+w) • weighted 1 1 1 x =
      weighted u v w x + weighted w u v x + weighted v w u x := by
    ext i
    fin_cases i <;> simp [weighted] <;> ring
  have h := (norm_add_le (weighted u v w x + weighted w u v x) (weighted v w u x)).trans
    (add_le_add_left (norm_add_le (weighted u v w x) (weighted w u v x)) _)
  rw [← hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs] at h
  unfold halfNorm
  linarith

private theorem triangleArea_unit (x : Sample) : triangleArea (fun i => (x i : ℝ)) =
    halfNorm 1 1 1 x := by
  have h : boxCoordinates 1 1 1 x = fun i => (x i : ℝ) := by
    funext i
    fin_cases i <;> change 1 * _ = _ <;> exact one_mul _
  simpa [h] using area_stretch 1 1 1 x

/-- Lower bound in terms of the box surface area, sharp at every cube. -/
theorem boxMeanArea_surface_lower (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (b*c+c*a+a*b)/3 * meanArea ≤ boxMeanArea a b c := by
  let I (u v w : ℝ) := ∫ x, halfNorm u v w x ∂cubeMeasure
  have hI (u v w : ℝ) := integrable_cube_of_continuous (halfNorm_cont u v w)
  have h := integral_mono (μ := cubeMeasure)
    ((hI 1 1 1).const_mul (b*c+c*a+a*b)) (((hI (b*c) (c*a) (a*b)).add
    (hI (a*b) (b*c) (c*a))).add (hI (c*a) (a*b) (b*c)))
    (halfNorm_three (b*c) (c*a) (a*b) (by positivity))
  rw [integral_const_mul, integral_add' ((hI _ _ _).add (hI _ _ _)) (hI _ _ _),
    integral_add' (hI _ _ _) (hI _ _ _)] at h
  change (b*c+c*a+a*b) * I 1 1 1 ≤ (I (b*c) (c*a) (a*b) + I (a*b) (b*c) (c*a)) + I (c*a) (a*b) (b*c) at h
  have h1 : I (a*b) (b*c) (c*a) = I (b*c) (c*a) (a*b) := cyclic_mean _ _ _
  have h2 : I (c*a) (a*b) (b*c) = I (a*b) (b*c) (c*a) := cyclic_mean _ _ _
  rw [h2, h1] at h
  unfold meanArea boxMeanArea
  simp_rw [triangleArea_unit, area_stretch]
  change _ * I 1 1 1 ≤ I (b*c) (c*a) (a*b)
  linarith

/-- Scaling all three edges of a cube multiplies its mean triangle area by the square scale. -/
theorem boxMeanArea_cube (t : ℝ) : boxMeanArea t t t = t^2 * meanArea := by
  have sc (x : Sample) : weighted (t*t) (t*t) (t*t) x = (t*t) • weighted 1 1 1 x := by
    ext i
    fin_cases i <;> simp [weighted]
  unfold boxMeanArea meanArea
  simp_rw [area_stretch, triangleArea_unit]
  unfold halfNorm
  simp_rw [sc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg t)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem cube_mean_pos : 0 < meanArea := by
  let f (x : Sample) := triangleArea (fun i => (x i : ℝ))
  have hc : Continuous f := triangleArea_continuous.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  have h := integral_mono (μ := cubeMeasure) (integrable_cube_of_continuous (hc.pow 2))
    (integrable_cube_of_continuous hc) (f := fun x => f x ^ 2) (g := f) (fun x => by
      have h₀ : 0 ≤ f x := Real.sqrt_nonneg _
      have h₂ : f x ^ 2 ≤ 3/4 := (triangleArea_sq _).trans_le
        (areaSq_mem _ (fun i => (x i).property)).2
      have h₁ : f x ≤ 1 := by nlinarith
      nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)])
  change (∫ x : Sample, triangleArea (fun i => (x i : ℝ)) ^ 2 ∂cubeMeasure) ≤ meanArea at h
  rw [second_area_moment] at h
  linarith

private theorem three_amgm {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x*y*z = 1) : 3 ≤ x+y+z ∧ (x+y+z = 3 → x = 1 ∧ y = 1 ∧ z = 1) := by
  have hlog := congrArg Real.log hprod
  rw [Real.log_mul (mul_pos hx hy).ne' hz.ne', Real.log_mul hx.ne' hy.ne', Real.log_one] at hlog
  have h₁ := Real.log_le_sub_one_of_pos hx
  have h₂ := Real.log_le_sub_one_of_pos hy
  have h₃ := Real.log_le_sub_one_of_pos hz
  refine ⟨by linarith, fun heq => ⟨?_, ?_, ?_⟩⟩
  · by_contra h
    linarith [Real.log_lt_sub_one_of_pos hx h]
  · by_contra h
    linarith [Real.log_lt_sub_one_of_pos hy h]
  · by_contra h
    linarith [Real.log_lt_sub_one_of_pos hz h]

/-- Among positive rectangular boxes with the volume of the side-`t` cube,
the cube uniquely minimizes mean area. -/
theorem boxMeanArea_fixed_volume (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 0 < t) (hvol : a*b*c = t^3) :
    boxMeanArea t t t ≤ boxMeanArea a b c ∧
    (boxMeanArea a b c = boxMeanArea t t t ↔ a=t ∧ b=t ∧ c=t) := by
  have ht₂ : 0 < t^2 := by positivity
  have hp : (b*c / t^2) * (c*a / t^2) * (a*b / t^2) = 1 := by
    field_simp
    linear_combination (a*b*c + t^3) * hvol
  have ham := three_amgm (x := b*c/t^2) (y := c*a/t^2) (z := a*b/t^2)
    (by positivity) (by positivity) (by positivity) hp
  rw [← add_div, ← add_div] at ham
  have hs : 3 * t^2 ≤ b*c + c*a + a*b := (le_div_iff₀ ht₂).mp ham.1
  have hlo := boxMeanArea_surface_lower a b c ha.le hb.le hc.le
  have hcpos := cube_mean_pos
  have hbound : t^2 * meanArea ≤ (b*c + c*a + a*b)/3 * meanArea :=
    mul_le_mul_of_nonneg_right (by linarith only [hs]) hcpos.le
  refine ⟨(boxMeanArea_cube t).trans_le (hbound.trans hlo), ⟨fun heq => ?_, ?_⟩⟩
  · rw [boxMeanArea_cube] at heq
    have hsurf : (b*c+c*a+a*b)/3 = t^2 :=
      le_antisymm ((mul_le_mul_iff_left₀ hcpos).mp (hlo.trans_eq heq)) (by linarith only [hs])
    have hratio : (b*c+c*a+a*b)/t^2 = 3 := (div_eq_iff ht₂.ne').mpr (by linarith only [hsurf])
    obtain ⟨hx,hy,hz⟩ := ham.2 hratio
    rw [div_eq_one_iff_eq ht₂.ne'] at hx hy hz
    have hab : a = b := mul_left_cancel₀ hc.ne' (by linarith only [hx,hy])
    have hbc : b = c := mul_left_cancel₀ ha.ne' (by nlinarith only [hy,hz])
    subst b
    subst c
    have hAt : a = t := (pow_left_inj₀ ha.le ht.le (by decide : 3 ≠ 0)).mp (by linarith only [hvol])
    exact ⟨hAt,hAt,hAt⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private theorem halfNorm_three_upper (u v w : ℝ) (x : Sample) :
    halfNorm u v w x + halfNorm w u v x + halfNorm v w u x ≤
      (3 * Real.sqrt ((u^2+v^2+w^2)/3)) * halfNorm 1 1 1 x := by
  let A := halfNorm u v w x
  let B := halfNorm w u v x
  let C := halfNorm v w u x
  have hCS : (A+B+C)^2 ≤ 3*(A^2+B^2+C^2) := by
    nlinarith [sq_nonneg (A-B), sq_nonneg (A-C), sq_nonneg (B-C)]
  apply (sq_le_sq₀ (add_nonneg (add_nonneg (halfNorm_nonneg ..) (halfNorm_nonneg ..))
    (halfNorm_nonneg ..)) (mul_nonneg (by positivity) (halfNorm_nonneg ..))).mp
  apply hCS.trans
  dsimp only [A,B,C]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  simp only [halfNorm_sq]
  linarith only

/-- The root mean square of the three face areas gives the complementary upper bound. -/
theorem boxMeanArea_surface_upper (a b c : ℝ) : boxMeanArea a b c ≤
    Real.sqrt (((b*c)^2+(c*a)^2+(a*b)^2)/3) * meanArea := by
  let I (u v w : ℝ) := ∫ x, halfNorm u v w x ∂cubeMeasure
  have hI (u v w : ℝ) := integrable_cube_of_continuous (halfNorm_cont u v w)
  have h := integral_mono (μ := cubeMeasure) (((hI (b*c) (c*a) (a*b)).add
    (hI (a*b) (b*c) (c*a))).add (hI (c*a) (a*b) (b*c)))
    ((hI 1 1 1).const_mul _) (halfNorm_three_upper (b*c) (c*a) (a*b))
  rw [integral_add' ((hI _ _ _).add (hI _ _ _)) (hI _ _ _),
    integral_add' (hI _ _ _) (hI _ _ _), integral_const_mul] at h
  change (I (b*c) (c*a) (a*b) + I (a*b) (b*c) (c*a)) + I (c*a) (a*b) (b*c) ≤
    (3 * Real.sqrt (((b*c)^2+(c*a)^2+(a*b)^2)/3)) * I 1 1 1 at h
  have h1 : I (a*b) (b*c) (c*a) = I (b*c) (c*a) (a*b) := cyclic_mean _ _ _
  have h2 : I (c*a) (a*b) (b*c) = I (a*b) (b*c) (c*a) := cyclic_mean _ _ _
  rw [h2, h1] at h
  unfold boxMeanArea meanArea
  simp_rw [triangleArea_unit, area_stretch]
  change I (b*c) (c*a) (a*b) ≤ _ * I 1 1 1
  linarith only [h]

end RandomTriangle
