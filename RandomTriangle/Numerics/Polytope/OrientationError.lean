module

public import RandomTriangle.Numerics.Polytope.Orientation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Rat.BigOperators
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace RandomTriangle.PolytopeCubature

open Set MeasureTheory Polynomial
open scoped BigOperators

-- BEGIN SHARED TAYLOR CONDITION

/-- A slice on a unit panel has a midpoint series with geometrically bounded terms.
The local coordinate `2*x-1` ranges from `-1` to `1`. -/
def OrientationTaylor (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ k, |a k| ≤ M * (1 / ((2 : Nat) : ℝ))^k) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, HasSum (fun k => a k * (((2 : Nat) : ℝ)*x-1)^k) (f x)

-- END SHARED TAYLOR CONDITION

private theorem taylor_tail {f : ℝ → ℝ} {M : ℝ} (h : OrientationTaylor f M) (d : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |f x - p.eval x| ≤ M / 2^d := by
  obtain ⟨a, ha, hs⟩ := h
  simp only [Nat.cast_ofNat] at ha hs
  let p : ℝ[X] := ∑ k ∈ Finset.range (d+1), C (a k) * (2*X-1)^k
  refine ⟨p, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    have hlinear : natDegree (2*X-1 : ℝ[X]) ≤ 1 := by
      have hmul : natDegree (2*X : ℝ[X]) ≤ 1 := by
        simpa only [natDegree_ofNat, natDegree_X, zero_add] using (natDegree_mul_le (p := (2 : ℝ[X])) (q := X))
      simpa using natDegree_sub_le_of_le hmul (show natDegree (1 : ℝ[X]) ≤ 1 by simp)
    have hterm := natDegree_C_mul_le (a k) ((2*X-1)^k)
    exact hterm.trans (natDegree_pow_le.trans (by
      have hh := Nat.mul_le_mul_left k hlinear
      simp only [mul_one] at hh
      exact hh.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  · intro x hx
    have hx' : |2*x-1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hM : 0 ≤ M := by simpa using (abs_nonneg (a 0)).trans (ha 0)
    have habs (k : ℕ) : ‖a (k+(d+1)) * (2*x-1)^(k+(d+1))‖ ≤
        M * (1/2 : ℝ)^(k+(d+1)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx')).trans (ha _)
    have hgeo : HasSum (fun k : ℕ => M * (1/2 : ℝ)^(k+(d+1))) (M / 2^d) := by
      convert hasSum_geometric_two.mul_left (M * (1/2 : ℝ)^(d+1)) using 1
      · ext k
        rw [pow_add]
        ring
      · rw [pow_succ, div_pow, one_pow]
        ring
    have hsabs := hgeo.summable.of_nonneg_of_le (fun _ => norm_nonneg _) habs
    have htail := (hasSum_nat_add_iff' (d+1)).2 (hs x hx)
    have hp : p.eval x = ∑ k ∈ Finset.range (d+1), a k * (2*x-1)^k := by simp [p, eval_finsetSum]
    rw [hp, ← Real.norm_eq_abs, ← htail.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsabs).trans ((hsabs.tsum_le_tsum habs hgeo.summable).trans_eq
      hgeo.tsum_eq)

noncomputable def orientationAverage (grid : List (Rat × Nat)) (den : Nat) (f : ℝ → ℝ) : ℝ :=
  (grid.map fun x => (x.2 : ℝ) * f x.1).sum / den

private theorem weighted_sum_norm (grid : List (Rat × Nat)) (f : ℝ → ℝ) (B : ℝ)
    (h : ∀ x ∈ grid, |f (x.1 : ℝ)| ≤ B) :
    |(grid.map fun x => (x.2 : ℝ) * f x.1).sum| ≤
      (grid.map fun x => (x.2 : ℝ)).sum * B := by
  induction grid with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ (ih fun y hy => h y (List.mem_cons_of_mem _ hy)))
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h x (by simp)) (Nat.cast_nonneg _)

private theorem average_sub (grid : List (Rat × Nat)) (den : Nat) (f g : ℝ → ℝ) :
    orientationAverage grid den f - orientationAverage grid den g =
      orientationAverage grid den (fun x => f x - g x) := by
  unfold orientationAverage
  rw [← sub_div]
  congr 1
  induction grid with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, mul_sub]
    simp only [mul_sub] at ih
    linarith only [ih]

private theorem average_norm (grid : List (Rat × Nat)) (den : Nat) (hden : 0 < den)
    (hmass : (grid.map fun x => (x.2 : ℝ)).sum = (den : ℝ)) (f : ℝ → ℝ) (B : ℝ)
    (h : ∀ x ∈ grid, |f (x.1 : ℝ)| ≤ B) : |orientationAverage grid den f| ≤ B := by
  unfold orientationAverage
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg den : (0 : ℝ) ≤ den)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hden : (0 : ℝ) < den)).2
  rw [mul_comm, ← hmass]
  exact weighted_sum_norm grid f B h

private theorem rule_mass {rule : OrientationRule} {d : ℕ} (h : rule.valid d) :
    (rule.nodes.map fun x => (x.2 : ℝ)).sum = (rule.denominator : ℝ) := by
  have hzero := h.2.2.2 0 (Nat.zero_le d)
  simp only [pow_zero, mul_one, Nat.zero_add, Nat.cast_one, div_one] at hzero
  simpa [Rat.cast_list_sum, List.map_map, Function.comp_def] using
    congrArg (fun q : Rat => (q : ℝ)) hzero

private theorem rule_poly {rule : OrientationRule} {d : ℕ} (h : rule.valid d)
    (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    orientationAverage rule.nodes rule.denominator p.eval = ∫ x in (0 : ℝ)..1, p.eval x := by
  have hrep (x : ℝ) : p.eval x = ∑ k ∈ Finset.range (d+1), p.coeff k * x^k := by
    conv_lhs => rw [p.as_sum_range' _ (Nat.lt_succ_iff.mpr hp)]
    simp [eval_finsetSum]
  have hs : (rule.nodes.map fun x => (x.2 : ℝ) *
      (∑ k ∈ Finset.range (d+1), p.coeff k * (x.1 : ℝ)^k)).sum =
      ∑ k ∈ Finset.range (d+1), p.coeff k *
        (rule.nodes.map fun x => (x.2 : ℝ) * (x.1 : ℝ)^k).sum := by
    generalize rule.nodes = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
  simp only [orientationAverage, hrep, hs]
  rw [Finset.sum_div, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hmoment := h.2.2.2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hreal : (rule.nodes.map fun x => (x.2 : ℝ) * (x.1 : ℝ)^k).sum =
        (rule.denominator : ℝ) / (k+1 : ℕ) := by
      simpa [Rat.cast_list_sum, List.map_map, Function.comp_def] using
        congrArg (fun q : Rat => (q : ℝ)) hmoment
    rw [hreal, intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    rw [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hn : (rule.denominator : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
    field_simp
  · intro k _
    exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _

private theorem unit_rule_error {rule : OrientationRule} {d : ℕ} (h : rule.valid d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {M : ℝ} (ht : OrientationTaylor f M) :
    |orientationAverage rule.nodes rule.denominator f - ∫ x in (0 : ℝ)..1, f x| ≤
      2 * (M / 2^d) := by
  obtain ⟨p, hp, htail⟩ := taylor_tail ht d
  have hq := average_norm rule.nodes rule.denominator h.1 (rule_mass h)
    (fun x => f x - p.eval x) (M / 2^d) (fun u hu => htail _ ⟨by exact_mod_cast (h.2.2.1 u hu).1.le,
      by exact_mod_cast (h.2.2.1 u hu).2.le⟩)
  rw [← average_sub, rule_poly h p hp] at hq
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun x => f x - p.eval x) (fun x hx => by
      simpa only [Real.norm_eq_abs] using htail x (Ioc_subset_Icc_self (by simpa using hx)))
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc zero_le_one)
    (p.continuous.intervalIntegrable _ _), Real.norm_eq_abs] at hi
  norm_num at hi
  rw [show orientationAverage rule.nodes rule.denominator f - (∫ x in (0 : ℝ)..1, f x) =
    (orientationAverage rule.nodes rule.denominator f - ∫ x in (0 : ℝ)..1, p.eval x) -
    ((∫ x in (0 : ℝ)..1, f x) - ∫ x in (0 : ℝ)..1, p.eval x) by ring]
  exact (abs_sub _ _).trans (by linarith only [hq, hi])

theorem grid_length (n : Nat) (rule : OrientationRule) :
    (orientationGrid n rule).length = n * rule.nodes.length := by
  simp [orientationGrid]

private theorem panel_mem {i n : Nat} (hi : i < n) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ((i : ℝ) + x) / n ∈ Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hx.1) hn.le, (div_le_one hn).2 (by linarith [hx.2])⟩

theorem grid_mem_open {u : Rat × Nat} {n d : Nat} {rule : OrientationRule}
    (h : rule.valid d) (hu : u ∈ orientationGrid n rule) : (u.1 : ℝ) ∈ Ioo 0 1 := by
  obtain ⟨i, hi, hui⟩ := List.mem_flatMap.mp hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hui
  have hi' : i < n := List.mem_range.mp hi
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hi')
  have hb : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi'
  have hx : (v.1 : ℝ) ∈ Ioo 0 1 :=
    ⟨by exact_mod_cast (h.2.2.1 v hv).1, by exact_mod_cast (h.2.2.1 v hv).2⟩
  simp only [orientationNode, Rat.cast_div, Rat.cast_add, Rat.cast_natCast]
  exact ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hx.1) hn,
    (div_lt_one hn).2 (by linarith [hx.2])⟩

theorem grid_mem {u : Rat × Nat} {n d : Nat} {rule : OrientationRule}
    (h : rule.valid d) (hu : u ∈ orientationGrid n rule) : (u.1 : ℝ) ∈ Icc 0 1 :=
  Ioo_subset_Icc_self (grid_mem_open h hu)

private theorem grid_sum (n : Nat) (rule : OrientationRule) (f : ℝ → ℝ) :
    ((orientationGrid n rule).map fun x => (x.2 : ℝ) * f x.1).sum =
      ∑ i ∈ Finset.range n,
        (rule.nodes.map fun x => (x.2 : ℝ) * f (((i : ℝ) + (x.1 : ℝ)) / n)).sum := by
  have h (is : List Nat) :
      ((is.flatMap fun i => rule.nodes.map fun x => (orientationNode n i x.1, x.2)).map
        fun x => (x.2 : ℝ) * f x.1).sum =
        (is.map fun (i : Nat) =>
          (rule.nodes.map fun x => (x.2 : ℝ) * f (((i : ℝ) + (x.1 : ℝ)) / n)).sum).sum := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [orientationNode] at ih
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.map_map, List.sum_cons, Function.comp_def, orientationNode, Rat.cast_div,
        Rat.cast_add, Rat.cast_natCast]
      rw [ih]
  rw [orientationGrid, h (List.range n)]
  let g (i : Nat) : ℝ := (rule.nodes.map fun x => (x.2 : ℝ) * f (((i : ℝ) + (x.1 : ℝ)) / n)).sum
  change (List.map g (List.range n)).sum = ∑ i ∈ Finset.range n, g i
  suffices ∀ m : Nat, (List.map g (List.range m)).sum = ∑ i ∈ Finset.range m, g i from this n
  intro m
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem grid_mass {rule : OrientationRule} {d : Nat} (h : rule.valid d) (n : Nat) :
    ((orientationGrid n rule).map fun x => (x.2 : ℝ)).sum = (n * rule.denominator : Nat) := by
  simpa [rule_mass h] using grid_sum n rule (fun _ => 1)

private theorem composite_error {rule : OrientationRule} {d : Nat} (h : rule.valid d)
    {n : Nat} (hn : 0 < n) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {M : ℝ}
    (ht : ∀ i < n, OrientationTaylor (fun x => f (((i : ℝ) + x) / n)) M) :
    |orientationAverage (orientationGrid n rule) (n * rule.denominator) f -
      ∫ x in (0 : ℝ)..1, f x| ≤ 2 * (M / 2^d) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let g (i : ℕ) (x : ℝ) := f (((i : ℝ) + x) / n)
  have hpanel (i : Nat) (hi : i < n) : ContinuousOn (g i) (Icc 0 1) :=
    hf.comp (by fun_prop) (fun _ hx => panel_mem hi hx)
  let a (i : ℕ) : ℝ := i / (n : ℝ)
  have hsub (i : ℕ) :
      (∫ x in a i..a (i+1), f x) = (∫ x in (0 : ℝ)..1, g i x) / n := by
    have hchange := intervalIntegral.integral_comp_add_div (a := 0) (b := 1) f hn'.ne' (a i)
    have hfun (x : ℝ) : a i + x / (n : ℝ) = ((i : ℝ) + x) / n := by
      simp only [a, add_div]
    simp only [hfun, smul_eq_mul] at hchange
    change _ = (∫ x in (0 : ℝ)..1, f (((i : ℝ) + x) / n)) / n
    rw [hchange, show ((i : ℝ) + 0) / n = a i by simp [a]]
    simp [a, hn'.ne']
  have ha (i : ℕ) (hi : i ≤ n) : a i ∈ Icc 0 1 :=
    ⟨by dsimp [a]; positivity, (div_le_one hn').2 (Nat.cast_le.mpr hi)⟩
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (f := f) (a := a)
    (n := n) (μ := volume) fun i hi =>
      (hf.mono (Icc_subset_Icc (ha i hi.le).1 (ha (i+1) hi).2)).intervalIntegrable_of_Icc
        (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) hn'.le)
  simp only [a, Nat.cast_zero, zero_div, div_self hn'.ne'] at hsplit
  have hI : (∫ x in (0 : ℝ)..1, f x) =
      (∑ i ∈ Finset.range n, ∫ x in (0 : ℝ)..1, g i x) / n := by
    rw [← hsplit, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => hsub i)
  unfold orientationAverage
  rw [grid_sum, hI]
  push_cast
  rw [mul_comm (n : ℝ), ← div_div, Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, abs_of_nonneg hn'.le]
  apply (div_le_iff₀ hn').2
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa [mul_comm, orientationAverage, g] using Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => unit_rule_error h (hpanel i (Finset.mem_range.mp hi)) (ht i (Finset.mem_range.mp hi)))

private theorem average_integral_swap (grid : List (Rat × Nat)) (den : Nat)
    (f : ℝ → ℝ → ℝ) (hf : ∀ u ∈ grid, IntervalIntegrable (f (u.1 : ℝ)) volume 0 1) :
    orientationAverage grid den (fun x => ∫ y in (0 : ℝ)..1, f x y) =
      ∫ y in (0 : ℝ)..1, orientationAverage grid den (fun x => f x y) := by
  unfold orientationAverage
  simp_rw [div_eq_mul_inv, mul_comm _ ((den : ℝ)⁻¹), intervalIntegral.integral_const_mul]
  congr 1
  have aux (xs : List (Rat × Nat))
      (hx : ∀ u ∈ xs, IntervalIntegrable (f (u.1 : ℝ)) volume 0 1) :
      IntervalIntegrable (fun y => (xs.map fun x => (x.2 : ℝ) * f x.1 y).sum) volume 0 1 ∧
        (∫ y in (0 : ℝ)..1, (xs.map fun x => (x.2 : ℝ) * f x.1 y).sum) =
          (xs.map fun x => (x.2 : ℝ) * ∫ y in (0 : ℝ)..1, f x.1 y).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hint, heq⟩ := ih fun u hu => hx u (List.mem_cons_of_mem _ hu)
      have hx' := (hx x (by simp)).const_mul (x.2 : ℝ)
      simp only [List.map_cons, List.sum_cons]
      exact ⟨hx'.add hint, by rw [intervalIntegral.integral_add hx' hint,
        intervalIntegral.integral_const_mul, heq]⟩
  exact (aux grid hf).2.symm

theorem tensor_rule_error {rule : OrientationRule} {d nr nt : Nat} (h : rule.valid d)
    (hr : 0 < nr) (ht : 0 < nt) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun x : ℝ × ℝ => f x.1 x.2) (Icc 0 1 ×ˢ Icc 0 1))
    (M : ℝ)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i < nr, OrientationTaylor (fun x => f (((i : ℝ)+x)/nr) t) M)
    (htt : ∀ r ∈ Icc (0 : ℝ) 1, ∀ i < nt, OrientationTaylor (fun x => f r (((i : ℝ)+x)/nt)) M) :
    |orientationAverage (orientationGrid nr rule) (nr * rule.denominator)
      (fun r => orientationAverage (orientationGrid nt rule) (nt * rule.denominator) (f r)) -
      (∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f r t)| ≤ 4 * M / 2^d := by
  let qr := orientationAverage (orientationGrid nr rule) (nr * rule.denominator)
  let qt := orientationAverage (orientationGrid nt rule) (nt * rule.denominator)
  let I (g : ℝ → ℝ) := ∫ x in (0 : ℝ)..1, g x
  have hfr t (ht' : t ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun r => f r t) (Icc 0 1) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, ht'⟩)
  have hft r (hr' : r ∈ Icc (0 : ℝ) 1) : ContinuousOn (f r) (Icc 0 1) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hr', hx⟩)
  have h1 : |qr (fun r => qt (f r)) - qr (fun r => I (f r))| ≤ 2 * (M / 2^d) := by
    unfold qr
    rw [average_sub]
    exact average_norm _ _ (Nat.mul_pos hr h.1) (grid_mass h nr) _ _ fun u hu =>
      let hx := grid_mem h hu
      composite_error h ht (hft _ hx) (htt _ hx)
  have hswap : I (fun r => I (f r)) = I (fun t => I (fun r => f r t)) := by
    have hint : Integrable (fun x : ℝ × ℝ => f x.1 x.2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn]
      exact (hf.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ))) (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    simpa only [I, intervalIntegral.integral_of_le zero_le_one] using integral_integral_swap hint
  have h2 : |qr (fun r => I (f r)) - I (fun r => I (f r))| ≤ 2 * (M / 2^d) := by
    rw [hswap, show qr (fun r => I (f r)) = I (fun t => qr (fun r => f r t)) from
      average_integral_swap _ _ f (fun u hu =>
        (hft _ (grid_mem h hu)).intervalIntegrable_of_Icc zero_le_one)]
    have hIq : IntervalIntegrable (fun t => qr (fun r => f r t)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      unfold qr orientationAverage
      apply ContinuousOn.div_const
      have aux (xs : List (Rat × Nat)) (hxs : ∀ u ∈ xs, (u.1 : ℝ) ∈ Icc 0 1) :
          ContinuousOn (fun t => (xs.map fun u => (u.2 : ℝ) * f u.1 t).sum) (Icc 0 1) := by
        induction xs with
        | nil => exact continuousOn_const
        | cons u us ih =>
          exact (continuousOn_const.mul (hft _ (hxs u (by simp)))).add
            (ih fun v hv => hxs v (List.mem_cons_of_mem _ hv))
      exact aux _ fun u hu => grid_mem h hu
    have hIi : IntervalIntegrable (fun t => I (fun r => f r t)) volume 0 1 := by
      have hint := (hf.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ))) (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
      simpa only [I, Function.comp_apply, Prod.swap, IntegrableOn, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one] using hint.swap.integral_prod_left
    unfold I
    rw [← intervalIntegral.integral_sub hIq hIi]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t => qr (fun r => f r t) - I (fun r => f r t)) (fun t hmem => by
        have hx : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using hmem)
        simpa only [Real.norm_eq_abs] using composite_error h hr (hfr t hx) (htr t hx))
    norm_num [Real.norm_eq_abs, I] at hb
    exact hb
  change |qr (fun r => qt (f r)) - I (fun r => I (f r))| ≤ _
  rw [show qr (fun r => qt (f r)) - I (fun r => I (f r)) =
    (qr (fun r => qt (f r)) - qr (fun r => I (f r))) +
    (qr (fun r => I (f r)) - I (fun r => I (f r))) by ring]
  exact (abs_add_le ..).trans ((add_le_add h1 h2).trans_eq (by ring))

end RandomTriangle.PolytopeCubature
