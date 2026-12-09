module

public import RandomTriangle.Numerics.Polytope.OrientationError
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt

public section

namespace RandomTriangle.PolytopeCubature

open Set

private theorem orientationSum_eq (grid : List (Rat × Nat)) (f : Rat → Bool × Nat × Nat) :
    orientationSum grid f =
      (grid.all (fun x => (f x.1).1),
        (grid.map fun x => x.2 * (f x.1).2.1).sum,
        (grid.map fun x => (f x.1).2.2).sum) := by
  have h (ok : Bool) (total count : Nat) :
      grid.foldl (fun (ok, total, count) (x,w) =>
        let (valid, value, calls) := f x
        (ok && valid, total + w * value, count + calls)) (ok, total, count) =
      (ok && grid.all (fun x => (f x.1).1),
        total + (grid.map fun x => x.2 * (f x.1).2.1).sum,
        count + (grid.map fun x => (f x.1).2.2).sum) := by
    induction grid generalizing ok total count with
    | nil => simp
    | cons u us ih =>
      rcases u with ⟨x,w⟩
      simp only [List.foldl_cons, List.all_cons, List.map_cons, List.sum_cons]
      rw [ih, Bool.and_assoc, Nat.add_assoc, Nat.add_assoc]
  simpa [orientationSum] using h true 0 0

private theorem integer_sqrt_floor (q : ℚ) (hq : 0 ≤ q) :
    let n := Nat.sqrt q.floor.toNat
    (n : ℝ) ≤ Real.sqrt (q : ℝ) ∧ Real.sqrt (q : ℝ) ≤ (n : ℝ) + 1 := by
  let m := q.floor.toNat
  let n := Nat.sqrt m
  have hm : (m : ℤ) = q.floor := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq)
  have h₁ : (n : ℝ)^2 ≤ (m : ℝ) := by exact_mod_cast Nat.sqrt_le' m
  have h₂ : (m : ℝ) + 1 ≤ ((n : ℝ) + 1)^2 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' m)
  have h₃ : (m : ℝ) ≤ (q : ℝ) := by
    rw [← Int.cast_natCast, hm]
    change (⌊q⌋ : ℝ) ≤ (q : ℝ)
    rw [← Rat.floor_cast (α := ℝ)]
    exact Int.floor_le _
  have h₄ : (q : ℝ) < (m : ℝ) + 1 := by
    rw [← Int.cast_natCast, hm]
    change (q : ℝ) < (⌊q⌋ : ℝ) + 1
    rw [← Rat.floor_cast (α := ℝ)]
    exact Int.lt_floor_add_one _
  exact ⟨(Real.le_sqrt (by positivity) (by exact_mod_cast hq)).2 (h₁.trans h₃),
    ((Real.sqrt_lt (by exact_mod_cast hq) (by positivity)).2 (h₄.trans_le h₂)).le⟩

private theorem rounded_spec (job : OrientationJob) (scale : Nat) (r t : Rat)
    (h : 0 ≤ job.coefficient r (orientationSlopes id job r t).1
      (orientationSlopes id job r t).2) :
    let (p,q) := orientationSlopes id job r t
    let f : ℝ := (job.coefficient r p q : ℝ) * Real.sqrt (1 + (p : ℝ)^2 + (q : ℝ)^2)
    let rounded := orientationRounded job scale r t
    rounded.1 = true ∧
      (rounded.2 : ℝ) ≤ (scale : ℝ) * f ∧ (scale : ℝ) * f ≤ (rounded.2 : ℝ) + 1 := by
  let p := (orientationSlopes id job r t).1
  let q := (orientationSlopes id job r t).2
  let c := job.coefficient r p q
  have hc : (0 : ℝ) ≤ (c : ℝ) * scale := mul_nonneg (by exact_mod_cast h) (Nat.cast_nonneg _)
  have hq : 0 ≤ (1+p^2+q^2)*(c * scale)^2 := by positivity
  have hs := integer_sqrt_floor _ hq
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast,
    Real.sqrt_mul (show (0 : ℝ) ≤ 1 + (p : ℝ)^2 + (q : ℝ)^2 by positivity), Real.sqrt_sq hc] at hs
  simpa only [orientationRounded, c, p, q, h, decide_true, true_and, mul_left_comm, mul_comm,
    mul_assoc] using hs

private theorem weighted_mono (xs : List (Rat × Nat)) (f g : Rat → ℝ)
    (h : ∀ u ∈ xs, f u.1 ≤ g u.1) :
    (xs.map fun x => (x.2 : ℝ) * f x.1).sum ≤
    (xs.map fun x => (x.2 : ℝ) * g x.1).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h x (by simp)) (Nat.cast_nonneg _))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem weighted_add_const (xs : List (Rat × Nat)) (f : Rat → ℝ) (c : ℝ) :
    (xs.map fun x => (x.2 : ℝ) * (f x.1 + c)).sum =
      (xs.map fun x => (x.2 : ℝ) * f x.1).sum +
      (xs.map fun x => (x.2 : ℝ)).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem weighted_mul_const (xs : List (Rat × Nat)) (f : Rat → ℝ) (c : ℝ) :
    (xs.map fun x => (x.2 : ℝ) * (c * f x.1)).sum =
      c * (xs.map fun x => (x.2 : ℝ) * f x.1).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The tensor loop counts one call per node. Its integer sum rounds the exact-node
quadrature down, with loss bounded by the common integer weight of the grid. -/
theorem orientationSector_spec (job : OrientationJob) (rule : OrientationRule) {d : Nat}
    (h : rule.valid d) (hr : 0 < job.nr) (ht : 0 < job.nt) (scale : Nat) (f : ℝ → ℝ → ℝ)
    (hvalue : ∀ r t : Rat, (r : ℝ) ∈ Ioo 0 1 → (t : ℝ) ∈ Ioo 0 1 →
      let (p,q) := orientationSlopes id job r t
      0 ≤ job.coefficient r p q ∧
      (job.coefficient r p q : ℝ) * Real.sqrt (1+(p : ℝ)^2+(q : ℝ)^2) = f r t) :
    let out := orientationSector job scale rule
    let Q := orientationAverage (orientationGrid job.nr rule) (job.nr * rule.denominator)
      (fun r => orientationAverage (orientationGrid job.nt rule) (job.nt * rule.denominator) (f r))
    let S : ℝ := (out.2.1 : ℝ) / (rule.denominator^2 * job.nr * job.nt : Nat)
    out.1 = true ∧ out.2.2 = (d+1)^2 * (job.nr * job.nt) ∧
      S ≤ (scale : ℝ) * Q ∧ (scale : ℝ) * Q ≤ S+1 := by
  let rs := orientationGrid job.nr rule
  let ts := orientationGrid job.nt rule
  let rd := fun r t => orientationRounded job scale r t
  let T (r : Rat) := (ts.map fun x => x.2 * (rd r x.1).2).sum
  let Q (r : Rat) := (ts.map fun x => (x.2 : ℝ) * f r x.1).sum
  have htally (r : Rat) : orientationSum ts (fun t => ((rd r t).1, (rd r t).2, 1)) =
      (ts.all (fun x => (rd r x.1).1), T r, ts.length) := by
    rw [orientationSum_eq]
    simp [T]
  have hspec (u : Rat × Nat) (hu : u ∈ rs) (v : Rat × Nat) (hv : v ∈ ts) :
      (rd u.1 v.1).1 = true ∧
        ((rd u.1 v.1).2 : ℝ) ≤ scale * f u.1 v.1 ∧
        scale * f u.1 v.1 ≤ ((rd u.1 v.1).2 : ℝ) + 1 := by
    have hh := hvalue u.1 v.1 (grid_mem_open h hu) (grid_mem_open h hv)
    change _ ∧ (↑(rd u.1 v.1).2 : ℝ) ≤ _ ∧ _ ≤ _
    rw [← hh.2]
    exact rounded_spec job scale u.1 v.1 hh.1
  have hrow (u : Rat × Nat) (hu : u ∈ rs) :
      (T u.1 : ℝ) ≤ scale * Q u.1 ∧ scale * Q u.1 ≤ (T u.1 : ℝ) + (job.nt * rule.denominator : Nat) := by
    constructor
    · have hs := weighted_mono ts (fun x => ((rd u.1 x).2 : ℝ)) (fun x => scale * f u.1 x)
        (fun v hv => (hspec u hu v hv).2.1)
      rw [weighted_mul_const ts (fun x => f u.1 x)] at hs
      simpa [T, Q, Nat.cast_list_sum, List.map_map, Function.comp_def] using hs
    · have hs := weighted_mono ts (fun x => scale * f u.1 x) (fun x => ((rd u.1 x).2 : ℝ) + 1)
        (fun v hv => (hspec u hu v hv).2.2)
      rw [weighted_mul_const ts (fun x => f u.1 x),
        weighted_add_const ts (fun x => ((rd u.1 x).2 : ℝ))] at hs
      simpa [T, Q, ts, Nat.cast_list_sum, List.map_map, Function.comp_def, grid_mass h] using hs
  have hlower : ((rs.map fun u => u.2 * T u.1).sum : ℝ) ≤
      scale * (rs.map fun u => (u.2 : ℝ) * Q u.1).sum := by
    simpa [Nat.cast_list_sum, List.map_map, Function.comp_def, weighted_mul_const] using
      weighted_mono rs (fun r => (T r : ℝ)) (fun r => scale * Q r)
        (fun u hu => (hrow u hu).1)
  have hupper : scale * (rs.map fun u => (u.2 : ℝ) * Q u.1).sum ≤
      ((rs.map fun u => u.2 * T u.1).sum : ℝ) +
        (job.nr * rule.denominator : Nat) * (job.nt * rule.denominator : Nat) := by
    have hs := weighted_mono rs (fun r => scale * Q r)
      (fun r => (T r : ℝ) + (job.nt * rule.denominator : Nat)) (fun u hu => (hrow u hu).2)
    rw [weighted_mul_const rs Q, weighted_add_const rs (fun r => (T r : ℝ))] at hs
    simpa [Nat.cast_list_sum, List.map_map, Function.comp_def, rs, grid_mass h] using hs
  have hgood : rs.all (fun u => ts.all (fun v => (rd u.1 v.1).1)) = true :=
    List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => (hspec u hu v hv).1
  have hcount : (rs.map fun _ => ts.length).sum = (d+1)^2 * (job.nr * job.nt) := by
    simp [rs, ts, grid_length, h.2.1]
    ring
  have htotal : orientationSector job scale rule =
      (true, (rs.map fun u => u.2 * T u.1).sum, (d+1)^2 * (job.nr * job.nt)) := by
    unfold orientationSector
    change orientationSum rs (fun r => orientationSum ts
      (fun t => ((rd r t).1, (rd r t).2, 1))) = _
    simp only [htally, orientationSum_eq, hgood, hcount]
  have hden : (0 : ℝ) < (rule.denominator^2 * job.nr * job.nt : Nat) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos h.1) hr) ht)
  have hden_eq : ((job.nr * rule.denominator : Nat) : ℝ) *
      (job.nt * rule.denominator : Nat) = (rule.denominator^2 * job.nr * job.nt : Nat) := by
    push_cast
    ring
  have hQ : orientationAverage rs (job.nr * rule.denominator)
      (fun r => orientationAverage ts (job.nt * rule.denominator) (f r)) =
        (rs.map fun u => (u.2 : ℝ) * Q u.1).sum / (rule.denominator^2 * job.nr * job.nt : Nat) := by
    unfold orientationAverage
    have hswap : ((job.nt * rule.denominator : Nat) : ℝ) *
        (job.nr * rule.denominator : Nat) = (rule.denominator^2 * job.nr * job.nt : Nat) :=
      (mul_comm _ _).trans hden_eq
    rw [← hswap, ← div_div]
    congr 1
    let inv := ((↑(job.nt * rule.denominator) : ℝ)⁻¹)
    change (rs.map (fun u => (u.2 : ℝ) * (Q u.1 * inv))).sum =
      (rs.map (fun u => (u.2 : ℝ) * Q u.1)).sum * inv
    have hh : (fun u : Rat × Nat => (u.2 : ℝ) * (Q u.1 * inv)) =
        fun u => (u.2 : ℝ) * (inv * Q u.1) := by
      funext u
      rw [mul_comm (Q u.1)]
    rw [hh, weighted_mul_const rs Q, mul_comm inv]
  dsimp only
  rw [htotal]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change _ ≤ (scale : ℝ) * orientationAverage rs (job.nr * rule.denominator)
      (fun r => orientationAverage ts (job.nt * rule.denominator) (f r))
    rw [hQ, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlower hden.le
  · change (scale : ℝ) * orientationAverage rs (job.nr * rule.denominator)
      (fun r => orientationAverage ts (job.nt * rule.denominator) (f r)) ≤ _
    rw [hQ, ← mul_div_assoc, ← (div_self hden.ne' : _ = (1 : ℝ)), ← add_div]
    exact div_le_div_of_nonneg_right (by simpa only [hden_eq] using hupper) hden.le

end RandomTriangle.PolytopeCubature
