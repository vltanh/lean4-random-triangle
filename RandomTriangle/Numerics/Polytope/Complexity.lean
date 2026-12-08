module

public import RandomTriangle.Numerics.Polytope.Cubature
import all RandomTriangle.Numerics.Polytope.Cubature
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-! Bounds on the orientation node count reported by the general mean planner. -/

namespace RandomTriangle.PolytopeCubature

open PolytopeGeometry

/-- The planner's degree is the least degree whose power of two covers the error ratio. -/
private theorem degreeFor_le_iff (bound target : ℚ) (d : ℕ) :
    degreeFor bound target ≤ d ↔ 16 * bound / target ≤ (2 : ℚ) ^ d := by
  let n := (16 * bound / target).ceil.toNat
  have hc : n ≤ 2 ^ d ↔ 16 * bound / target ≤ (2 : ℚ) ^ d := by
    dsimp only [n]
    rw [Int.toNat_le, Rat.ceil_le_iff]
    norm_cast
  rw [← hc]
  change (if n ≤ 1 then 0 else (n - 1).log2 + 1) ≤ d ↔ n ≤ 2 ^ d
  by_cases hn : n ≤ 1
  · simp only [ite_eq_left hn, Nat.zero_le, true_iff]
    exact hn.trans (Nat.two_pow_pos d)
  · rw [ite_eq_right hn, ← Nat.lt_iff_add_one_le, Nat.log2_lt (by omega)]
    omega

private theorem makePlan_bound_le (vs : Array Point) (volume target : ℚ)
    (htarget : 0 < target) (jobs : Array Task) :
    (makePlan vs volume target jobs).bound ≤ target := by
  let m := integrandBound vs volume jobs
  let degree := degreeFor m target
  let sectors : ℚ := jobs.size
  let scale := max 1 (2 * sectors / target).ceil.toNat
  have hpower : (0 : ℚ) < 2 ^ degree := pow_pos (by decide) _
  have hscale : (0 : ℚ) < scale := by
    have h : 1 ≤ scale := le_max_left _ _
    exact_mod_cast (Nat.zero_lt_of_lt h)
  have herror : 4 * m / (2 : ℚ) ^ degree ≤ target / 4 := by
    apply (div_le_iff₀ hpower).2
    have h := (div_le_iff₀ htarget).1 ((degreeFor_le_iff m target degree).1 le_rfl)
    nlinarith only [h]
  have hround : sectors / (scale : ℚ) ≤ target / 2 := by
    have h : (2 * sectors / target).ceil.toNat ≤ scale := le_max_right _ _
    have hcast := Rat.ceil_le_iff.1 (Int.toNat_le.1 h)
    have h' : 2 * sectors / target ≤ (scale : ℚ) := by exact_mod_cast hcast
    apply (div_le_iff₀ hscale).2
    nlinarith only [(div_le_iff₀ htarget).1 h']
  change 2 * (4 * m / (2 : ℚ) ^ degree) + sectors / (scale : ℚ) ≤ target
  linarith only [herror, hround]

/-- A successful rule construction gives exactly one more node than its degree. -/
public theorem checkedRule_size {degree : ℕ} {rule : Array (Rat × Rat)}
    (h : checkedRule degree = .ok rule) : rule.size = degree + 1 := by
  let found := positiveRule (degree + 1) (max 4 (2 * (degree + 1) * (degree + 1)))
  change (checkMoments (degree + 1) found.val >>= fun _ => pure found.val) = .ok rule at h
  cases hc : checkMoments (degree + 1) found.val with
  | error message => simp [hc, bind, Except.bind] at h
  | ok _ =>
    simp [hc, bind, Except.bind, pure, Except.pure] at h
    exact h ▸ found.property

private theorem compositeRule_size (cells : ℕ) (rule : Array (Rat × Nat)) :
    (compositeRule cells rule).size = cells * rule.size := by
  have hfold (indices : List Nat) (acc : Array (Rat × Nat)) :
      (indices.foldl (fun out i =>
        out ++ rule.map (fun (x, w) => (((i : Rat) + x) / cells, w))) acc).size =
        acc.size + indices.length * rule.size := by
    induction indices generalizing acc with
    | nil => simp
    | cons i is ih =>
      rw [List.foldl_cons, ih, Array.size_append, Array.size_map, List.length_cons, Nat.add_mul]
      omega
  simp [compositeRule, hfold]

/-- The planned count sums the lengths of the actual sector tensor grids. -/
private theorem makePlan_nodes_eq_grid (vs : Array Point) (volume target : ℚ) (jobs : Array Task)
    (rule : Array (Rat × Nat)) (hsize : rule.size = (makePlan vs volume target jobs).degree + 1) :
    (makePlan vs volume target jobs).nodes = jobs.foldl (fun count job =>
      count + (compositeRule job.nr rule).size * (compositeRule job.nt rule).size) 0 := by
  simp only [compositeRule_size]
  change ((makePlan vs volume target jobs).degree + 1) ^ 2 * panelPairs jobs = _
  rw [← hsize]
  unfold panelPairs
  have hfold (work : List Task) (acc : Nat) :
      work.foldl (fun count job => count + (job.nr * rule.size) * (job.nt * rule.size))
          (rule.size ^ 2 * acc) =
        rule.size ^ 2 * work.foldl (fun count job => count + job.nr * job.nt) acc := by
    induction work generalizing acc with
    | nil => rfl
    | cons job rest ih =>
      simp only [List.foldl_cons]
      rw [show rule.size ^ 2 * acc + (job.nr * rule.size) * (job.nt * rule.size) =
        rule.size ^ 2 * (acc + job.nr * job.nt) by ring]
      exact ih _
  simpa only [Array.foldl_toList, Nat.mul_zero] using (hfold jobs.toList 0).symm

/-- For fixed vertices and volume, precision of `bits` bits needs at most the unit-width
degree plus `bits`. The planner's node count is the square of one plus the degree times
a geometry-dependent panel count. -/
public theorem plan_nodes_at_precision (vs : Array Point) (volume : ℚ)
    (hvolume : 0 < volume) (hvertices : 4 ≤ vs.size) :
    ∃ panels initialDegree : ℕ, ∀ (bits : ℕ) (target : ℚ), 1 / (2 : ℚ) ^ bits ≤ target →
      ∃ cfg : Plan, plan vs volume target = .ok cfg ∧
        cfg.degree ≤ initialDegree + bits ∧
        cfg.nodes = (cfg.degree + 1) ^ 2 * panels ∧
        cfg.nodes ≤ (initialDegree + bits + 1) ^ 2 * panels ∧ cfg.bound ≤ target := by
  let jobs := tasks vs
  let m := integrandBound vs volume jobs
  let initialDegree := degreeFor m 1
  refine ⟨panelPairs jobs, initialDegree, ?_⟩
  intro bits target htarget
  have hpow : (0 : ℚ) < 2 ^ bits := pow_pos (by decide) _
  have ht : 0 < target := (div_pos zero_lt_one hpow).trans_le htarget
  have hinitial : 16 * m ≤ (2 : ℚ) ^ initialDegree := by
    simpa only [div_one] using (degreeFor_le_iff m 1 initialDegree).1 le_rfl
  have hscale : (1 : ℚ) ≤ target * 2 ^ bits := (div_le_iff₀ hpow).mp htarget
  have hdegree : degreeFor m target ≤ initialDegree + bits := by
    apply (degreeFor_le_iff _ _ _).2
    apply (div_le_iff₀ ht).2
    calc
      16 * m ≤ (2 : ℚ) ^ initialDegree := hinitial
      _ = (2 : ℚ) ^ initialDegree * 1 := (mul_one _).symm
      _ ≤ (2 : ℚ) ^ initialDegree * (target * 2 ^ bits) :=
        mul_le_mul_of_nonneg_left hscale (pow_nonneg (by decide) _)
      _ = (2 : ℚ) ^ (initialDegree + bits) * target := by rw [pow_add]; ac_rfl
  let cfg := makePlan vs volume target jobs
  refine ⟨cfg, ?_, hdegree, rfl, ?_, makePlan_bound_le vs volume target ht jobs⟩
  · simp [plan, cfg, jobs, not_le.mpr ht, not_le.mpr hvolume, Nat.not_lt.mpr hvertices]
    rfl
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ hdegree) _)

end RandomTriangle.PolytopeCubature
