module

public import RandomTriangle.Numerics.Polytope.Cubature
import all RandomTriangle.Numerics.Polytope.Cubature
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-! Bounds on the orientation node count reported by the general mean planner. -/

namespace RandomTriangle.PolytopeCubature

open PolytopeGeometry

private theorem ceil_toNat_le_pow_two_iff (x : ℚ) (d : ℕ) :
    x.ceil.toNat ≤ 2 ^ d ↔ x ≤ (2 : ℚ) ^ d := by
  rw [Int.toNat_le, Rat.ceil_le_iff]
  norm_cast

private def degreeFor (bound target : ℚ) : ℕ :=
  Nat.clog 2 (16 * bound / target).ceil.toNat

private theorem degreeFor_le_iff (bound target : ℚ) (d : ℕ) :
    degreeFor bound target ≤ d ↔ 16 * bound / target ≤ (2 : ℚ) ^ d := by
  rw [degreeFor, Nat.clog_le_iff_le_pow (by decide), ceil_toNat_le_pow_two_iff]

private theorem widthBudget_le (m target : ℚ) (sectorCount : ℕ) (htarget : 0 < target) :
    2 * (4 * m / (2 : ℚ) ^ degreeFor m target) +
      (sectorCount : ℚ) / (max 1 (2 * (sectorCount : ℚ) / target).ceil.toNat : ℕ) ≤ target := by
  let degree := degreeFor m target
  let sectors : ℚ := sectorCount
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

/-- For fixed geometry, the sector count, panel count and integrand bound are constant.
The quadrature node count grows quadratically in the precision bits, and the
arithmetic width budget meets the requested tolerance. -/
public theorem cubature_nodes_at_precision (bound target : ℚ) (panels sectors bits : ℕ)
    (htarget : 1 / (2 : ℚ) ^ bits ≤ target) :
    let degreeAt (width : ℚ) := Nat.clog 2 (16 * bound / width).ceil.toNat
    let initialDegree := degreeAt 1
    let degree := degreeAt target
    let scale := max 1 (2 * (sectors : ℚ) / target).ceil.toNat
    degree ≤ initialDegree + bits ∧
      Nat.pow (degree + 1) 2 * panels ≤ Nat.pow (initialDegree + bits + 1) 2 * panels ∧
      2 * (4 * bound / (2 : ℚ) ^ degree) + (sectors : ℚ) / scale ≤ target := by
  let initialDegree := degreeFor bound 1
  have hpow : (0 : ℚ) < 2 ^ bits := pow_pos (by decide) _
  have ht : 0 < target := (div_pos zero_lt_one hpow).trans_le htarget
  have hinitial : 16 * bound ≤ (2 : ℚ) ^ initialDegree := by
    simpa only [div_one] using (degreeFor_le_iff bound 1 initialDegree).1 le_rfl
  have hscale : (1 : ℚ) ≤ target * 2 ^ bits := (div_le_iff₀ hpow).mp htarget
  have hdegree : degreeFor bound target ≤ initialDegree + bits := by
    apply (degreeFor_le_iff _ _ _).2
    apply (div_le_iff₀ ht).2
    calc
      16 * bound ≤ (2 : ℚ) ^ initialDegree := hinitial
      _ = (2 : ℚ) ^ initialDegree * 1 := (mul_one _).symm
      _ ≤ (2 : ℚ) ^ initialDegree * (target * 2 ^ bits) :=
        mul_le_mul_of_nonneg_left hscale (pow_nonneg (by decide) _)
      _ = (2 : ℚ) ^ (initialDegree + bits) * target := by rw [pow_add]; ac_rfl
  have hnodes := Nat.mul_le_mul_right panels (Nat.pow_le_pow_left (Nat.succ_le_succ hdegree) 2)
  exact ⟨hdegree, hnodes, widthBudget_le bound target sectors ht⟩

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
  let jobs := orientationJobs vs volume
  let m := (jobs.map OrientationJob.bound).sum
  let initialDegree := orientationDegree jobs 1
  refine ⟨orientationPanels jobs, initialDegree, ?_⟩
  intro bits target htarget
  have hpow : (0 : ℚ) < 2 ^ bits := pow_pos (by decide) _
  have ht : 0 < target := (div_pos zero_lt_one hpow).trans_le htarget
  let cfg := makePlan jobs target
  have hcost := cubature_nodes_at_precision m target (orientationPanels jobs) jobs.length bits htarget
  refine ⟨cfg, ?_, hcost.1, rfl, hcost.2⟩
  simp [plan, cfg, jobs, not_le.mpr ht, not_le.mpr hvolume, Nat.not_lt.mpr hvertices]
  rfl

end RandomTriangle.PolytopeCubature
