module

public import RandomTriangle.Geometry.Area
public import RandomTriangle.Numerics.Polytope.OrientationRun
public import RandomTriangle.Numerics.Polytope.Complexity
import all RandomTriangle.Numerics.Polytope.Cubature
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Rat.BigOperators

@[expose] public section

namespace RandomTriangle.PolytopeCubature

open Set MeasureTheory
open scoped Matrix

noncomputable section

-- BEGIN SHARED ORIENTATION GEOMETRY

/-- The solid specified by a finite list of rational vertices. -/
def orientationHull (vertices : List (Fin 3 → Rat)) : Set (Fin 3 → ℝ) :=
  convexHull ℝ {v | ∃ w ∈ vertices, v = fun i => (w i : ℝ)}

/-- The three triples of sample coordinates belong to the same solid. -/
def orientationSamples (K : Set (Fin 3 → ℝ)) : Set (Fin 9 → ℝ) :=
  {x | ∀ j : Fin 3, (fun i => x (finProdFinEquiv (j,i))) ∈ K}

/-- The volume-normalized integral over the Cartesian cube of the solid. -/
def orientationMean (K : Set (Fin 3 → ℝ)) : ℝ :=
  (∫ x in orientationSamples K, triangleArea x) / (volume K).toReal^3

/-- Projected coordinates of three points, ordered as x₀,y₀,x₁,y₁,x₂,y₂. -/
abbrev ProjectedSample := Fin 6 → ℝ

def projectedDet (x : ProjectedSample) : ℝ :=
  planarDet (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- Lift the projected triple to the plane with slopes p,q and height h.
The chart axis is the coordinate eliminated by the plane equation. -/
def orientationLift (axis : Fin 3) (p q h : ℝ) (x : ProjectedSample) : Fin 9 → ℝ :=
  let a := h-p*x 0-q*x 1
  let b := h-p*x 2-q*x 3
  let c := h-p*x 4-q*x 5
  match axis.val with
  | 0 => ![a,x 0,x 1,b,x 2,x 3,c,x 4,x 5]
  | 1 => ![x 1,a,x 0,x 3,b,x 2,x 5,c,x 4]
  | _ => ![x 0,x 1,a,x 2,x 3,b,x 4,x 5,c]

def orientationFiber (K : Set (Fin 3 → ℝ)) (job : OrientationJob) (r t : ℝ) :
    Set (ℝ × ProjectedSample) :=
  let slopes := orientationSlopes (fun x => (x : ℝ)) job r t
  {z | orientationLift job.axis slopes.1 slopes.2 z.1 z.2 ∈ orientationSamples K}

/-- The charts transport Lebesgue volume of triples with plane Jacobian
given by the absolute projected determinant and the Duffy factor. -/
def OrientationVolumeFormula (K : Set (Fin 3 → ℝ)) (jobs : List OrientationJob) : Prop :=
  ∀ g : (Fin 9 → ℝ) → ℝ, Continuous g →
    (∫ x in orientationSamples K, g x) =
      (jobs.map fun job =>
        ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (orientationJacobian (fun x => (x : ℝ)) job * r) *
            ∫ z in orientationFiber K job r t,
              let slopes := orientationSlopes (fun x => (x : ℝ)) job r t
              |projectedDet z.2| * g (orientationLift job.axis slopes.1 slopes.2 z.1 z.2)).sum

/-- The exact coefficient of the slope radical from the squared projected determinant. -/
def orientationCoefficient (K : Set (Fin 3 → ℝ)) (job : OrientationJob) (r t : ℝ) : ℝ :=
  (orientationJacobian (fun x => (x : ℝ)) job * r) /
    (((2 : Nat) : ℝ) * (volume K).toReal^3) * ∫ z in orientationFiber K job r t, projectedDet z.2 ^ 2

def orientationProfile (K : Set (Fin 3 → ℝ)) (job : OrientationJob) (r t : ℝ) : ℝ :=
  let slopes := orientationSlopes (fun x => (x : ℝ)) job r t
  orientationCoefficient K job r t * Real.sqrt (1+slopes.1^2+slopes.2^2)

/-- Analytic conditions on a geometric sector, at the panel sizes used by the evaluator. -/
def OrientationPanelsValid (K : Set (Fin 3 → ℝ)) (job : OrientationJob) : Prop :=
  let f := orientationProfile K job
  0 < job.nr ∧ 0 < job.nt ∧
    ContinuousOn (fun x : ℝ × ℝ => f x.1 x.2) (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ i < job.nr,
      OrientationTaylor (fun x => f (((i : ℝ)+x)/job.nr) t) job.bound) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ i < job.nt,
      OrientationTaylor (fun x => f r (((i : ℝ)+x)/job.nt)) job.bound)

/-- The rational section algorithm computes the geometric section coefficient
at interior slope nodes. -/
def OrientationSectionsExact (K : Set (Fin 3 → ℝ)) (job : OrientationJob) : Prop :=
  ∀ r t : Rat, (r : ℝ) ∈ Ioo 0 1 → (t : ℝ) ∈ Ioo 0 1 →
    let slopes := orientationSlopes id job r t
    (job.coefficient r slopes.1 slopes.2 : ℝ) = orientationCoefficient K job r t

-- END SHARED ORIENTATION GEOMETRY

private theorem lift_area (axis : Fin 3) (p q h : ℝ) (x : ProjectedSample) :
    triangleArea (orientationLift axis p q h x) =
      |projectedDet x| * Real.sqrt (1+p^2+q^2) / 2 := by
  have heq : areaSq (orientationLift axis p q h x) =
      (projectedDet x)^2 * (1+p^2+q^2) / 4 := by
    fin_cases axis <;>
      simp [areaSq, minorSquares, projectedDet, orientationLift, planarDet] <;>
      ring
  have hfour : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [triangleArea, heq, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, hfour]

private theorem profile_nonneg (K : Set (Fin 3 → ℝ)) (job : OrientationJob) {r t : ℝ}
    (hr : 0 ≤ r) : 0 ≤ orientationCoefficient K job r t := by
  unfold orientationCoefficient orientationJacobian
  apply mul_nonneg (by positivity)
  exact integral_nonneg (fun _ => sq_nonneg _)

private theorem mean_eq_sector_integrals (K : Set (Fin 3 → ℝ)) (jobs : List OrientationJob)
    (h : OrientationVolumeFormula K jobs) :
    orientationMean K =
      (jobs.map fun job => ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        orientationProfile K job r t).sum := by
  unfold orientationMean
  rw [h _ triangleArea_continuous]
  have hjob (job : OrientationJob) :
      (∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (orientationJacobian (fun x => (x : ℝ)) job * r) *
            ∫ z in orientationFiber K job r t,
              let (p,q) := orientationSlopes (fun x => (x : ℝ)) job r t
              |projectedDet z.2| * triangleArea (orientationLift job.axis p q z.1 z.2)) /
        (volume K).toReal^3 =
      ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, orientationProfile K job r t := by
    simp_rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro r _
    apply intervalIntegral.integral_congr
    intro t _
    let slopes := orientationSlopes (fun x => (x : ℝ)) job r t
    let w := Real.sqrt (1+slopes.1^2+slopes.2^2)
    have hin (z : ℝ × ProjectedSample) :
        |projectedDet z.2| * triangleArea (orientationLift job.axis slopes.1 slopes.2 z.1 z.2) =
          (w/2) * projectedDet z.2^2 := by
      rw [lift_area, ← sq_abs (projectedDet z.2)]
      unfold w
      ring
    simp only [orientationProfile, orientationCoefficient]
    change (_ * (∫ z in orientationFiber K job r t,
      |projectedDet z.2| * triangleArea (orientationLift job.axis slopes.1 slopes.2 z.1 z.2))) /
      (volume K).toReal^3 = _ * _ * w
    simp_rw [hin, integral_const_mul]
    ring
  clear h
  induction jobs with
  | nil => simp
  | cons j js ih => simp only [List.map_cons, List.sum_cons, add_div, hjob, ih]

private theorem sector_spec (K : Set (Fin 3 → ℝ)) (job : OrientationJob)
    (hpanels : OrientationPanelsValid K job) (hsections : OrientationSectionsExact K job)
    (rule : OrientationRule) (degree scale : Nat) (hrule : rule.valid degree) :
    let res := orientationSector job scale rule
    let sum : ℝ := (res.2.1 : ℝ) / (rule.denominator^2 * job.nr * job.nt : Nat)
    let integral := ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, orientationProfile K job r t
    let error := (scale : ℝ) * (4 * (job.bound : ℝ) / 2^degree)
    res.1 = true ∧ res.2.2 = (degree+1)^2 * (job.nr*job.nt) ∧
      sum ≤ (scale : ℝ) * integral + error ∧
      (scale : ℝ) * integral ≤ sum + 1 + error := by
  obtain ⟨hr, ht, hc, htr, htt⟩ := hpanels
  have hrnd := orientationSector_spec job rule hrule hr ht scale (orientationProfile K job)
    (fun r t hr' ht' => by
      have hs := hsections r t hr' ht'
      simp only
      refine ⟨?_, ?_⟩
      · exact_mod_cast hs.ge.trans' (profile_nonneg K job hr'.1.le)
      · simp only [orientationProfile, orientationSlopes, id_eq, Rat.cast_add, Rat.cast_sub,
          Rat.cast_mul] at hs ⊢
        rw [hs])
  have ha := abs_le.mp (tensor_rule_error hrule hr ht _ hc _ htr htt)
  have hl := mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg scale)
  have hu := mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg scale)
  simp only [mul_sub, mul_neg] at hl hu
  dsimp only at hrnd ⊢
  refine ⟨hrnd.1, hrnd.2.1, ?_, ?_⟩
  · exact hrnd.2.2.1.trans (by linarith only [hu])
  · have hbound := hrnd.2.2.2
    linarith only [hl, hbound]

private theorem tally_spec (K : Set (Fin 3 → ℝ)) (jobs : List OrientationJob)
    (hpanels : ∀ job ∈ jobs, OrientationPanelsValid K job)
    (hsections : ∀ job ∈ jobs, OrientationSectionsExact K job)
    (rule : OrientationRule) (degree scale : Nat) (hrule : rule.valid degree)
    (acc : Rat) (count : Nat) :
    ∃ total : Rat,
      orientationTally rule scale jobs acc count =
        .ok (total, count + (degree+1)^2 * orientationPanels jobs) ∧
      let scaledMean := (scale : ℝ) *
        (jobs.map fun j => ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, orientationProfile K j r t).sum
      let err := (scale : ℝ) * (4 * (jobs.map fun j => (j.bound : ℝ)).sum / 2^degree)
      (total : ℝ) ≤ acc + scaledMean + err ∧
        (acc : ℝ) + scaledMean ≤ total + (jobs.length : ℝ) + err := by
  induction jobs generalizing acc count with
  | nil => exact ⟨acc, by simp [orientationTally, orientationPanels]⟩
  | cons job rest ih =>
    have h := sector_spec K job (hpanels job (by simp)) (hsections job (by simp)) rule degree scale hrule
    dsimp only at h
    let out := orientationSector job scale rule
    let subtotal := (out.2.1 : Rat) / (rule.denominator^2 * job.nr * job.nt : Nat)
    obtain ⟨total, heval, hlow, hhigh⟩ := ih
      (fun j hj => hpanels j (List.mem_cons_of_mem _ hj))
      (fun j hj => hsections j (List.mem_cons_of_mem _ hj)) (acc + subtotal) (count+out.2.2)
    refine ⟨total, ?_, ?_⟩
    · simp only [orientationTally, ← show out = orientationSector job scale rule from rfl]
      change (if out.1 = true then orientationTally rule scale rest (acc+subtotal)
        (count+out.2.2) else _) = _
      rw [ite_eq_left h.1, heval]
      have hcount : out.2.2 = (degree+1)^2 * (job.nr * job.nt) := h.2.1
      simp only [hcount, orientationPanels, List.map_cons, List.sum_cons]
      ring_nf
    · dsimp only at hlow hhigh ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        mul_add, add_div]
      have hcast : (subtotal : ℝ) = (out.2.1 : ℝ) /
          (rule.denominator^2 * job.nr * job.nt : Nat) := by simp [subtotal]
      rw [Rat.cast_add, hcast] at hlow hhigh
      have hlowHead := h.2.2.1
      have hhighHead := h.2.2.2
      rw [← show out = orientationSector job scale rule from rfl] at hlowHead hhighHead
      exact ⟨by linarith only [hlow, hlowHead], by linarith only [hhigh, hhighHead]⟩

-- BEGIN COMPARED ORIENTATION THEOREM

/-- For a positive-volume rational hull with valid volume charts, exact rational
section coefficients and bounded panel Taylor series, the evaluator counts its
orientation calls and encloses the volume-uniform mean at the requested precision. -/
theorem evaluateOrientations_encloses_mean (vertices : List (Fin 3 → Rat))
    (jobs : List OrientationJob) (target : Rat) (bits : Nat) (rule : OrientationRule)
    (hpositive : 0 < (volume (orientationHull vertices)).toReal)
    (hcharts : OrientationVolumeFormula (orientationHull vertices) jobs)
    (hpanels : ∀ job ∈ jobs, OrientationPanelsValid (orientationHull vertices) job)
    (hsections : ∀ job ∈ jobs, OrientationSectionsExact (orientationHull vertices) job)
    (htarget : 1 / (2 : Rat)^bits ≤ target)
    (hrule : rule.valid (orientationDegree jobs target)) :
    ∃ result : OrientationResult, evaluateOrientations jobs target rule = .ok result ∧
      result.evaluations = (orientationDegree jobs target + 1)^2 * orientationPanels jobs ∧
      result.evaluations ≤ (orientationDegree jobs 1 + bits + 1)^2 * orientationPanels jobs ∧
      (result.lower : ℝ) ≤ orientationMean (orientationHull vertices) ∧
      orientationMean (orientationHull vertices) ≤ (result.upper : ℝ) ∧
      result.upper - result.lower ≤ target := by
-- END COMPARED ORIENTATION THEOREM
  let K := orientationHull vertices
  let d := orientationDegree jobs target
  let m := (jobs.map OrientationJob.bound).sum
  let err := 4 * m / (2 : Rat)^d
  let scale := max 1 (2 * (jobs.length : Rat) / target).ceil.toNat
  have hscale : (0 : ℝ) < scale :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hmean := mean_eq_sector_integrals K jobs hcharts
  obtain ⟨total, heval, hlow, hhigh⟩ := tally_spec K jobs hpanels hsections rule d scale hrule 0 0
  simp only [Nat.zero_add] at heval
  let result : OrientationResult :=
    ⟨max 0 (total/scale-err), (total+jobs.length)/scale+err, (d+1)^2 * orientationPanels jobs⟩
  have hbudget := cubature_nodes_at_precision m target (orientationPanels jobs) jobs.length bits htarget
  have herr : (err : ℝ) = 4 * (jobs.map fun j => (j.bound : ℝ)).sum / 2^d := by
    simp [err, m, Rat.cast_list_sum, List.map_map, Function.comp_def]
  simp only [Rat.cast_zero, zero_add] at hlow hhigh
  rw [← hmean, ← herr] at hlow hhigh
  refine ⟨result, ?_, rfl, hbudget.2.1, ?_, ?_, ?_⟩
  · simp only [evaluateOrientations]
    change (orientationTally rule scale jobs 0 0 >>= _) = _
    rw [heval]
    rfl
  · have hnonneg : 0 ≤ orientationMean K :=
      div_nonneg (integral_nonneg fun _ => Real.sqrt_nonneg _) (pow_nonneg hpositive.le _)
    change ((max 0 (total/scale-err) : Rat) : ℝ) ≤ orientationMean K
    rw [Rat.cast_max, Rat.cast_zero]
    apply max_le hnonneg
    simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
    apply sub_le_iff_le_add.mpr
    exact (div_le_iff₀ hscale).2 (by linarith only [hlow])
  · change orientationMean K ≤ (((total+jobs.length)/scale+err : Rat) : ℝ)
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_natCast]
    apply sub_le_iff_le_add.mp
    exact (le_div_iff₀ hscale).2 (by linarith only [hhigh])
  · change (total+jobs.length)/scale+err - max 0 (total/scale-err) ≤ target
    have hw : 2*err + (jobs.length : Rat)/scale ≤ target := hbudget.2.2
    linarith only [hw, le_max_right (0 : Rat) (total/scale-err), add_div total (jobs.length : Rat) (scale : Rat)]

/-- Interpret the rational point array used by the executable as Cartesian vertices. -/
def orientationVertices (vs : Array PolytopeGeometry.Point) : List (Fin 3 → Rat) :=
  vs.toList.map fun v => ![v.x,v.y,v.z]

/-- The hypotheses on sector geometry imply enclosure and the quadratic bound
for any successful call to the vertex-input certifier. -/
theorem certifiedCounted_encloses_mean
    (vs : Array PolytopeGeometry.Point) (vol target : Rat) (bits : Nat)
    (result : OrientationResult)
    (hpositive : 0 < (volume (orientationHull (orientationVertices vs))).toReal)
    (hcharts : OrientationVolumeFormula (orientationHull (orientationVertices vs))
      (orientationJobs vs vol))
    (hpanels : ∀ job ∈ orientationJobs vs vol, OrientationPanelsValid
      (orientationHull (orientationVertices vs)) job)
    (hsections : ∀ job ∈ orientationJobs vs vol, OrientationSectionsExact
      (orientationHull (orientationVertices vs)) job)
    (htarget : 1 / (2 : Rat)^bits ≤ target)
    (hrun : certifiedCounted vs vol target = .ok result) :
    let jobs := orientationJobs vs vol
    result.evaluations = (orientationDegree jobs target + 1)^2 * orientationPanels jobs ∧
      result.evaluations ≤ (orientationDegree jobs 1 + bits + 1)^2 * orientationPanels jobs ∧
      (result.lower : ℝ) ≤ orientationMean (orientationHull (orientationVertices vs)) ∧
      orientationMean (orientationHull (orientationVertices vs)) ≤ (result.upper : ℝ) ∧
      result.upper - result.lower ≤ target := by
  let jobs := orientationJobs vs vol
  let cfg := makePlan jobs target
  have hcore : ∃ rule : OrientationRule, rule.valid cfg.degree ∧
      evaluateOrientations jobs target rule = .ok result := by
    by_cases hinvalid : (vol ≤ 0 ∨ target ≤ 0) ∨ vs.size < 4
    · simp [certifiedCounted, hinvalid] at hrun
    by_cases hbound : cfg.bound ≤ target
    · have hrun' : (checkedOrientationRule cfg.degree >>= fun rule =>
            evaluateOrientations jobs target rule.val) = .ok result := by
        simpa [certifiedCounted, jobs, cfg, hinvalid, hbound, bind, Except.bind] using hrun
      cases h : checkedOrientationRule cfg.degree with
      | error message => simp [h, bind, Except.bind] at hrun'
      | ok rule => exact ⟨rule.val, rule.property, by simpa [h, bind, Except.bind] using hrun'⟩
    · simp [certifiedCounted, jobs, cfg, hinvalid, hbound] at hrun
  obtain ⟨rule, hvalid, heval⟩ := hcore
  obtain ⟨out, hout, hspec⟩ := evaluateOrientations_encloses_mean (orientationVertices vs)
    jobs target bits rule hpositive hcharts hpanels hsections htarget hvalid
  rw [heval, Except.ok.injEq] at hout
  exact hout ▸ hspec

end

end RandomTriangle.PolytopeCubature
