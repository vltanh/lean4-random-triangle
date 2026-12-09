module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace RandomTriangle.PolytopeCubature

-- BEGIN SHARED ORIENTATION EVALUATOR

/-- A sector's Duffy chart and its exact rational coefficient before the slope radical.
The coefficient takes the radial coordinate and both evaluated slopes. -/
structure OrientationJob where
  axis : Fin 3
  v : Rat × Rat
  b : Rat × Rat
  c : Rat × Rat
  nr : Nat
  nt : Nat
  bound : Rat
  coefficient : Rat → Rat → Rat → Rat

/-- Duffy slopes, with the same formula over the rationals and the reals. -/
def orientationSlopes {R : Type*} [CommRing R] (cast : Rat → R)
    (job : OrientationJob) (r t : R) : R × R :=
  let p := cast job.v.1
  let q := cast job.v.2
  (p + r * (cast job.b.1 + t * (cast job.c.1 - cast job.b.1) - p),
   q + r * (cast job.b.2 + t * (cast job.c.2 - cast job.b.2) - q))

def orientationJacobian {R : Type*} [CommRing R] [LinearOrder R] (cast : Rat → R)
    (job : OrientationJob) : R :=
  |(cast job.b.1 - cast job.v.1) * (cast job.c.2 - cast job.v.2) -
    (cast job.b.2 - cast job.v.2) * (cast job.c.1 - cast job.v.1)|

def orientationDegree (jobs : List OrientationJob) (target : Rat) : Nat :=
  Nat.clog 2 (16 * (jobs.map OrientationJob.bound).sum / target).ceil.toNat

def orientationPanels (jobs : List OrientationJob) : Nat :=
  (jobs.map fun job => job.nr * job.nt).sum

/-- Nodes in the open unit interval, with natural numerators and a common denominator. -/
structure OrientationRule where
  nodes : List (Rat × Nat)
  denominator : Nat

def OrientationRule.valid (rule : OrientationRule) (degree : Nat) : Prop :=
  0 < rule.denominator ∧ rule.nodes.length = degree + 1 ∧
    (∀ x ∈ rule.nodes, 0 < x.1 ∧ x.1 < 1) ∧
    ∀ k ≤ degree, (rule.nodes.map (fun node => (node.2 : Rat) * node.1^k)).sum =
      (rule.denominator : Rat) / (k + 1 : Nat)

structure OrientationResult where
  lower : Rat
  upper : Rat
  evaluations : Nat
deriving Repr

def orientationNode (panels i : Nat) (x : Rat) : Rat := ((i : Rat) + x) / panels

def orientationGrid (panels : Nat) (rule : OrientationRule) : List (Rat × Nat) :=
  (List.range panels).flatMap fun i =>
    rule.nodes.map fun node => (orientationNode panels i node.1, node.2)

def orientationRounded (job : OrientationJob) (scale : Nat) (r t : Rat) : Bool × Nat :=
  let slopes := orientationSlopes id job r t
  let coefficient := job.coefficient r slopes.1 slopes.2
  (decide (0 ≤ coefficient),
    Nat.sqrt ((1+slopes.1^2+slopes.2^2)*(coefficient * scale)^2).floor.toNat)

/-- Weighted integer accumulation. The counter advances at the call to the section evaluator. -/
def orientationSum (grid : List (Rat × Nat)) (f : Rat → Bool × Nat × Nat) :
    Bool × Nat × Nat :=
  grid.foldl (fun (ok, total, count) (x,w) =>
    let (valid, value, calls) := f x
    (ok && valid, total + w * value, count + calls)) (true, 0, 0)

def orientationSector (job : OrientationJob) (scale : Nat) (rule : OrientationRule) :
    Bool × Nat × Nat :=
  let ts := orientationGrid job.nt rule
  orientationSum (orientationGrid job.nr rule) fun r =>
    orientationSum ts fun t =>
      let (ok, value) := orientationRounded job scale r t
      (ok, value, 1)

def orientationTally (rule : OrientationRule) (scale : Nat)
    (jobs : List OrientationJob) (total : Rat) (count : Nat) :
    Except String (Rat × Nat) :=
  match jobs with
  | [] => .ok (total, count)
  | job :: rest =>
    let (ok, value, calls) := orientationSector job scale rule
    if ok then
      orientationTally rule scale rest
        (total + (value : Rat) / (rule.denominator^2 * job.nr * job.nt : Nat)) (count + calls)
    else .error "section determinant unexpectedly negative"

/-- The orientation evaluator after geometric preprocessing and rule construction. -/
def evaluateOrientations (jobs : List OrientationJob) (target : Rat) (rule : OrientationRule) :
    Except String OrientationResult := do
  let degree := orientationDegree jobs target
  let error := 4 * (jobs.map OrientationJob.bound).sum / (2 : Rat)^degree
  let scale := max 1 (2 * (jobs.length : Rat) / target).ceil.toNat
  let (total, count) ← orientationTally rule scale jobs 0 0
  return ⟨max 0 (total/scale-error), (total+jobs.length)/scale+error, count⟩

-- END SHARED ORIENTATION EVALUATOR

end RandomTriangle.PolytopeCubature
