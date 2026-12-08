module

public import Std

public section

/-! Rational enclosures for the cumulative distribution of triangle area.

Set X = A²/B with a certified upper bound B. Conditional on X draw a binomial (n,X)
variable S. The law of S is exactly determined by the first n moments of X. Its binomial
CDF at k is decreasing in X. Comparing its value at the threshold to its expectation
therefore gives one upper and one lower bound on the desired probability. -/

namespace RandomTriangle.PolytopeDistribution

/-- Binomial coefficient by the integral recurrence
C(n,j+1) = C(n,j) (n-j)/(j+1). Symmetry halves the maximum loop length. -/
private def choose (n k : Nat) : Nat := Id.run do
  if n < k then return 0
  let mut coefficient := 1
  for j in [:min k (n-k)] do
    coefficient := coefficient*(n-j)/(j+1)
  return coefficient

private def binomialMass (moments : Array Rat) (n k : Nat) : Rat := Id.run do
  let mut sum : Rat := 0
  for j in [:n-k+1] do
    let term := (choose (n-k) j : Rat) * moments[k+j]!
    sum := if j % 2 == 0 then sum+term else sum-term
  return (choose n k : Rat)*sum

/-- Bound Pr(A ≤ areaThreshold) for a nonnegative area A, knowing its even moments
up to order 2n and an upper bound squaredBound ≥ A². No regularity assumption on the
law is needed for these bounds. The two endpoints converge at every continuity point. -/
def cdfBounds (moments : Array Rat) (squaredBound areaThreshold : Rat) :
    Except String (Rat × Rat) := do
  if moments.isEmpty || moments[0]! != 1 then throw "the zeroth moment must equal one"
  if squaredBound ≤ 0 then throw "the upper bound on squared area must be positive"
  if areaThreshold < 0 then return (0,0)
  let t := areaThreshold^2 / squaredBound
  if t ≥ 1 then return (1,1)
  let n := moments.size-1
  let normalized := moments.mapIdx fun j m => m/squaredBound^j
  let mut lo : Rat := 0
  let mut hi : Rat := 1
  if n ≥ 2 then
    let μ := normalized[1]!
    let variance := normalized[2]! - μ^2
    if variance < 0 then throw "the supplied moments have negative variance"
    -- The one-sided variance inequality often tightens coarse-degree bounds.
    if μ < t then lo := max lo ((t-μ)^2 / (variance + (t-μ)^2))
    if t < μ then hi := min hi (variance / (variance + (μ-t)^2))
  let mut mixed : Rat := 0
  let mut atThreshold : Rat := 0
  for k in [:n+1] do
    let mass := binomialMass normalized n k
    if mass < 0 then throw "the supplied moments give a negative binomial probability"
    mixed := mixed + mass
    atThreshold := atThreshold + (choose n k : Rat)*t^k*(1-t)^(n-k)
    if atThreshold > 0 then hi := min hi (mixed/atThreshold)
    if atThreshold < 1 then lo := max lo ((mixed-atThreshold)/(1-atThreshold))
  if mixed != 1 || atThreshold != 1 || lo > hi then
    throw "inconsistent binomial distribution bounds"
  return (lo,hi)

/-- A rational upper bound on the density of A² / squaredBound in a convex solid
of the specified positive volume. -/
def densityUpper (squaredBound volume : Rat) : Rat := Id.run do
  -- E[1/|X-Y|] ≤ 1/r + 2πr²/(3V) by integrating the excess over 1/r.
  -- A dyadic radius near the equal-volume ball radius keeps this bound practical.
  let mut r : Rat := 1
  for _ in [:(volume.den.log2+3)] do
    if r^3 > volume then r := r/2 else break
  for _ in [:(volume.num.natAbs.log2+3)] do
    if (2*r)^3 ≤ volume then r := 2*r else break
  let piUpper : Rat := 22/7
  let potential (q : Rat) := 1/q + 2*piUpper*q^2/(3*volume)
  return 12*piUpper*squaredBound/volume *
    min (potential (r/2)) (min (potential r) (potential (2*r)))

/-- On a three-dimensional convex body, the CDF of A² is concave and
has a geometric Lipschitz bound. Interpolate cumulative binomial masses
on the grid j/(n+1); the beta variance bounds the error uniformly. -/
def convexCDFBounds (moments : Array Rat) (squaredBound areaThreshold volume : Rat) :
    Except String (Rat × Rat) := do
  if volume ≤ 0 then throw "the polytope must have positive volume"
  let (genericLo,genericHi) ← cdfBounds moments squaredBound areaThreshold
  if areaThreshold ≤ 0 then return (0,0)
  let t := areaThreshold^2/squaredBound
  if t ≥ 1 then return (1,1)
  let n := moments.size-1
  if n == 0 then return (max t genericLo, genericHi)
  let m := (Array.range (n+1)).map fun k => moments[k]! / squaredBound^k
  let u := t*(n+1 : Nat)
  let j := u.floor.toNat
  let mut before := 0
  for k in [:j] do before := before + binomialMass m n k
  let lower := before + (u-j)*binomialMass m n j
  let lipschitz := densityUpper squaredBound volume
  let scale : Nat := 2^32
  let lowerRoot := Nat.sqrt ((n+1)*scale^2)
  let error := lipschitz * (scale : Rat) / (2*lowerRoot : Nat)
  return (max genericLo (max t lower), min genericHi (min (lipschitz*t) (lower+error)))

end RandomTriangle.PolytopeDistribution
