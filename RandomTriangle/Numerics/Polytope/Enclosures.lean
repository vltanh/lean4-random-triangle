module

public import RandomTriangle.Numerics.Polytope.Moments
public import RandomTriangle.Numerics.Polytope.Distribution

public section

/-! Rational enclosures of odd moments from exact even moments. All polynomial
coefficients and node values are rational. The error proofs are in the paper. -/

namespace RandomTriangle.PolytopeEnclosure

open PolytopeGeometry

/-- Sharp upper bound on squared area, attained at a triple of hull vertices. -/
def maxAreaSquared (vs : Array Point) : Rat := Id.run do
  let mut squared : Rat := 0
  for i in [:vs.size] do
    for j in [i+1:vs.size] do
      let edge := vs[j]!.sub vs[i]!
      for k in [j+1:vs.size] do
        let cross := edge.cross (vs[k]!.sub vs[i]!)
        squared := max squared (cross.dot cross / 4)
  return squared

/-- Rational upper bound on area, rounding the square root outwards. -/
def maxAreaBound (vs : Array Point) : Rat := Id.run do
  let squared := maxAreaSquared vs
  let scale := 2^32
  let radicand := squared.num.natAbs * squared.den * scale^2
  let root := Nat.sqrt radicand
  let upper := if root^2 == radicand then root else root+1
  return (upper : Rat) / (squared.den * scale : Nat)

private abbrev Poly := Array Rat

private def shifted (p : Poly) (c : Rat) : Poly :=
  (Array.range (p.size+1)).map fun i =>
    (if i == 0 then (0 : Rat) else p[i-1]!) - c * p[i]?.getD 0

private def expectation (moments coeffs : Array Rat) : Rat :=
  (Array.range coeffs.size).foldl (fun v i => v + coeffs[i]! * moments[i]!) 0

/-- At each node t the interpolant takes the value t at t². Double nodes
also impose the derivative 1/(2t). -/
private def hermite (nodes : Array Rat) : Poly := Id.run do
  let mut divided := nodes
  let mut diagonal := #[nodes[0]!]
  for k in [1:nodes.size] do
    divided := (Array.range (nodes.size-k)).map fun i =>
      let a := nodes[i]!
      let b := nodes[i+k]!
      if a == b then 1 / (2*a) else (divided[i+1]! - divided[i]!) / (b^2-a^2)
    diagonal := diagonal.push divided[0]!
  let mut p : Poly := #[diagonal.back!]
  for offset in [1:nodes.size] do
    let i := nodes.size-1-offset
    p := shifted p (nodes[i]!^2)
    p := p.set! 0 (p[0]! + diagonal[i]!)
  return p

private def interpolationNodes (degree : Nat) (scale : Rat) (lower : Bool) : Array Rat := Id.run do
  let count := if lower then degree/2 else (degree+1)/2
  let mut nodes : Array Rat := if lower then #[0] else #[]
  for i in [1:count+1] do
    let t := scale * (i : Rat) / (count+1 : Nat)
    nodes := (nodes.push t).push t
  if nodes.size < degree+1 then nodes := nodes.push 1
  return nodes

/-- Inner products of two coefficient arrays under a nonnegative weighted law. -/
private def inner (moments p q : Poly) (shift : Nat := 0) : Rat := Id.run do
  let mut total := 0
  for i in [:p.size] do
    for j in [:q.size] do
      total := total + p[i]! * q[j]! * moments[i+j+shift]!
  return total

private def evalPoly (p : Poly) (x : Rat) : Rat :=
  p.foldr (fun c acc => c + x*acc) 0

/-- Orthogonal-polynomial roots suggest good interpolation nodes. Every accepted
rational node set gives a valid Hermite bound regardless of root accuracy. -/
private def momentNodes (moments : Poly) (degree : Nat) (lower : Bool) : Option Poly := do
  let pairs := if lower then degree/2 else (degree+1)/2
  let left := lower
  let right := (lower && degree%2 == 1) || (!lower && degree%2 == 0)
  let offset := if left then 1 else 0
  let weighted := (Array.range (moments.size - offset - (if right then 1 else 0))).map fun i =>
    if right then moments[i+offset]! - moments[i+offset+1]! else moments[i+offset]!
  let mut polys : Array Poly := #[#[1]]
  let mut previousNorm : Rat := 1
  for j in [:pairs] do
    let current := polys.back!
    let norm := inner weighted current current
    if norm ≤ 0 then return ← none
    let α := inner weighted current current 1 / norm
    let p := shifted current α
    let prior := if j == 0 then #[] else polys[j-1]!
    let next := (Array.range p.size).map fun i => p[i]! - (norm/previousNorm)*prior[i]?.getD 0
    polys := polys.push next
    previousNorm := norm
  let countBelow (t : Rat) : Nat := Id.run do
    let mut variations := 0
    let mut positive := true
    for p in polys do
      let value := evalPoly p (t*t)
      if value != 0 then
        let sign : Bool := value > 0
        if sign != positive then variations := variations + 1
        positive := sign
    return pairs - variations
  let mut nodes := if left then #[0] else #[]
  for i in [1:pairs+1] do
    let mut a : Rat := 0
    let mut b : Rat := 1
    for _ in [:20] do
      let t := (a+b)/2
      if countBelow t < i then a := t else b := t
    let node := (a+b)/2
    if node ≤ nodes.back?.getD 0 || node ≥ 1 then return ← none
    nodes := (nodes.push node).push node
  if right then nodes := nodes.push 1
  return nodes

/-- The Chebyshev series for sqrt(y), normalized by its value at one.
The unnormalized tail is at most 1/(2n+1). The alternating tail at one
is bracketed by two consecutive partial sums. -/
private def chebyshevBounds (moments : Array Rat) (degree : Nat) : Rat × Rat := Id.run do
  let mut previous : Poly := #[1]
  let mut current : Poly := #[-1,2]
  let mut numerator := moments[0]!
  let mut denominator : Rat := 1
  for k in [1:degree+1] do
    let coeff : Rat := (if k % 2 == 1 then 2 else -2) / (4*(k : Rat)^2-1)
    numerator := numerator + coeff * expectation moments current
    denominator := denominator + coeff
    let next := (Array.range (current.size+1)).map fun i =>
      4*(if i == 0 then (0 : Rat) else current[i-1]!)
        - 2*current[i]?.getD 0 - previous[i]?.getD 0
    previous := current
    current := next
  let k := degree+1
  let nextDen := denominator + (if k % 2 == 1 then 2 else -2) / (4*(k : Rat)^2-1)
  let err := moments[0]! / (2*degree+1 : Nat)
  return (max 0 (numerator-err) / max denominator nextDen,
    (numerator+err) / min denominator nextDen)

/-- Given raw even moments m[k]=E[A^(2k)] and 0≤A≤bound, bound E[A^(2j+1)].
The caller supplies moments through j+degree. -/
def fromEvenMoments (raw : Array Rat) (bound : Rat) (j degree : Nat) :
    Except String (Rat × Rat) := do
  if degree == 0 || raw.size ≤ j+degree || bound ≤ 0 then
    throw "positive degree, a positive area bound, and sufficient even moments are required"
  let scale := bound^(2*j+1)
  let moments := (Array.range (degree+1)).map fun k => raw[j+k]! / bound^(2*(j+k))
  let (cl,cu) := chebyshevBounds moments degree
  let mut lo := cl
  let mut hi := min cu moments[0]!
  for nodeScale in ([1/8, 1/4, 1/2, 3/4, 1] : List Rat) do
    lo := max lo (expectation moments (hermite (interpolationNodes degree nodeScale true)))
    hi := min hi (expectation moments (hermite (interpolationNodes degree nodeScale false)))
  if let some nodes := momentNodes moments degree true then
    lo := max lo (expectation moments (hermite nodes))
  if let some nodes := momentNodes moments degree false then
    hi := min hi (expectation moments (hermite nodes))
  if hi < lo then throw "moment bounds are inconsistent"
  return (lo*scale,hi*scale)

/-- Lower binomial series and a rational tail majorant for a law on [0,1]
whose density is bounded by L. Repeated forward differences integrate (1-x)^n
against x^(j+1) times the law without converting to monomial coefficients. -/
private def densitySeries (raw : Poly) (bound volume : Rat) (j n : Nat) : Rat × Rat := Id.run do
  let cap := PolytopeDistribution.densityUpper (bound^2) volume
  let scale := bound^(2*j+1)
  let mut row := (Array.range n).map fun k => raw[j+1+k]! / bound^(2*(j+1+k))
  let mut total : Rat := 0
  let mut weight : Rat := 1
  for k in [:n] do
    total := total + weight*row[0]!
    row := (Array.range (row.size-1)).map fun i => row[i]! - row[i+1]!
    weight := weight * (2*k+1 : Nat) / (2*(k+1) : Nat)
  let mut beta : Rat := 1
  for k in [1:j+2] do
    beta := beta * (k : Rat) / (n+k : Nat)
  let tail := cap * weight * beta * 2 / (2*j+3 : Nat)
  return (scale*total, scale*(total+tail))

/-- The decreasing density of A² makes it a mixture of uniforms on [0,w].
For the mixing variable W this gives E[W^k]=(k+1)E[A^(2k)]. -/
def convexOddBounds (raw : Array Rat) (bound volume : Rat) (j degree : Nat) :
    Except String (Rat × Rat) := do
  if volume ≤ 0 then throw "the polytope must have positive volume"
  let (lo,hi) ← fromEvenMoments raw bound j degree
  let mixed := raw.zipIdx.map fun (m,k) => (k+1 : Nat)*m
  let (mixLo,mixHi) ← fromEvenMoments mixed bound j degree
  let factor : Rat := 2 / (2*j+3 : Nat)
  let (binLo,binHi) := densitySeries raw bound volume j degree
  return (max binLo (max lo (factor*mixLo)), min binHi (min hi (factor*mixHi)))

end RandomTriangle.PolytopeEnclosure
