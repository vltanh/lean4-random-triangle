module

public import CubeTriangle.SectionAlgebra
meta import CubeTriangle.SectionAlgebra

public section

/-!
# Rational evaluation of the plane-section series

Run `lake env lean --run Numerics.lean` for the 39-decimal enclosure in the
paper. All arithmetic is exact. The analytic justification of this faster
series is in the paper. The Palomar solution proves the rational series for
the cube mean independently, and does not import this executable.
-/

namespace CubeTriangle.Numerics

/-- A coefficient written as `rational + zeta * ζ(2)`. -/
structure Moment where
  rational : Rat
  zeta : Rat
  deriving Inhabited, BEq, Repr

open CubeTriangle.SectionAlgebra (corrections basePolynomial)

private def factorial (n : Nat) : Nat :=
  (List.range n).foldl (fun value i => value * (i+1)) 1

/-- For one nonnegative exponent b, the binomial expansion of (1-zv)^b terminates.
The beta-weighted binomial coefficient at j+1 equals the one at j times
-(b-j)/(r+j+2), including its alternating sign. -/
private def terminatingMoment (a : Int) (b r : Nat) : Rat := Id.run do
  let mut coefficient : Rat := 1 / (r+1 : Nat)
  let mut total : Rat := 0
  for j in [:b+1] do
    total := total + coefficient / (a + (r + j + 2 : Nat) : Int)
    coefficient := -coefficient * (b-j : Nat) / (r+j+2 : Nat)
  return total

/-- Sum the simple and double partial fractions for negative exponents. -/
private def negativeMoment (a b : Int) (r : Nat) : Moment := Id.run do
  let d := (-b).toNat
  let extra := (a + (r+2 : Nat)).toNat
  let factors := List.range' d (r+2-d)
  let repeated := factors.contains extra
  let poles := if repeated then factors else extra :: factors
  let mut rational : Rat := 0
  let mut zeta : Rat := 0
  for j in poles do
    let mut residue : Rat := (factorial r : Rat) / factorial (d-1)
    let mut derivative : Rat := 0
    for other in poles do
      if other != j then
        let difference : Rat := (other : Int) - (j : Int)
        residue := residue / difference
        derivative := derivative - 1 / difference
    if repeated then
      if j == extra then
        zeta := zeta + residue
        for k in [1:j] do
          rational := rational - residue / (k*k : Nat)
        residue := residue * derivative
      else
        residue := residue / ((extra : Int) - (j : Int))
    for k in [1:j] do
      rational := rational - residue / k
  return ⟨rational, zeta⟩

/-- The integral J_r(a,b) in formula (5), for the exponents generated below. -/
def triangleMoment (a b : Int) (r : Nat) : Moment :=
  let lo := min a b
  let hi := max a b
  if lo ≥ 0 then ⟨terminatingMoment hi lo.toNat r, 0⟩
  else if hi ≥ 0 then ⟨terminatingMoment lo hi.toNat r, 0⟩
  else negativeMoment lo hi r

/-- One row of Pascal's triangle from the successive binomial ratios. -/
private def binomialRow (k : Nat) : Array Nat := Id.run do
  let mut row := #[1]
  let mut value := 1
  for j in [:k] do
    value := value * (k-j) / (j+1)
    row := row.push value
  return row

private def angular (row : Array Nat) (j : Nat) : Rat := Id.run do
  let mut total : Rat := 0
  for i in [:row.size] do
    total := total + (row[i]! : Rat) / (2*i+j+1 : Nat)
  return total

/-- Rational and zeta(2) components of L[(p²+q²)^k]. -/
def orientationMoment (k : Nat) : Moment := Id.run do
  let row := binomialRow k
  let mut base := 210 * angular row 0 / (2*k+2 : Nat)
  for (j, c) in basePolynomial do
    base := base - (c : Rat) * angular row j / (2*k+3 : Nat)
  let mut rational : Rat := 0
  let mut zeta : Rat := 0
  for (r, m, c) in corrections do
    for i in [:k/2+1] do
      let value := triangleMoment ((2*i : Nat) - (m : Int)) ((2*(k-i) : Nat) - (m : Int)) r
      let mult : Rat := (c : Rat) * (row[i]! : Rat) * (if 2*i == k then 1 else 2)
      rational := rational + mult * value.rational
      zeta := zeta + mult * value.zeta
  return ⟨base / 420 - rational / 55440, -zeta / 55440⟩

/-- Weights of the uncentered orientation moments after truncation at N. -/
private def weights (N : Nat) : Array Rat := Id.run do
  let mut values := Array.replicate (N+1) (0 : Rat)
  let mut coefficient : Rat := 1
  for n in [:N+1] do
    let row := binomialRow n
    for k in [:n+1] do
      let term := coefficient * (row[k]! : Rat)
      values := values.modify k (fun w => if (n-k)%2 == 0 then w+term else w-term)
    coefficient := coefficient * (1 - (2*n : Int)) / (4*(n+1) : Nat)
  return values

/-- Consecutive alternating-series partial sums bracket arctan(1/q). -/
private def atanBounds (q count : Nat) : Rat × Rat := Id.run do
  let mut partialSum : Rat := 0
  let mut signedPower : Rat := 1 / (q : Rat)
  for j in [:count] do
    partialSum := partialSum + signedPower / (2*j+1 : Nat)
    signedPower := -signedPower / (q*q : Nat)
  let other := partialSum + signedPower / (2*count+1 : Nat)
  return (min partialSum other, max partialSum other)

/-- Outward enclosure, conditional on the geometric series and error bound proved on paper. -/
def enclosure (N : Nat) : Except String (Rat × Rat) := do
  let w := weights N
  let expectedZeta : Array Rat := #[0, 3/10, 24/35, 11/84, 1/231]
  let mut rational : Rat := 0
  let mut zeta : Rat := 0
  for k in [:N+1] do
    let m := orientationMoment k
    if k == 0 && m.rational != 719473/5821200 then throw "orientation mass mismatch"
    if m.zeta != expectedZeta[k]?.getD 0 then throw s!"unexpected zeta coefficient at {k}"
    rational := rational + w[k]! * m.rational
    zeta := zeta + w[k]! * m.zeta
  let digits := max 100 (N+12)
  let (a,b) := atanBounds 5 digits
  let (c,d) := atanBounds 239 (digits/2+1)
  let piBounds := [16*a-4*d, 16*b-4*c]
  let scale : Nat := 10^digits
  let root := Nat.sqrt (2*scale^2)
  let candidates := [root, root+1].flatMap fun (s : Nat) => piBounds.map fun p =>
    (s : Rat) / scale * (rational + zeta*p^2/6)
  let tail : Rat := 1 / (2^(N+1) : Nat)
  return (candidates.min?.getD 0 - tail, candidates.max?.getD 0 + tail)

/-- Fixed-width decimal display with directed rounding. -/
private def decimalBound (q : Rat) (places : Nat) (upper : Bool) : String :=
  let scale : Nat := 10^places
  let scaled := q * (scale : Rat)
  let n := if upper then scaled.ceil else scaled.floor
  let magnitude := n.natAbs
  let fraction := toString (magnitude % scale)
  let zeros := String.ofList (List.replicate (places-fraction.length) '0')
  (if n < 0 then "-" else "") ++ toString (magnitude / scale) ++ "." ++ zeros ++ fraction

def display (N : Nat) : IO Unit := do
  match enclosure N with
  | .error msg => throw (IO.userError msg)
  | .ok (lo, hi) =>
    IO.println s!"Lower bound: {decimalBound lo 45 false}"
    IO.println s!"Upper bound: {decimalBound hi 45 true}"
    if N == 132 then
      let reported : Rat := 151076027132377761877644836188464828565 / (10^39 : Nat)
      let tolerance : Rat := 1 / (2*10^39 : Nat)
      unless reported - tolerance < lo && lo ≤ hi && hi < reported + tolerance do
        throw (IO.userError "39-place enclosure check failed")
      IO.println "The enclosure gives 39 decimal places."

end CubeTriangle.Numerics

def main (args : List String) : IO Unit := do
  unless CubeTriangle.SectionAlgebra.checkSectionPolynomials do
    throw (IO.userError "A section polynomial disagrees with its integrated determinant")
  IO.println "Verified both section polynomials by exact interpolation."
  match args with
  | [] => CubeTriangle.Numerics.display 132
  | [degree] =>
    match degree.toNat? with
    | some n => CubeTriangle.Numerics.display n
    | none => throw (IO.userError "The degree must be a natural number")
  | _ => throw (IO.userError "usage: lean --run Numerics.lean [degree]")
