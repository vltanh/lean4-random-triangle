module

public import CubeTriangle.SectionAlgebra
meta import CubeTriangle.SectionAlgebra

public section

/-!
# A rational cubature for the unit-edge regular and coordinate tetrahedra

Run `lake env lean --run TetrahedronNumerics.lean`. The two regular coordinate
charts, the degree bounds, and the complex-analytic cubature error estimate
are proved in the accompanying paper. This program verifies positivity and
exactness of the one-dimensional rule and computes outward rational bounds.
-/

namespace CubeTriangle.TetrahedronNumerics

/-- The integrated middle-slab polynomial in the elementary symmetric functions. -/
private def middle (a b : Rat) : Rat :=
  let z := a + b
  let v := a * b
  let c₀ := ((((-105*z+660)*z-1749)*z+2508)*z-2079)*z+1155
  let c₁ := ((484*z-2354)*z+4422)*z-3696
  let c₂ := (13*z-517)*z+1155
  (c₀ + v*(c₁ + v*(c₂ - 2*z*v))) / 1155

/-- Direct degree-ten integration of the quadrilateral determinant. -/
private def middleDirect (a b : Rat) : Rat :=
  CubeTriangle.SectionAlgebra.quadrature fun r =>
    let t := 1-r
    let x := 1-a*r
    let y := 1-b*t
    let l := 1 - a*r^2 - b*t^2
    l^5 - 4*(a+b-a*b)*l*(r*t*x*y)^2

private def checkMiddle : Bool := Id.run do
  for i in [:6] do
    for j in [:6] do
      let a := (i : Rat)/5
      let b := (j : Rat)/5
      unless middle a b == middleDirect a b do return false
  return true

private def integerNodes : List Nat :=
  [0, 1, 4, 10, 17, 27, 39, 53, 69, 86, 106, 127, 150, 174, 200, 228,
    256, 286, 316, 347, 379, 412, 445, 479, 512, 545, 579, 612, 645, 677,
    708, 738, 768, 796, 824, 850, 874, 897, 918, 938, 955, 971, 985, 997,
    1007, 1014, 1020, 1023, 1024]

abbrev Rule := List (Rat × Rat)

/-- Integrate one Lagrange interpolating basis polynomial on [0,1]. -/
private def lagrangeWeight (nodes : List Rat) (x : Rat) : Rat := Id.run do
  let mut poly : List Rat := [1]
  let mut denominator : Rat := 1
  for y in nodes do
    if x != y then
      poly := ((poly.map (fun c => -y*c)) ++ [0]).zipWith (· + ·) (0 :: poly)
      denominator := denominator * (x-y)
  return (poly.zipIdx.map fun (c,k) => c/(k+1 : Nat)).sum / denominator

private def unitRule : Except String Rule := do
  let nodes := integerNodes.map (fun (n : Nat) => (n : Rat)/1024)
  let rule := nodes.map (fun x => (x, lagrangeWeight nodes x))
  unless rule.all (fun (x,w) => 0 ≤ x && x ≤ 1 && 0 < w) do
    throw "quadrature node or weight out of range"
  for k in [:49] do
    unless (rule.map (fun (x,w) => w * x^k)).sum == (1 : Rat)/(k+1 : Nat) do
      throw s!"quadrature failed for monomial of degree {k}"
  return rule

private def panels : Nat := 8
private def scale : Nat := 10^50

private def composite (rule : Rule) : Rule :=
  (List.range panels).flatMap fun j =>
    rule.map fun (x,w) => (((j : Rat)+x)/panels, w/panels)

/-- The section weight, with s/u supplied separately to include the corner u=0. -/
private def sectionWeight (s u ratio : Rat) : Rat :=
  let a := (u-s)/(1-s)
  let b := 1-ratio
  let upper := (1-u)/(1-s)
  (s*ratio^5+(1-u)*upper^5)/11 + (u-s)*middle a b

/-- A nonnegative radical with its real coefficient, directed down to the grid. -/
private def radicalFloor (factor q : Rat) : Nat :=
  Nat.sqrt ((factor^2*q*(scale^2 : Nat)).floor.toNat)

/-- The regular tetrahedron uses one radical; averaging over the right-angle
vertex of the coordinate tetrahedron gives four radicals from the same slice. -/
private def chartFloors (s u ratio jac : Rat) : Nat × Nat :=
  let factor := ((9 : Rat)/8)*jac*sectionWeight s u ratio
  let t := 4*(s^2+u^2+1)-(s+u+1)^2
  let h := [0,s,u,1]
  let right := (h.map (fun a => radicalFloor (factor/2) ((h.map (fun b => (a-b)^2)).sum))).sum
  (radicalFloor factor t, right)

private def nodeFloors (x y : Rat) : Nat × Nat :=
  let u := x/2
  let v := (1+y)/2
  let left := chartFloors (u*y) u y u
  let center := chartFloors u v (u/v) (1/4)
  (left.1+center.1, left.2+center.2)

abbrev Bounds := Rat × Rat

/-- Each panel has positive weights. A tensor node uses two radicals for the
regular tetrahedron and eight for the coordinate tetrahedron. -/
def enclosures : Except String (Bounds × Bounds) := do
  unless checkMiddle do throw "middle-slab polynomial check failed"
  let rule := composite (← unitRule)
  let mut total : Rat := 0
  let mut rightTotal : Rat := 0
  for (x,wx) in rule do
    let mut row : Rat := 0
    let mut rightRow : Rat := 0
    for (y,wy) in rule do
      let (regular, right) := nodeFloors x y
      row := row + wy*(regular : Rat)
      rightRow := rightRow + wy*(right : Rat)
    total := total + wx*row
    rightTotal := rightTotal + wx*rightRow
  let err : Rat := (4*10^9 : Nat) * (12 : Rat)/(11*12^49 : Nat)
  return ((total/scale-err, (total+2)/scale+err),
    (rightTotal/scale-err, (rightTotal+8)/scale+err))

private def fixedDecimal (n : Nat) (digits : Nat) : String :=
  let d := 10^digits
  let f := toString (n%d)
  s!"{n/d}.{String.ofList (List.replicate (digits-f.length) '0')}{f}"

private def report (name : String) (interval : Bounds) (numerator : Nat) : IO Unit := do
  let (lo,hi) := interval
  let d : Nat := 10^45
  IO.println s!"{name} lower bound: {fixedDecimal (lo*d).floor.toNat 45}"
  IO.println s!"{name} upper bound: {fixedDecimal (hi*d).ceil.toNat 45}"
  let target : Rat := (numerator : Rat)/(10^39 : Nat)
  let tolerance : Rat := 1/(2*10^39 : Nat)
  unless target-tolerance < lo && lo ≤ hi && hi < target+tolerance do
    throw (IO.userError s!"{name}: 39-place certificate failed")

end CubeTriangle.TetrahedronNumerics

open CubeTriangle.TetrahedronNumerics in
def main : IO Unit := do
  match enclosures with
  | .error e => throw (IO.userError e)
  | .ok (regular,right) =>
    report "Regular tetrahedron" regular 43021225179604712053324985871784239980
    report "Coordinate tetrahedron" right 59178969212877485076139253828067627698
    IO.println "Certified 39 decimal places for both means."
