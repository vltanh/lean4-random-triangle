module

public import RandomTriangle.Numerics.Tetrahedron
meta import RandomTriangle.Numerics.Tetrahedron

public section

namespace RandomTriangle.TetrahedronNumerics

private def scale : Nat := 10^50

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

/-- Each panel has positive weights. A tensor node uses two radicals for the
regular tetrahedron and eight for the coordinate tetrahedron. -/
def enclosures : Except String (Bounds × Bounds) := do
  unless checkMiddle do throw "middle-slab polynomial check failed"
  let rule := composite (← unitRule) 8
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

def runBenchmarks : IO Unit := do
  match enclosures with
  | .error e => throw (IO.userError e)
  | .ok (regular,right) =>
    report "Regular tetrahedron" regular 43021225179604712053324985871784239980
    report "Coordinate tetrahedron" right 59178969212877485076139253828067627698
    IO.println "Certified 39 decimal places for both means."

end RandomTriangle.TetrahedronNumerics

/-- Reproduce the two 39-place tetrahedron benchmarks. -/
def main : IO Unit := RandomTriangle.TetrahedronNumerics.runBenchmarks
