module

public import RandomTriangle.Numerics.SectionAlgebra
public import RandomTriangle.Numerics.Polytope.Hull
meta import RandomTriangle.Numerics.SectionAlgebra

public section

/-!
# Certified mean triangle area in a rational tetrahedron

The degree-48 rule and section weights are shared with the regular and
coordinate tetrahedron benchmarks in `scripts/TetrahedronCertificate.lean`. The
geometric reduction and analytic error estimates are given in the manuscripts.
-/

namespace RandomTriangle.TetrahedronNumerics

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
  RandomTriangle.SectionAlgebra.quadrature fun r =>
    let t := 1-r
    let x := 1-a*r
    let y := 1-b*t
    let l := 1 - a*r^2 - b*t^2
    l^5 - 4*(a+b-a*b)*l*(r*t*x*y)^2

def checkMiddle : Bool := Id.run do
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

def unitRule : Except String Rule := do
  let nodes := integerNodes.map (fun (n : Nat) => (n : Rat)/1024)
  let rule := nodes.map (fun x => (x, lagrangeWeight nodes x))
  unless rule.all (fun (x,w) => 0 ≤ x && x ≤ 1 && 0 < w) do
    throw "quadrature node or weight out of range"
  for k in [:49] do
    unless (rule.map (fun (x,w) => w * x^k)).sum == (1 : Rat)/(k+1 : Nat) do
      throw s!"quadrature failed for monomial of degree {k}"
  return rule

def composite (rule : Rule) (count : Nat) : Rule :=
  (List.range count).flatMap fun j =>
    rule.map fun (x,w) => (((j : Rat)+x)/count, w/count)

/-- The section weight, with s/u supplied separately to include the corner u=0. -/
def sectionWeight (s u ratio : Rat) : Rat :=
  let a := (u-s)/(1-s)
  let b := 1-ratio
  let upper := (1-u)/(1-s)
  (s*ratio^5+(1-u)*upper^5)/11 + (u-s)*middle a b

abbrev Bounds := Rat × Rat

open PolytopeGeometry

/-- The numbers of panels per axis and points on the tensor grid, and the
one-coordinate disk radius and supremum used in Cauchy's error bound. -/
structure ArbitraryPlan where
  panelsPerAxis : Nat
  nodes : Nat
  radius : Rat
  bound : Rat
  quadratureError : Rat
  roundingScale : Nat
deriving Inhabited, Repr

private structure Quad where
  constant : Int
  s : Int
  u : Int
  ss : Int
  su : Int
  uu : Int
deriving Inhabited

private structure Shape where
  terms : Array Quad
  denominator : Nat
  radius : Rat
  bound : Rat

private def sqrtLower (x : Rat) : Rat :=
  let unit : Nat := 2^20
  let n := Nat.sqrt (x.num.natAbs * x.den * unit^2)
  (n : Rat)/(unit*x.den : Nat)

private def normOne (p : Point) : Rat :=
  let absQ := fun (r : Rat) => if r < 0 then -r else r
  absQ p.x + absQ p.y + absQ p.z

/-- The four cofactor vectors give the physical normal for every assignment
of heights: when the vertex heights are h_i it equals sum_i h_i K_i,
scaled by the signed tetrahedron determinant. -/
private def shape (tet : Tet) : Except String Shape := do
  let v := tet.vertices
  let b := tet.b.sub tet.a
  let c := tet.c.sub tet.a
  let d := tet.d.sub tet.a
  let det := b.dot (c.cross d)
  if det == 0 then throw "The tetrahedron has zero volume."
  let k₁ := c.cross d
  let k₂ := d.cross b
  let k₃ := b.cross c
  let k₀ : Point := ⟨-(k₁.x+k₂.x+k₃.x),-(k₁.y+k₂.y+k₃.y),-(k₁.z+k₂.z+k₃.z)⟩
  let kv := #[k₀,k₁,k₂,k₃]
  let gram := kv.map fun p => kv.map fun q => p.dot q
  let den := gram.foldl (fun n row => row.foldl (fun m x => m.lcm x.den) n) 1
  let g : Array (Array Int) := gram.map fun row => row.map fun x => x.num * Int.ofNat (den/x.den)
  let mut terms : Array Quad := #[]
  let mut derivativeProduct : Rat := 0
  for i in [:4] do
    for j in [:4] do
      if j == i then continue
      for k in [:4] do
        if k == i || k == j then continue
        let l := 6-i-j-k
        terms := terms.push ⟨g[l]![l]!, 2*g[l]![j]!, 2*g[l]![k]!,
          g[j]![j]!, 2*g[j]![k]!, g[k]![k]!⟩
        let edge := v[l]!.sub v[i]!
        let a := gram[j]![j]!
        let b' := gram[k]![k]!
        let maxSq := max (max a b') (a+b'+2*gram[j]![k]!)
        derivativeProduct := max derivativeProduct (maxSq * edge.dot edge)
  let radius := min (3/4 : Rat) ((999/1000 : Rat)*sqrtLower (4*det^2/derivativeProduct))
  let bound := (10^9 : Rat) * kv.foldl (fun m p => max m (normOne p)) 0
  return ⟨terms,den,radius,bound⟩

private def cubatureError (bound radius : Rat) (n : Nat) : Rat :=
  let q := 1/(2*radius*(n : Rat))
  4*bound*q^49/(1-q)

private def makePlan (s : Shape) (target : Rat) : Except String ArbitraryPlan := do
  if target ≤ 0 then throw "The requested width must be positive."
  let start := max 1 (1/s.radius).ceil.toNat
  let mut lo := start
  let mut hi := start * (1 + (32*s.bound/target).ceil.toNat)
  for _ in [:hi.log2+2] do
    if lo ≥ hi then break
    let mid := (lo+hi)/2
    if cubatureError s.bound s.radius mid ≤ target/4 then hi := mid else lo := mid+1
  let scale := max 1 (8/target).ceil.toNat
  let err := cubatureError s.bound s.radius lo
  unless 2*err + 4/(scale : Rat) ≤ target do throw "Could not certify requested width."
  return ⟨lo,(49*lo)^2,s.radius,s.bound,err,scale⟩

def arbitraryPlan (tet : Tet) (target : Rat) : Except String ArbitraryPlan := do
  makePlan (← shape tet) target

/-- Sum directed integer square roots for all twenty-four assignments of
the heights 0,s,u,1 to physical vertices. A common denominator is removed
before forming the quadratic expressions; no floating arithmetic is used. -/
private def arbitraryChart (shape : Shape) (scale : Nat) (s u ratio jac : Rat) : Nat := Id.run do
  let den := s.den.lcm u.den
  let a := s.num * (den/s.den : Nat)
  let b := u.num * (den/u.den : Nat)
  let d : Int := den
  let dd := d^2
  let ad := a*d
  let bd := b*d
  let aa := a^2
  let ab := a*b
  let bb := b^2
  let radScale := shape.denominator * scale^2
  let mut total := 0
  for term in shape.terms do
    let n := term.constant*dd+term.s*ad+term.u*bd+term.ss*aa+term.su*ab+term.uu*bb
    total := total + Nat.sqrt (n.toNat * radScale)
  let factor := (3/32 : Rat) * jac * sectionWeight s u ratio
  return (factor*(total : Rat)/(den*shape.denominator : Nat)).floor.toNat

/-- A rational enclosure of width at most target for an arbitrary nondegenerate
tetrahedron with rational vertices. The proof of the quadrature and rounding
bounds is in the accompanying manuscript. -/
def arbitraryMean (tet : Tet) (target : Rat) : Except String Bounds := do
  let shape ← shape tet
  let plan ← makePlan shape target
  unless checkMiddle do throw "middle-slab polynomial check failed"
  let rule := composite (← unitRule) plan.panelsPerAxis
  let mut total : Rat := 0
  for (x,wx) in rule do
    let s := x/2
    let mut row : Rat := 0
    for (y,wy) in rule do
      let u := (1+y)/2
      let l := arbitraryChart shape plan.roundingScale (s*y) s y s
      let r := arbitraryChart shape plan.roundingScale s u (s/u) (1/4)
      row := row + wy*(l+r : Nat)
    total := total + wx*row
  let scale := plan.roundingScale
  let err := plan.quadratureError
  return (max 0 (total/scale-err), (total+4)/scale+err)

end RandomTriangle.TetrahedronNumerics
