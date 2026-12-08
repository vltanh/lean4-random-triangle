module

public import RandomTriangle.Numerics.Polytope.Cubature

public section

/-! Symmetry-reduced mean area for the regular octahedron conv(±eᵢ).
The coefficient identity is verified against the general section construction. -/
namespace RandomTriangle.OctahedronCubature

open PolytopeGeometry

private def vertices : Array Point :=
  #[⟨1,0,0⟩,⟨-1,0,0⟩,⟨0,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩,⟨0,0,-1⟩]

/-- Identify the six distinct points as three orthogonal antipodal pairs.
The squared circumradius is exactly the area scale relative to conv(±e_i),
including rotated, reflected and translated regular octahedra. -/
def radiusSq? (vs : Array Point) : Option Rat := do
  if vs.size != 6 || vs.toList.eraseDups.length != 6 then return ← none
  let s := vs.foldl (fun a v => ⟨a.x+v.x,a.y+v.y,a.z+v.z⟩) (⟨0,0,0⟩ : Point)
  let center : Point := ⟨s.x/6,s.y/6,s.z/6⟩
  let ds := vs.map (fun v => v.sub center)
  let r := ds[0]!.dot ds[0]!
  if r == 0 then return ← none
  for v in ds do
    let opposite := (⟨-v.x,-v.y,-v.z⟩ : Point)
    if v.dot v != r || !ds.contains opposite then return ← none
    unless ds.all (fun w => w == v || w == opposite || v.dot w == 0) do return ← none
  return r

/-- Coefficient of p^i q^j is rows[i][j], with absent entries zero. -/
private def rows : Array (Array Int) := #[
  #[0, 0, 0, 0, 0, 1260, 1260, -22344, 59320, -71536, 41616, -9030, -70, -662, 362],
  #[0, 0, 0, 0, 6300, 12600, -105420, 137162, 8706, -135166, 92884, -15376, -3488, 124, 362],
  #[0, 0, 0, 12600, 44100, -196644, 86986, 186222, -50322, -205916, 147248, -22112, -2516, 786],
  #[0, 0, 12600, 75600, -183960, -59318, 219326, 132906, -184408, -122108, 138164, -24456, 902],
  #[0, 6300, 69300, -95760, -108310, 64014, 191530, -8014, -200674, 40406, 46410, -8690],
  #[1260, 32760, -37884, -42674, -41310, 94366, 82054, -108946, -12282, 20558, 4226],
  #[6300, -17220, 3118, -20902, 35686, 35462, -45362, 5386, 3314, 330],
  #[-4704, 8606, -6, 17534, -2530, -23402, 10242, -114, -378],
  #[2662, 282, 2798, -9812, -7292, 7588, -352, -242],
  #[-476, -1096, -3730, 650, 3850, -210, -300],
  #[-124, -194, 906, 1046, -214, -284],
  #[-14, 126, 154, -126, -140],
  #[28, 28, -28, -28]]

private def powers (n : Int) : Array Int := Id.run do
  let mut ps := #[1]
  for _ in [:15] do ps := ps.push (ps.back! * n)
  return ps

/-- P(A/D,B/D) times D^15, where all arguments are integers. -/
private def homogeneous (a b d : Int) : Int := Id.run do
  let ap := powers a
  let bp := powers b
  let dp := powers d
  let mut total := 0
  for i in [:rows.size] do
    let row := rows[i]!
    let mut val := 0
    for j in [:row.size] do val := val + row[j]! * bp[j]! * dp[15-i-j]!
    total := total + ap[i]! * val
  return total

private def slopeFraction (p q : Rat) : Nat × Nat × Nat :=
  let d := p.den.lcm q.den
  (p.num.toNat*(d/p.den),q.num.toNat*(d/q.den),d)

/-- For 0<q<p<1, returns integer numerator and denominator of the integrated
section determinant without introducing intermediate rational roundoff. -/
private def densityPair (a b d : Nat) : Int × Nat :=
  (homogeneous a b d * (d^4 : Nat),
    31185*(d+a)^5*(d-b)^4*(d+b)^5*(a+b)^5)

/-- Compare two rational functions on an exact polynomial interpolation grid.
After multiplication by the coarse common denominator, both sides have degree
at most 41 in each variable (see the manuscript). -/
def checkDensity (degree : Nat) : Bool := Id.run do
  let c := PolytopeSections.prepare vertices 2 (2/3) (1/3)
  -- Both grids lie inside the same chamber. Selecting at run time keeps
  -- this exact certificate off the initialization path of other CLI commands.
  let start := 62 + degree % 2
  for i in [:42] do
    for j in [:42] do
      let a := start+i
      let b := 2+j
      let p := (a : Rat)/145
      let q := (b : Rat)/145
      let (num,den) := densityPair a b 145
      if (num : Rat)/den != PolytopeSections.integratedDet c p q then return false
  return true

structure Plan where
  degree : Nat
  nodes : Nat
  error : Rat
  scale : Nat
deriving Repr

/-- Two panels per axis, with disk radius 3/4 and Taylor ratio 1/3. The rule
degree is selected for the requested absolute interval width. -/
def plan (target : Rat) : Except String Plan := do
  if target ≤ 0 then throw "The requested width must be positive."
  let size := rows.foldl (fun v row => row.foldl (fun t x => t+x.natAbs) v) 0
  let bound : Nat := size*4^15*8^19
  let need := (8*(bound : Rat)/target).ceil.toNat
  let mut lo := 1
  let mut hi := need.log2+2
  for _ in [:hi.log2+2] do
    if lo ≥ hi then break
    let m := (lo+hi)/2
    if 3^m ≥ need then hi := m else lo := m+1
  let err : Rat := 2*(bound : Rat)/(3^lo : Nat)
  let scale := max 1 (6/target).ceil.toNat
  unless 2*err+3/(scale : Rat) ≤ target do throw "unmet octahedron tolerance"
  return ⟨lo,(2*(lo+1))^2,err,scale⟩

/-- Integer lower approximation to the complete positive chart integrand. -/
private def chartFloor (p q jac : Rat) (scale : Nat) : Nat :=
  let (a,b,d) := slopeFraction p q
  let (num,den) := densityPair a b d
  let amp := 243 * scale * jac.num.toNat * num.toNat
  let base := 8 * jac.den * den * d
  Nat.sqrt ((amp^2*(d^2+a^2+b^2))/base^2)

/-- Normalized to the octahedron with radius one (vertices ±e_i). -/
def certified (target : Rat) : Except String (Rat × Rat) := do
  let cfg ← plan target
  unless checkDensity cfg.degree do throw "octahedron section polynomial verification failed"
  let rule ← PolytopeCubature.checkedRule cfg.degree
  let denom := rule.foldl (fun d (_,w) => d.lcm w.den) 1
  let mut grid := #[]
  for j in [:2] do
    for (x,w) in rule do
      grid := grid.push (((j : Rat)+x)/2, w.num.toNat * (denom/w.den))
  let mut total := 0
  for (x,wx) in grid do
    let mut sum := 0
    for (y,wy) in grid do
      let a := chartFloor (x/2) (x*y/2) (x/4) cfg.scale
      let b := chartFloor (1-x*y/2) (1-x/2) (x/4) cfg.scale
      let c := chartFloor ((1+x)/2) (y/2) (1/4) cfg.scale
      sum := sum + wy*(a+b+c)
    total := total + wx*sum
  let lower : Rat := (total : Rat)/(4*denom^2*cfg.scale : Nat)
  return (max 0 (lower-cfg.error), lower+3/(cfg.scale : Rat)+cfg.error)

end RandomTriangle.OctahedronCubature
