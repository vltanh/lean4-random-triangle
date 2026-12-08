module

public import Lean.Data.Json
public import RandomTriangle.Numerics.Cube
public import RandomTriangle.Numerics.Polytope.Enclosures
public import RandomTriangle.Numerics.Polytope.Distribution
public import RandomTriangle.Numerics.Polytope.Cubature
public import RandomTriangle.Numerics.Octahedron
public import RandomTriangle.Numerics.Tetrahedron

public section

/-! Command-line evaluator for triangles in the convex hull of rational 3D points. -/
namespace RandomTriangle.PolytopeCLI

open Lean PolytopeGeometry

private def usage := "triangleMoments FILE COMMAND [arguments]\n\n" ++
  "  even ORDER             exact even raw moment (for example, even 4)\n" ++
  "  odd ORDER DEGREE       rigorous bounds on an odd raw moment\n" ++
  "  cdf AREA DEGREE        rigorous bounds on Pr[triangle area ≤ AREA]\n" ++
  "  mean [ORDER]           floating-point orientation quadrature (default 8)\n" ++
  "  plan TOLERANCE         work estimate for certified mean quadrature\n" ++
  "  certify TOLERANCE      rational mean interval of width ≤ TOLERANCE\n\n" ++
  "FILE is a JSON array of coordinate triples or an object with a vertices array.\n" ++
  "Coordinates and tolerances accept integers, exact JSON decimals or quoted fractions."

private def number (n : JsonNumber) : Rat := (n.mantissa : Rat) / (10^n.exponent : Nat)

private def parseRat (s : String) : Except String Rat := do
  match s.splitOn "/" with
  | [a,b] =>
    let some num := a.toInt? | throw s!"invalid numerator: {a}"
    let some den := b.toNat? | throw s!"invalid positive denominator: {b}"
    if den == 0 then throw "a denominator must be positive"
    return (num : Rat)/(den : Rat)
  | [_] =>
    let .num n ← Json.parse s | throw s!"expected an integer, decimal, or fraction: {s}"
    return number n
  | _ => throw s!"invalid rational: {s}"

private def coordinate : Json → Except String Rat
  | .num n => .ok (number n)
  | .str s => parseRat s
  | _ => .error "each coordinate must be a JSON number or a rational string"

private def points (document : Json) : Except String (Array Point) := do
  let raw ← match document with
    | .arr a => pure a
    | .obj _ => (← document.getObjVal? "vertices").getArr?
    | _ => throw "expected a vertices array"
  raw.mapM fun entry => do
    let values ← entry.getArr?
    if values.size != 3 then throw "each vertex must contain exactly three coordinates"
    return ⟨← coordinate values[0]!, ← coordinate values[1]!, ← coordinate values[2]!⟩

private def natArg (value : String) : Except String Nat :=
  match value.toNat? with
  | some n => .ok n
  | none => .error s!"expected a nonnegative integer: {value}"

private structure Shape where
  vertices : Array Point
  tets : Array Tet
  volume : Rat
  scale : Rat

/-- Normalize the bounding box by a translation and one common length scale,
preserving Euclidean angles and preventing loss of small offsets in floating mode. -/
private def prepareShape (values : Array Point) : Except String Shape := do
  let faces ← facets values
  let mut vs := #[]
  for face in faces do
    for v in face do
      unless vs.contains v do vs := vs.push v
  let lo := vs.foldl (fun a b => ⟨min a.x b.x,min a.y b.y,min a.z b.z⟩) vs[0]!
  let hi := vs.foldl (fun a b => ⟨max a.x b.x,max a.y b.y,max a.z b.z⟩) vs[0]!
  let delta := hi.sub lo
  let length := max delta.x (max delta.y delta.z)
  if length ≤ 0 then throw "the hull must have positive volume"
  let normalize (v : Point) : Point :=
    ⟨(v.x-lo.x)/length,(v.y-lo.y)/length,(v.z-lo.z)/length⟩
  let tets := triangulateFacets (faces.map fun f => f.map normalize)
  let volume := hullVolume tets
  if volume ≤ 0 then throw "the hull must have positive volume"
  return ⟨vs.map normalize, tets, volume, length⟩

/-- Decimal JSON number with a specified number of significant digits, rounded outwards. -/
private def decimal (q : Rat) (upper : Bool := false) (digits : Nat := 16) : Json :=
  if q == 0 then .num 0 else Id.run do
    let places := digits + (toString q.den).length - (toString q.num.natAbs).length
    let u := q * (10^places : Nat)
    return .num ⟨if upper then u.ceil else u.floor, places⟩

private def interval (mode : String) (lo hi : Rat) (digits : Nat := 16) : Json :=
  Json.mkObj [("mode",mode), ("lower",decimal lo false digits), ("upper",decimal hi true digits)]

private def certifiedInterval (lo hi tolerance : Rat) : Except String Json := do
  if hi < lo || hi-lo > tolerance then throw "the result did not meet the requested tolerance"
  let places := max (16+(toString hi.den).length-(toString hi.num.natAbs).length)
    ((toString tolerance.den).length+4-(toString tolerance.num.natAbs).length)
  let a : JsonNumber := ⟨(lo*(10^places : Nat)).floor, places⟩
  let b : JsonNumber := ⟨(hi*(10^places : Nat)).ceil, places⟩
  if number b - number a > tolerance then throw "outward decimal rounding exceeded tolerance"
  return Json.mkObj [("mode","certified mean"),("lower",Json.num a),("upper",Json.num b)]

/-- A cheap exact-moment test often suffices for coarse tolerances. The later
angular method has a precision-dependent work bound even when this test fails. -/
private def quickMean (s : Shape) (target : Rat) : Except String (Option (Nat × Rat × Rat)) := do
  let limit := PolytopeEnclosure.maxAreaBound s.vertices
  if target < limit/256 then return none
  for degree in [2,4,5] do
    let raw ← PolytopeMoments.evenMoments s.tets degree
    let (lo,hi) ← PolytopeEnclosure.convexOddBounds raw limit s.volume 0 degree
    if hi-lo ≤ target then return some (degree,lo,hi)
  return none

/-- Decode a finite nonnegative binary64 result before rescaling with exact coordinates. -/
private def fromFloat (f : Float) : Except String Rat := do
  if !f.isFinite || f ≤ 0 then throw "nonpositive or nonfinite floating estimate; use certified arithmetic"
  let bits := f.toBits.toNat
  let exp : Nat := bits/2^52 % 2048
  let fraction : Nat := bits % 2^52
  if exp == 0 then return (fraction : Rat)/(2^1074 : Nat)
  let mantissa : Rat := (2^52+fraction : Nat)
  if exp < 1075 then return mantissa / (2^(1075-exp) : Nat)
  return mantissa * (2^(exp-1075) : Nat)

private def evaluate (s : Shape) (args : List String) : Except String Json := do
  let areaScale := s.scale^2
  match args with
  | ["even",k] =>
    let order ← natArg k
    if order % 2 != 0 then throw "even expects an even moment order"
    let value := (← PolytopeMoments.evenMoment s.tets (order/2))*areaScale^order
    return Json.mkObj [("order",toJson order),("exact",toString value)]
  | ["odd",k,n] =>
    let order ← natArg k
    let degree ← natArg n
    if order % 2 != 1 || degree == 0 then throw "odd expects an odd order and a positive degree"
    let j := order/2
    let raw ← PolytopeMoments.evenMoments s.tets (j+degree)
    let (lo,hi) ← PolytopeEnclosure.convexOddBounds raw
      (PolytopeEnclosure.maxAreaBound s.vertices) s.volume j degree
    return interval "odd moment bounds" (lo*areaScale^order) (hi*areaScale^order)
  | ["cdf",a,n] =>
    let cutoff ← parseRat a
    let degree ← natArg n
    if degree == 0 then throw "cdf expects a positive degree"
    let bound := PolytopeEnclosure.maxAreaSquared s.vertices
    if cutoff ≤ 0 then return interval "CDF bounds" 0 0
    if (cutoff/areaScale)^2 ≥ bound then return interval "CDF bounds" 1 1
    let raw ← PolytopeMoments.evenMoments s.tets degree
    let (lo,hi) ← PolytopeDistribution.convexCDFBounds raw bound (cutoff/areaScale) s.volume
    return interval "CDF bounds" lo hi
  | ["mean"] | ["mean",_] =>
    let k := args[1]?.getD "8"
    let order ← natArg k
    let value ← PolytopeCubature.estimate s.vertices s.volume order
    return Json.mkObj [("mode","floating mean estimate"),("order",toJson order),
      ("estimate",decimal ((← fromFloat value)*areaScale))]
  | [cmd,t] =>
    if cmd != "certify" && cmd != "plan" then throw usage
    let tol ← parseRat t
    if tol ≤ 0 then throw "tolerance must be positive"
    let scaledTol := (99/100 : Rat)*tol/areaScale
    if let some side := cubeEdgeSquared? s.vertices then
      let unitTol := scaledTol/side
      let degree := (max 1 ((4/unitTol).ceil.toNat)).log2+1
      if cmd == "plan" then
        return Json.mkObj [("backend","cube section series"),("degree",toJson degree)]
      unless SectionAlgebra.checkSectionPolynomials do throw "cube section polynomial mismatch"
      let (lo,hi) ← Numerics.enclosure degree
      return ← certifiedInterval (max 0 (lo*side*areaScale)) (hi*side*areaScale) tol
    if s.vertices.size == 4 then
      let tet : Tet := ⟨s.vertices[0]!,s.vertices[1]!,s.vertices[2]!,s.vertices[3]!⟩
      let special ← TetrahedronNumerics.arbitraryPlan tet scaledTol
      let general ← PolytopeCubature.plan s.vertices s.volume scaledTol
      if special.nodes ≤ general.nodes then
        if cmd == "plan" then
          return Json.mkObj [("backend","tetrahedron"),("nodes",toJson special.nodes)]
        let (lo,hi) ← TetrahedronNumerics.arbitraryMean tet scaledTol
        return ← certifiedInterval (lo*areaScale) (hi*areaScale) tol
    if let some radiusSq := OctahedronCubature.radiusSq? s.vertices then
      let standardTol := scaledTol/radiusSq
      if cmd == "plan" then
        let p ← OctahedronCubature.plan standardTol
        return Json.mkObj [("backend","regular octahedron"),("degree",toJson p.degree),
          ("nodes",toJson p.nodes)]
      let (lo,hi) ← OctahedronCubature.certified standardTol
      return ← certifiedInterval (lo*radiusSq*areaScale) (hi*radiusSq*areaScale) tol
    if let some (degree,lo,hi) ← quickMean s scaledTol then
      if cmd == "plan" then
        return Json.mkObj [("backend","even moments"),("moment_degree",toJson degree),
          ("nodes",toJson (0 : Nat)),("width_bound",decimal ((hi-lo)*areaScale) true)]
      return ← certifiedInterval (lo*areaScale) (hi*areaScale) tol
    if cmd == "plan" then
      let p ← PolytopeCubature.plan s.vertices s.volume scaledTol
      return Json.mkObj [("backend","polytope"),("degree",toJson p.degree),
        ("sectors",toJson p.sectors),("nodes",toJson p.nodes),
        ("width_bound",decimal (p.bound*areaScale) true)]
    let (lo,hi) ← PolytopeCubature.certified s.vertices s.volume scaledTol
    return ← certifiedInterval (lo*areaScale) (hi*areaScale) tol
  | _ => throw usage

def run (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then IO.println usage; return 0
  let path :: command := args | do IO.eprintln usage; return 2
  try
    let document ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let shape ← IO.ofExcept (prepareShape (← IO.ofExcept (points document)))
    let result ← IO.ofExcept (evaluate shape command)
    IO.println result.compress
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1

end RandomTriangle.PolytopeCLI

def main := RandomTriangle.PolytopeCLI.run
