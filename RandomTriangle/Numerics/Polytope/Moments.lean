module

public import RandomTriangle.Numerics.Polytope.Hull
public import Std.Data.HashMap

public section

/-! Exact area moments for three independent uniform points in a tetrahedralized solid.

The coefficients of the product of four reciprocal linear forms give all coordinate moments
of one uniform tetrahedral point. Independence then evaluates a sparse integer polynomial
in three copies of those coordinates. All operations use exact arithmetic. -/

namespace RandomTriangle.PolytopeMoments

open RandomTriangle.PolytopeGeometry

private abbrev Polynomial := Std.HashMap Nat Int

/-- The coefficient array for the four tetrahedral factors. The entry with index
i + Bj + B²k represents x^i y^j z^k in the auxiliary generating variables. -/
private def tetraCoefficients (tet : Tet) (center : Point) (degree : Nat) : Array Rat := Id.run do
  let base := degree + 1
  let plane := base * base
  let mut coeffs : Array Rat := (Array.replicate (plane*base) 0).set! 0 1
  for v in tet.vertices do
    let x := v.x - center.x
    let y := v.y - center.y
    let z := v.z - center.z
    -- For one factor, new = old + (x X + y Y + z Z) new.
    for k in [:base] do
      for j in [:base-k] do
        for i in [:base-k-j] do
          let idx := i + base*j + plane*k
          let mut value := coeffs[idx]!
          if i > 0 then value := value + x*coeffs[idx-1]!
          if j > 0 then value := value + y*coeffs[idx-base]!
          if k > 0 then value := value + z*coeffs[idx-plane]!
          coeffs := coeffs.set! idx value
  return coeffs

private def centroid (tets : Array Tet) (volume : Rat) : Point := Id.run do
  let mut x : Rat := 0
  let mut y : Rat := 0
  let mut z : Rat := 0
  for tet in tets do
    let v := tet.volume
    x := x + v * (tet.a.x + tet.b.x + tet.c.x + tet.d.x)
    y := y + v * (tet.a.y + tet.b.y + tet.c.y + tet.d.y)
    z := z + v * (tet.a.z + tet.b.z + tet.c.z + tet.d.z)
  return ⟨x/(4*volume), y/(4*volume), z/(4*volume)⟩

/-- Multiply the generating coefficients by the barycentric moment factors and average
tetrahedra with their volume probabilities. Centering preserves every triangle area. -/
private def centeredPointMoments (tets : Array Tet) (volume : Rat) (degree : Nat) :
    Array Rat := Id.run do
  let base := degree + 1
  let center := centroid tets volume
  let mut sums : Array Rat := Array.replicate (base^3) 0
  for tet in tets do
    let coeffs := tetraCoefficients tet center degree
    let v := tet.volume
    for k in [:base] do
      for j in [:base-k] do
        for i in [:base-k-j] do
          let idx := i + base*j + base^2*k
          sums := sums.set! idx (sums[idx]! + v*coeffs[idx]!)
  let mut factorials : Array Nat := #[1]
  for n in [1:degree+4] do
    factorials := factorials.push (n * factorials.back!)
  for k in [:base] do
    for j in [:base-k] do
      for i in [:base-k-j] do
        let idx := i + base*j + base^2*k
        let num := 6 * factorials[i]! * factorials[j]! * factorials[k]!
        let den := factorials[i+j+k+3]!
        sums := sums.set! idx (sums[idx]! * num / ((den : Rat)*volume))
  return sums

/-- A single common denominator makes the much larger triangle contraction integral. -/
private def integerTable (values : Array Rat) : Nat × Array Int := Id.run do
  let mut denominator := 1
  for q in values do
    denominator := Nat.lcm denominator q.den
  return (denominator, values.map fun q => q.num * (denominator / q.den : Nat))

private def addCoefficient (p : Polynomial) (key : Nat) (value : Int) : Polynomial :=
  let total := p.getD key 0 + value
  if total == 0 then p.erase key else p.insert key total

/-- The numerator 4 A² in base-B packed monomial exponents. The projected signed
determinant is the six-term cyclic sum x₀y₁ + x₁y₂ + x₂y₀ − x₁y₀ − x₂y₁ − x₀y₂. -/
private def crossSquareTerms (base : Nat) : Array (Nat × Int) := Id.run do
  let code (point axis : Nat) := base^(3*point + axis)
  let mut poly : Polynomial := {}
  for (u,v) in [(1,2),(2,0),(0,1)] do
    let mut det : Array (Nat × Int) := #[]
    for point in [:3] do
      let next := (point+1)%3
      det := det.push (code point u + code next v, 1)
      det := det.push (code next u + code point v, -1)
    for (a,c) in det do
      for (b,d) in det do
        poly := addCoefficient poly (a+b) (c*d)
  return poly.toList.toArray

/-- Point relabeling preserves both the integral and the polynomial used in the next
multiplication. Merge terms from each orbit by sorting the three exponent triples. -/
private def symmetricKey (pointBase word : Nat) : Nat :=
  let x := word % pointBase
  let yz := word / pointBase
  let y := yz % pointBase
  let z := yz / pointBase
  let lo := min x y
  let hi := max x y
  min lo z + pointBase * (max lo (min hi z) + pointBase * max hi z)

private def multiplyArea (p : Polynomial) (area : Array (Nat × Int)) (pointBase : Nat) :
    Polynomial := Id.run do
  let mut out : Polynomial := {}
  for (monomial, coeff) in p do
    for (term, multiplier) in area do
      out := addCoefficient out (symmetricKey pointBase (monomial + term)) (coeff*multiplier)
  return out

private def contract (p : Polynomial) (pointBase : Nat) (table : Array Int) : Int := Id.run do
  let mut total := 0
  for (monomial, coeff) in p do
    let x := monomial % pointBase
    let yz := monomial / pointBase
    let y := yz % pointBase
    let z := yz / pointBase
    total := total + coeff * table[x]! * table[y]! * table[z]!
  return total

/-- Entry j is the exact expectation of A^(2j), including entry zero. The tetrahedra
must have disjoint interiors and represent the intended uniform solid. -/
def evenMoments (tets : Array Tet) (maxOrder : Nat) : Except String (Array Rat) := do
  let volume := hullVolume tets
  if volume ≤ 0 then throw "the tetrahedra have zero total volume"
  if maxOrder == 0 then return #[1]
  let degree := 2*maxOrder
  let base := degree + 1
  let pointBase := base^3
  let (den,table) := integerTable (centeredPointMoments tets volume degree)
  let terms := crossSquareTerms base
  let mut poly : Polynomial := ({} : Polynomial).insert 0 1
  let mut moments : Array Rat := #[1]
  let mut divisor := den^3
  for _ in [:maxOrder] do
    poly := multiplyArea poly terms pointBase
    divisor := divisor*4
    moments := moments.push (Rat.divInt (contract poly pointBase table) (divisor : Int))
  return moments

/-- Exact expectation of the even power A^(2j). -/
def evenMoment (tets : Array Tet) (j : Nat) : Except String Rat := do
  return (← evenMoments tets j)[j]!

end RandomTriangle.PolytopeMoments
