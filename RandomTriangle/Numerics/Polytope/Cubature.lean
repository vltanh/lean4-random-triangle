module

public import RandomTriangle.Numerics.Polytope.Orientation
public import RandomTriangle.Numerics.Polytope.Sections
public import RandomTriangle.Numerics.Polytope.SlopeCells

public section

/-! Angular cubature for the mean area. The floating mode uses the exact chamber topology.
The rational mode checks polynomial exactness and positive weights and encloses the radical
at each node. The complex continuation and the analytic error estimates are proved on paper. -/

namespace RandomTriangle.PolytopeCubature

open PolytopeGeometry PolytopeSections SlopeCells

private def asFloat (a : Rat) : Float :=
  let n := a.num.natAbs
  let d := a.den
  let pn := n.log2 - 55
  let pd := d.log2 - 55
  let f := ((n >>> pn).toUInt64.toFloat / (d >>> pd).toUInt64.toFloat).scaleB ((pn : Int)-pd)
  if a < 0 then -f else f

private structure FPoint where
  x : Float
  y : Float
  z : Float
deriving Inhabited

private structure FCorner where
  x : Float
  y : Float
  dx : Float
  dy : Float
deriving Inhabited

private def detFloat (poly : Array FCorner) (r : Float) : Float := Id.run do
  if poly.size < 3 then return 0
  let o := poly[0]!
  let ox := o.x+r*o.dx
  let oy := o.y+r*o.dy
  let mut x := 0.0
  let mut y := 0.0
  let mut mass := 0.0
  let mut mx := 0.0
  let mut my := 0.0
  let mut mxx := 0.0
  let mut mxy := 0.0
  let mut myy := 0.0
  for a in poly do
    let u := a.x+r*a.dx-ox
    let v := a.y+r*a.dy-oy
    let d := x*v-y*u
    mass := mass+12*d
    mx := mx+4*d*(x+u)
    my := my+4*d*(y+v)
    mxx := mxx+2*d*(x*x+x*u+u*u)
    mxy := mxy+d*(2*x*y+x*v+u*y+2*u*v)
    myy := myy+2*d*(y*y+y*v+v*v)
    x := u
    y := v
  return (mass*(mxx*myy-mxy*mxy)-mx*(mx*myy-my*mxy)+my*(mx*mxy-my*mxx))/13824

/-- Six Gauss points integrate height polynomials of degree at most eleven. -/
private def heightRule : Array (Float × Float) :=
  #[(0.033765242898423975,0.08566224618958517),(0.16939530676686774,0.1803807865240693),
    (0.38069040695840155,0.23395696728634552),(0.6193095930415985,0.23395696728634552),
    (0.8306046932331322,0.1803807865240693),(0.966234757101576,0.08566224618958517)]

private def atFloat (vs : Array FPoint) (slabs : Array Slab) (p q : Float) : Float := Id.run do
  let hs := vs.map (fun v => v.z+p*v.x+q*v.y)
  let mut total := 0.0
  for s in slabs do
    let h := hs[s.low]!
    let width := hs[s.high]! - h
    let poly := s.polygon.map fun e =>
      let a := vs[e.i]!
      let b := vs[e.j]!
      let gap := hs[e.j]!-hs[e.i]!
      let lo := (h-hs[e.i]!)/gap
      let len := width/gap
      (⟨a.x+lo*(b.x-a.x), a.y+lo*(b.y-a.y), len*(b.x-a.x),len*(b.y-a.y)⟩ : FCorner)
    for (r,w) in heightRule do
      total := total + width*w*detFloat poly r
  return total*Float.sqrt (1+p*p+q*q)

private def legendre (n : Nat) (z : Float) : Float × Float := Id.run do
  let mut a := 1.0
  let mut b := z
  for k in [2:n+1] do
    let j := k.toUInt64.toFloat
    let c := ((2*j-1)*z*b-(j-1)*a)/j
    a := b
    b := c
  return (b,n.toUInt64.toFloat*(a-z*b)/(1-z*z))

private def gauss (n : Nat) : Array (Float × Float) := Id.run do
  let mut out := #[]
  for i in [:n] do
    let mut z := Float.cos (3.141592653589793*(i.toUInt64.toFloat+0.75)/(n.toUInt64.toFloat+0.5))
    for _ in [:12] do
      let (v,d) := legendre n z
      z := z-v/d
    let d := (legendre n z).2
    out := out.push ((z+1)/2,1/((1-z*z)*d*d))
  return out

/-- Floating-point estimate with order × order angular samples on each sector. -/
def estimate (vs : Array Point) (volume : Rat) (order : Nat) : Except String Float := do
  if volume ≤ 0 || order == 0 then throw "positive hull volume and quadrature order required"
  let rule := gauss order
  let mut total := 0.0
  for axis in [:3] do
    let mut previous : Option Slope := none
    let mut cell : Prepared := default
    let mut fp : Array FPoint := #[]
    for sec in sectors vs axis do
      if previous != some sec.c then
        cell := prepare vs axis sec.c.p sec.c.q
        fp := cell.vertices.map fun a => ⟨asFloat a.x,asFloat a.y,asFloat a.z⟩
        previous := some sec.c
      let vp := asFloat sec.v.p
      let vq := asFloat sec.v.q
      let bp := asFloat sec.b.p
      let bq := asFloat sec.b.q
      let cp := asFloat sec.c.p
      let cq := asFloat sec.c.q
      let jac := asFloat sec.jac
      for (r,wr) in rule do
        for (t,wt) in rule do
          let p := vp+r*((1-t)*(bp-vp)+t*(cp-vp))
          let q := vq+r*((1-t)*(bq-vq)+t*(cq-vq))
          total := total+wr*wt*jac*r*atFloat fp cell.slabs p q
  let value := total*3/asFloat (volume^3)
  unless value.isFinite && value ≥ 0 do
    throw "finite-precision geometry was singular; use exact arithmetic"
  return value

private def absQ (x : Rat) : Rat := if x < 0 then -x else x

private structure Column where
  a : Rat
  b : Rat
  c : Rat
deriving Inhabited

private def Column.sub (x y : Column) : Column := ⟨x.a-y.a,x.b-y.b,x.c-y.c⟩

private def Column.dr (x : Column) : Rat := max (absQ (x.b-x.a)) (absQ (x.c-x.a))

private def Column.dt (x : Column) : Rat := absQ (x.c-x.b)

private structure Radii where
  r : Rat
  t : Rat

private def reduceRadius (r lower change : Rat) : Rat :=
  if change == 0 then r else min r (lower/(2*change))

/-- At the original polygon vertex an isolated zero cancels the radial coordinate.
Two zeros force proportional affine numerator and denominator, since the ratio is bounded. -/
private def ratioRadii (radii : Radii) (den num : Column) : Radii := Id.run do
  let positive := [absQ den.a,absQ den.b,absQ den.c].filter (· != 0)
  if positive.length ≤ 1 then return radii
  let lower := positive.foldl min positive.head!
  if den.a == 0 then
    return ⟨radii.r, reduceRadius radii.t lower (max den.dt num.dt)⟩
  return ⟨reduceRadius radii.r lower (max den.dr num.dr),
    reduceRadius radii.t lower (max den.dt num.dt)⟩

private def panelCounts (sec : Sector) (cell : Prepared) : Nat × Nat := Id.run do
  let ps : Column := ⟨sec.v.p,sec.b.p,sec.c.p⟩
  let qs : Column := ⟨sec.v.q,sec.b.q,sec.c.q⟩
  let mut rad : Radii := ⟨reduceRadius 1 1 (ps.dr+qs.dr),reduceRadius 1 1 (ps.dt+qs.dt)⟩
  let hs := cell.vertices.map (fun v => (⟨PolytopeSections.height sec.v.p sec.v.q v,
     PolytopeSections.height sec.b.p sec.b.q v, PolytopeSections.height sec.c.p sec.c.q v⟩ : Column))
  for s in cell.slabs do
    for e in s.polygon do
      let d := hs[e.j]!.sub hs[e.i]!
      rad := ratioRadii rad d (hs[s.low]!.sub hs[e.i]!)
      rad := ratioRadii rad d (hs[s.high]!.sub hs[e.i]!)
  return ((1/rad.r).ceil.toNat,(1/rad.t).ceil.toNat)

private structure Task where
  sec : Sector
  cell : Prepared
  nr : Nat
  nt : Nat

private def tasks (vs : Array Point) : Array Task := Id.run do
  let mut out := #[]
  for axis in [:3] do
    let mut prev : Option Slope := none
    let mut cell : Prepared := default
    for sec in sectors vs axis do
      if prev != some sec.c then
        cell := prepare vs axis sec.c.p sec.c.q
        prev := some sec.c
      let (nr,nt) := panelCounts sec cell
      out := out.push ⟨sec,cell,nr,nt⟩
  return out

structure Plan where
  degree : Nat
  sectors : Nat
  nodes : Nat
  /-- Absolute width guaranteed by the analytic and rational-rounding bounds. -/
  bound : Rat
  /-- Maximum error of the exact-node quadrature before outward rounding. -/
  analyticError : Rat
  /-- Round complete positive slope integrands to multiples of 1/scale. -/
  scale : Nat
deriving Repr

/-- The exact sector callbacks and geometry-dependent panel counts used by certification. -/
def orientationJobs (vs : Array Point) (volume : Rat) : List OrientationJob :=
  let h := vs.foldl (fun x v => max x (max (absQ v.x) (max (absQ v.y) (absQ v.z)))) 1
  let bound := 1000 * ((vs.size : Rat)+1)^7 * (7*h)^11 / volume^3
  let factor := 3/volume^3
  (tasks vs).toList.map fun job =>
    let sec := job.sec
    ⟨⟨sec.axis % 3, Nat.mod_lt _ (by decide)⟩, (sec.v.p, sec.v.q), (sec.b.p, sec.b.q),
      (sec.c.p, sec.c.q), job.nr, job.nt, bound * sec.jac,
      fun r p q => factor * sec.jac * r * integratedDet job.cell p q⟩

private def makePlan (jobs : List OrientationJob) (target : Rat) : Plan :=
  let m := (jobs.map OrientationJob.bound).sum
  let degree := orientationDegree jobs target
  let err := 4*m/(2^degree)
  let scale := max 1 ((2*(jobs.length : Rat))/target).ceil.toNat
  ⟨degree,jobs.length,(degree+1)^2*orientationPanels jobs,
    2*err+(jobs.length : Rat)/scale,err,scale⟩

/-- Compute the work and error bound before starting the exact cubature. -/
def plan (vs : Array Point) (volume target : Rat) : Except String Plan := do
  if target ≤ 0 || volume ≤ 0 || vs.size < 4 then throw "positive tolerance and solid hull required"
  return makePlan (orientationJobs vs volume) target

/-- Sign of n! d^n P_n(u/d) using the Legendre recurrence over integers. -/
private def legendreSign (n : Nat) (u d : Int) : Int := Id.run do
  if n == 0 then return 1
  let mut a : Int := 1
  let mut b := u
  for k in [2:n+1] do
    let j : Int := k
    let c := (2*j-1)*u*b-(j-1)^2*d^2*a
    a := b
    b := c
  return b.sign

private def rootsAt (n mesh : Nat) : Array Rat := Id.run do
  let mut out := #[]
  let mut last := legendreSign n (-1) 1
  for i in [1:mesh+1] do
    let sig := legendreSign n (2*(i : Int)-(mesh : Int)) mesh
    if sig == 0 then
      out := out.push ((i : Rat)/mesh)
    else if last != 0 && sig != last then
      out := out.push ((2*(i : Rat)-1)/(2*mesh))
    last := sig
  return out

/-- Integrals of the Lagrange basis on [0,1]. Compute the common node polynomial once. -/
private def weightsAt (xs : Array Rat) :
    {rule : Array (Rat × Rat) // rule.size = xs.size} := Id.run do
  let mut poly : Array Rat := #[1]
  for x in xs do
    let mut next := Array.replicate (poly.size+1) (0 : Rat)
    for k in [:poly.size] do
      next := next.set! k (next[k]! - x*poly[k]!)
      next := next.set! (k+1) (next[k+1]! + poly[k]!)
    poly := next
  let rule := xs.map fun x => Id.run do
    let mut b : Rat := 0
    let mut top : Rat := 0
    let mut bottom : Rat := 0
    for j in [:xs.size] do
      let k := xs.size-j
      b := poly[k]! + x*b
      top := top + b/k
      bottom := x*bottom+b
    return (x,top/bottom)
  return ⟨rule, Array.size_map⟩

private instance (n : Nat) : Inhabited {rule : Array (Rat × Rat) // rule.size = n} :=
  ⟨⟨Array.replicate n (0, 0), Array.size_replicate⟩⟩

/-- As the mesh is refined these interior nodes converge to the distinct Gauss nodes.
The interpolatory weights then converge to the strictly positive Gauss weights. -/
private partial def positiveRule (n mesh : Nat) :
    {rule : Array (Rat × Rat) // rule.size = n} :=
  let xs := rootsAt n mesh
  if h : xs.size = n then
    let ⟨rule, hsize⟩ := weightsAt xs
    if rule.all (fun (x,w) => 0 < x && x < 1 && 0 < w) then ⟨rule, hsize.trans h⟩
    else positiveRule n (2*mesh)
  else positiveRule n (2*mesh)

private def checkMoments (n : Nat) (rule : Array (Rat × Rat)) : Except String Unit := do
  for k in [:n] do
    let moment := rule.foldl (fun a (x,w) => a+w*x^k) 0
    unless moment == (1 : Rat)/(k+1 : Nat) do throw "angular quadrature moment mismatch"

private def candidateRule (degree : Nat) : Array (Rat × Rat) :=
  let n := degree+1
  (positiveRule n (max 4 (2*n*n))).val

/-- Interior positive rational rule of the requested degree, verified on every monomial. -/
def checkedRule (degree : Nat) : Except String (Array (Rat × Rat)) := do
  let n := degree+1
  let rule := candidateRule degree
  checkMoments n rule
  return rule

/-- Check the rule in the integer representation used by the orientation loop. -/
def checkedOrientationRule (degree : Nat) :
    Except String {rule : OrientationRule // rule.valid degree} := do
  let rational := candidateRule degree
  let denominator := rational.foldl (fun d (_,w) => d.lcm w.den) 1
  let nodes := rational.toList.map (fun (x,w) => (x, w.num.toNat * (denominator/w.den)))
  let rule : OrientationRule := ⟨nodes, denominator⟩
  if hn : 0 < denominator then
    if hl : nodes.length = degree+1 then
      if hx : nodes.all (fun (x,_) => 0 < x && x < 1) then
        if hm : (List.range (degree+1)).all (fun k =>
            (nodes.map (fun (x,w) => (w : Rat) * x^k)).sum == (denominator : Rat)/(k+1 : Nat)) then
          return ⟨rule, hn, hl, fun u hu => by
            simpa using List.all_eq_true.mp hx u hu, fun k hk => by
              simpa using List.all_eq_true.mp hm k (List.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  throw "invalid integer orientation rule"

/-- Rational enclosure and the orientation calls made by the cubature loop. -/
def certifiedCounted (vs : Array Point) (volume target : Rat) : Except String OrientationResult :=
  if (volume ≤ 0 ∨ target ≤ 0) ∨ vs.size < 4 then
    .error "positive tolerance and solid hull required"
  else
    let jobs := orientationJobs vs volume
    let cfg := makePlan jobs target
    if cfg.bound ≤ target then
      (checkedOrientationRule cfg.degree).bind fun rule => evaluateOrientations jobs target rule.val
    else .error "cubature tolerance planning failed"

/-- Endpoints of the general rational mean interval. -/
def certified (vs : Array Point) (volume target : Rat) : Except String (Rat × Rat) := do
  let result ← certifiedCounted vs volume target
  return (result.lower, result.upper)

end RandomTriangle.PolytopeCubature
