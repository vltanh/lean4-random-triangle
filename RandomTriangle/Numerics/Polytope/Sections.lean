module

public import RandomTriangle.Numerics.Polytope.Hull
public import RandomTriangle.Numerics.SectionAlgebra

public section

/-! Exact integration over the heights of parallel sections of a rational polytope.
A chamber description records which edges form each projected section polygon.
All subsequent evaluations in the open chamber use only rational arithmetic. -/

namespace RandomTriangle.PolytopeSections

open PolytopeGeometry

structure XY where
  x : Rat
  y : Rat
deriving BEq, Inhabited, Repr

structure Edge where
  i : Nat
  j : Nat
deriving BEq, Inhabited, Repr

structure Slab where
  low : Nat
  high : Nat
  polygon : Array Edge
deriving Inhabited, Repr

structure Prepared where
  vertices : Array Point
  slabs : Array Slab
deriving Inhabited, Repr

/-- The selected coordinate becomes the vertical z-coordinate by cyclic permutation. -/
def toChart (axis : Nat) (v : Point) : Point :=
  match axis with
  | 0 => ⟨v.y, v.z, v.x⟩
  | 1 => ⟨v.z, v.x, v.y⟩
  | _ => v

def height (p q : Rat) (v : Point) : Rat := v.z + p*v.x + q*v.y

private def mix (a b : XY) (t : Rat) : XY :=
  ⟨a.x + t * (b.x-a.x), a.y + t * (b.y-a.y)⟩

private structure Corner where
  pos : XY
  edge : Edge
deriving Inhabited

private def before (a b : Corner) : Bool :=
  a.pos.x < b.pos.x || (a.pos.x == b.pos.x && a.pos.y < b.pos.y)

private def turn (a b c : Corner) : Rat :=
  (b.pos.x-a.pos.x)*(c.pos.y-a.pos.y) - (b.pos.y-a.pos.y)*(c.pos.x-a.pos.x)

private def addCorner (v : Corner) (a : Array Corner) : Array Corner := Id.run do
  let mut chain := a
  for _ in [:a.size] do
    if chain.size < 2 || turn chain[chain.size-2]! chain.back! v > 0 then break
    chain := chain.pop
  return chain.push v

private def boundary (points : Array Corner) : Array Edge := Id.run do
  let mut sorted := #[]
  for c in points.qsort before do
    if sorted.back?.all (fun d => d.pos != c.pos) then sorted := sorted.push c
  if sorted.size < 3 then return #[]
  let lower := sorted.foldl (fun a c => addCorner c a) #[]
  let upper := sorted.reverse.foldl (fun a c => addCorner c a) #[]
  return (lower.pop ++ upper.pop).map (·.edge)

private def intersection (points : Array Point) (hs : Array Rat) (e : Edge) (h : Rat) : XY :=
  let a := points[e.i]!
  let b := points[e.j]!
  mix ⟨a.x,a.y⟩ ⟨b.x,b.y⟩ ((h-hs[e.i]!)/(hs[e.j]!-hs[e.i]!))

/-- Use the edge candidates supplied for the unpermuted vertex array. Sampling the midpoint of
each open height interval identifies the extreme points and their cyclic order. -/
def prepareWithEdges (vertices : Array Point) (edges : Array Edge) (axis : Nat)
    (p q : Rat) : Prepared := Id.run do
  let vs := vertices.map (toChart axis)
  let hs := vs.map (height p q)
  let order := (Array.range vs.size).qsort (fun i j => hs[i]! < hs[j]!)
  let mut slabs := #[]
  for k in [1:order.size] do
    let low := order[k-1]!
    let high := order[k]!
    if hs[low]! == hs[high]! then continue
    let h := (hs[low]! + hs[high]!)/2
    let mut corners := #[]
    for e in edges do
      let a := hs[e.i]!
      let b := hs[e.j]!
      if (a < h && h < b) || (b < h && h < a) then
        corners := corners.push ⟨intersection vs hs e h, e⟩
    slabs := slabs.push ⟨low, high, boundary corners⟩
  return ⟨vs, slabs⟩

/-- All vertex pairs include every exterior edge. The convex hull of their crossings removes
diagonals, so no mesh or facet adjacency data is required. -/
def prepare (vertices : Array Point) (axis : Nat) (p q : Rat) : Prepared := Id.run do
  let mut edges := #[]
  for i in [:vertices.size] do
    for j in [i+1:vertices.size] do
      edges := edges.push ⟨i,j⟩
  return prepareWithEdges vertices edges axis p q

private structure Segment where
  start : XY
  finish : XY
deriving Inhabited

private structure IntegralSegment where
  x : Int
  y : Int
  dx : Int
  dy : Int
deriving Inhabited

private def commonDenominator (ss : Array Segment) : Nat :=
  ss.foldl (fun d s => (((d.lcm s.start.x.den).lcm s.start.y.den).lcm s.finish.x.den).lcm
    s.finish.y.den) 1

private def toIntegral (d : Nat) (s : Segment) : IntegralSegment :=
  let numerator (a : Rat) := a.num * (d / a.den : Nat)
  let x := numerator s.start.x
  let y := numerator s.start.y
  ⟨10*x,10*y,numerator s.finish.x-x,numerator s.finish.y-y⟩

/-- All eleven height nodes use integer coordinates over one common denominator 10*d. This
avoids rational gcds inside the polygon moment and determinant loops. -/
private def detAt (segments : Array IntegralSegment) (j : Int) : Int := Id.run do
  if segments.size < 3 then return 0
  let last := segments.back!
  let mut x := last.x+j*last.dx
  let mut y := last.y+j*last.dy
  let mut mass : Int := 0
  let mut mx : Int := 0
  let mut my : Int := 0
  let mut mxx : Int := 0
  let mut mxy : Int := 0
  let mut myy : Int := 0
  for s in segments do
    let u := s.x+j*s.dx
    let v := s.y+j*s.dy
    let d := x*v-y*u
    mass := mass+12*d
    mx := mx+4*d*(x+u)
    my := my+4*d*(y+v)
    mxx := mxx+2*d*(x*x+x*u+u*u)
    mxy := mxy+d*(2*x*y+x*v+u*y+2*u*v)
    myy := myy+2*d*(y*y+y*v+v*v)
    x := u
    y := v
  return mass*(mxx*myy-mxy*mxy) - mx*(mx*myy-my*mxy) + my*(mx*mxy-my*mxx)

/-- Exact value of ∫det M_h dh for an orientation inside its prepared chamber (also valid for
the very slope used in preparation when vertex heights tie). The projected moment matrix is
M_h = ∫(1,x,y)ᵀ(1,x,y) dx dy, and the height integrand is polynomial of degree at most ten
on each open slab. The closed quadrature nodes use the limits at its endpoints. -/
def integratedDet (cell : Prepared) (p q : Rat) : Rat := Id.run do
  let hs := cell.vertices.map (height p q)
  let mut total := 0
  for slab in cell.slabs do
    let low := hs[slab.low]!
    let high := hs[slab.high]!
    let segs := slab.polygon.map (fun e =>
      (⟨intersection cell.vertices hs e low, intersection cell.vertices hs e high⟩ : Segment))
    let d := commonDenominator segs
    let ints := segs.map (toIntegral d)
    let value := SectionAlgebra.quadrature (fun t => (detAt ints (10*t).num : Rat))
    total := total + (high-low) * value / ((10*d)^10 : Nat)
  return total/13824

end RandomTriangle.PolytopeSections
