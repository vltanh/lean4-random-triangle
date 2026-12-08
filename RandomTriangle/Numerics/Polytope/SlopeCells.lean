module

public import RandomTriangle.Numerics.Polytope.Hull

public section

/-! Exact vertex-height arrangements on the three bounded charts of the projective
normal plane. Each chart is the square where the chosen normal coordinate is one
and the other two lie in [-1,1]. -/

namespace RandomTriangle.SlopeCells

open PolytopeGeometry

structure Slope where
  p : Rat
  q : Rat
deriving BEq, Inhabited, Repr

/-- An oriented chart uses the two coordinates following the selected one in cyclic order. -/
def height (v : Point) (axis : Nat) (s : Slope) : Rat :=
  match axis with
  | 0 => v.x+s.p*v.y+s.q*v.z
  | 1 => v.y+s.p*v.z+s.q*v.x
  | _ => v.z+s.p*v.x+s.q*v.y

private structure Cut where
  a : Rat
  b : Rat
  c : Rat
deriving BEq

private def Cut.value (l : Cut) (s : Slope) : Rat := l.a*s.p + l.b*s.q + l.c

/-- Normalize the zero line of a height difference. Constant forms cannot split a chart. -/
private def heightCut (axis : Nat) (x y : Point) : Option Cut := do
  let d := x.sub y
  let l : Cut := match axis with
    | 0 => ⟨d.y,d.z,d.x⟩
    | 1 => ⟨d.z,d.x,d.y⟩
    | _ => ⟨d.x,d.y,d.z⟩
  let scale := if l.a != 0 then l.a else l.b
  if scale == 0 then none else some ⟨l.a/scale,l.b/scale,l.c/scale⟩

private def lerp (a b : Slope) (t : Rat) : Slope :=
  ⟨a.p + t*(b.p-a.p), a.q + t*(b.q-a.q)⟩

private def square : Array Slope := #[⟨-1,-1⟩,⟨1,-1⟩,⟨1,1⟩,⟨-1,1⟩]

/-- Split only when there are vertices strictly on both sides. Traversing the
original boundary in order preserves the winding of both clipped polygons.
An endpoint on the cut is included once in each new boundary. -/
private def split (polygon : Array Slope) (l : Cut) : Array (Array Slope) := Id.run do
  let values := polygon.map l.value
  if !(values.any (· < 0) && values.any (0 < ·)) then return #[polygon]
  let mut positive := #[]
  let mut negative := #[]
  for i in [:polygon.size] do
    let j := (i+1)%polygon.size
    let u := values[i]!
    let v := values[j]!
    if u*v < 0 then
      let hit := lerp polygon[i]! polygon[j]! (u/(u-v))
      positive := positive.push hit
      negative := negative.push hit
    if 0 ≤ v then positive := positive.push polygon[j]!
    if v ≤ 0 then negative := negative.push polygon[j]!
  return #[positive,negative]

/-- All full-dimensional convex vertex-height-order cells, with CCW boundaries.
Chart boundaries and height ties have planar measure zero. -/
def cells (vertices : Array Point) (axis : Nat) : Array (Array Slope) := Id.run do
  let mut cuts : Array Cut := #[]
  for i in [:vertices.size] do
    for j in [i+1:vertices.size] do
      let some l := heightCut axis vertices[i]! vertices[j]! | continue
      if cuts.contains l then continue
      let values := square.map l.value
      if values.any (· < 0) && values.any (0 < ·) then cuts := cuts.push l
  let mut polygons := #[square]
  for l in cuts do
    polygons := polygons.flatMap fun polygon => split polygon l
  return polygons

structure Sector where
  axis : Nat
  v : Slope
  b : Slope
  c : Slope
  /-- Absolute doubled area of the sector's slope triangle. -/
  jac : Rat
deriving BEq, Inhabited, Repr

/-- Duffy parameterization on the unit square, collapsing r=0 to the vertex. -/
def Sector.eval (s : Sector) (r t : Rat) : Slope := lerp s.v (lerp s.b s.c t) r

def Sector.jacobian (s : Sector) (r : Rat) : Rat := r*s.jac

private def center (polygon : Array Slope) : Slope :=
  let s := polygon.foldl (fun a b => ⟨a.p+b.p,a.q+b.q⟩) (⟨0,0⟩ : Slope)
  ⟨s.p/polygon.size,s.q/polygon.size⟩

private def sector (axis : Nat) (v b c : Slope) : Sector :=
  let det := (b.p-v.p)*(c.q-v.q)-(b.q-v.q)*(c.p-v.p)
  ⟨axis,v,b,c,if det < 0 then -det else det⟩

/-- For every chamber edge, split the triangle joining it to the strict
interior point c at its midpoint. The two sectors use the original vertices
as their respective collapsed corners. Their interiors are disjoint. -/
def sectors (vertices : Array Point) (axis : Nat) : Array Sector := Id.run do
  let mut answer := #[]
  for polygon in cells vertices axis do
    let c := center polygon
    for i in [:polygon.size] do
      let v := polygon[i]!
      let w := polygon[(i+1)%polygon.size]!
      let b := lerp v w (1/2)
      answer := (answer.push (sector axis v b c)).push (sector axis w b c)
  return answer

end RandomTriangle.SlopeCells
