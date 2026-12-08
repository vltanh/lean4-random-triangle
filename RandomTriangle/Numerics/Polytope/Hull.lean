module

public import Std

public section

/-! Exact tetrahedralization of the convex hull of finite rational points in three dimensions. -/

namespace RandomTriangle.PolytopeGeometry

structure Point where
  x : Rat
  y : Rat
  z : Rat
deriving BEq, Inhabited, Repr

structure Tet where
  a : Point
  b : Point
  c : Point
  d : Point
deriving BEq, Inhabited, Repr

def Tet.vertices (t : Tet) : Array Point := #[t.a, t.b, t.c, t.d]

def Point.sub (a b : Point) : Point := ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩

def Point.dot (a b : Point) : Rat := a.x*b.x + a.y*b.y + a.z*b.z

def Point.cross (a b : Point) : Point :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩

/-- The three-dimensional Lebesgue volume; vertex order is immaterial. -/
def Tet.volume (t : Tet) : Rat :=
  let det := (t.b.sub t.a).dot ((t.c.sub t.a).cross (t.d.sub t.a))
  (if det < 0 then -det else det) / 6

def hullVolume (ts : Array Tet) : Rat := ts.foldl (fun v t => v + t.volume) 0

private def lexPoint (p q : Point) : Bool :=
  if p.x != q.x then p.x < q.x else if p.y != q.y then p.y < q.y else p.z ≤ q.z

private structure Plane where
  normal : Point
  height : Rat
deriving BEq

/-- Scale the first nonzero component to one, identifying both signs of the plane normal. -/
private def planeThrough (a b c : Point) : Option Plane := do
  let n := (b.sub a).cross (c.sub a)
  let scale := if n.x != 0 then n.x else if n.y != 0 then n.y else n.z
  if scale == 0 then none else
    let v : Point := ⟨n.x/scale, n.y/scale, n.z/scale⟩
    some ⟨v, v.dot a⟩

private def Plane.side (f : Plane) (p : Point) : Rat := f.normal.dot p - f.height

/-- Drop a coordinate whose coefficient in the plane equation is nonzero.
The remaining two coordinates give a one-to-one affine chart on the plane. -/
private def Plane.project (f : Plane) (p : Point) : Rat × Rat :=
  if f.normal.x != 0 then (p.y,p.z) else if f.normal.y != 0 then (p.x,p.z) else (p.x,p.y)

private def Plane.turn (f : Plane) (a b c : Point) : Rat :=
  let (ax,ay) := f.project a
  let (bx,by') := f.project b
  let (cx,cy) := f.project c
  (bx-ax)*(cy-ay) - (by'-ay)*(cx-ax)

/-- Update one monotone chain. Its rightmost point is at the head of the list. -/
private def pushChain (f : Plane) (p : Point) : List Point → List Point
  | b :: a :: rest =>
    if f.turn a b p ≤ 0 then pushChain f p (a :: rest) else p :: b :: a :: rest
  | chain => p :: chain

private def faceCorners (f : Plane) (points : Array Point) : Array Point :=
  let onFace := points.toList.filter fun p => f.side p == 0
  let sorted := onFace.mergeSort fun p q =>
    let a := f.project p
    let b := f.project q
    if a.1 != b.1 then a.1 < b.1 else a.2 ≤ b.2
  let chain := fun (ps : List Point) =>
    ((ps.foldl (fun acc p => pushChain f p acc) []).reverse).dropLast
  ((chain sorted) ++ (chain sorted.reverse)).toArray

/-- Boundary facets of the convex hull, as outward-oriented polygon cycles. Test
one-sidedness for each candidate supporting plane and retain it once. On its
plane the monotone chain removes interior and collinear inputs. -/
def facets (input : Array Point) : Except String (Array (Array Point)) := do
  let points := (input.toList.mergeSort lexPoint).eraseDups.toArray
  if points.size < 4 then throw "The convex hull must have dimension three."
  let mut planes : Array Plane := #[]
  let mut surface : Array (Array Point) := #[]
  for i in [:points.size] do
    for j in [i+1:points.size] do
      for k in [j+1:points.size] do
        let some f := planeThrough points[i]! points[j]! points[k]! | continue
        if planes.contains f then continue
        let some witness := points.find? (fun p => f.side p != 0) | continue
        let interiorSide := f.side witness
        if !(points.all fun p => 0 ≤ interiorSide * f.side p) then continue
        planes := planes.push f
        let cycle := faceCorners f points
        let a := cycle[0]!
        let n := (cycle[1]!.sub a).cross (cycle[2]!.sub a)
        if n.dot (witness.sub a) > 0 then
          surface := surface.push cycle.reverse
        else
          surface := surface.push cycle
  if surface.isEmpty then throw "The convex hull must have dimension three."
  return surface

/-- Given the boundary returned by `facets`, cone each polygon fan to the
lexicographically least vertex. Faces incident to this vertex would contribute
zero volume and are omitted. -/
def triangulateFacets (surface : Array (Array Point)) : Array Tet := Id.run do
  let some first := surface[0]? | return #[]
  let some seed := first[0]? | return #[]
  let apex := surface.foldl (fun a face =>
    face.foldl (fun b p => if lexPoint p b then p else b) a) seed
  let mut tetrahedra : Array Tet := #[]
  for face in surface do
    if face.contains apex then continue
    for h in [1:face.size-1] do
      tetrahedra := tetrahedra.push ⟨apex, face[0]!, face[h]!, face[h+1]!⟩
  return tetrahedra

/-- Disjoint-interior tetrahedralization of the convex hull of unordered points.
Repeated points and points in faces, edges, or the interior are accepted. -/
def tetrahedralize (input : Array Point) : Except String (Array Tet) := do
  return triangulateFacets (← facets input)

/-- Recognize a Euclidean cube in any orientation, returning its squared edge length.
At a corner the three nearest vertices give its orthogonal edges. Verify every subset sum. -/
def cubeEdgeSquared? (vs : Array Point) : Option Rat := do
  guard (vs.size == 8)
  let a := vs[0]!
  let diffs := vs.map (·.sub a)
  let lengths := (diffs.map fun v => v.dot v).filter (· > 0)
  let side ← lengths.toList.min?
  let #[u,v,w] := diffs.filter (fun d => d.dot d == side) | none
  guard (u.dot v == 0 && v.dot w == 0 && w.dot u == 0)
  let add (p q : Point) : Point := ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩
  guard ([add u v, add v w, add w u, add (add u v) w].all diffs.contains)
  return side

end RandomTriangle.PolytopeGeometry
