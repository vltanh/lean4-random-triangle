module

public import Std

public section

/-!
# Exact arithmetic for the two section polynomials

After multiplication by (pq)^5 the two sides of the cube section weight formula have total degree
at most 11. Each raw moment of bidegree (i,j) has degree at most i+j+2 in
(h,p,q). In each determinant product the three bidegrees sum to total order
4, giving degree 10. Integrating between linear knots adds at most one.
The 12 distinct values in each coordinate therefore determine each entire
bivariate polynomial. The two grids below lie strictly inside their chambers.
-/
namespace RandomTriangle.SectionAlgebra

def corrections : List (Nat × Nat × Int) :=
  [(11, 5, 40), (10, 5, 110), (9, 5, 110), (9, 4, -440), (8, 4, -693),
   (7, 4, -396), (7, 3, 1716), (6, 3, 924), (5, 2, -2772)]

def basePolynomial : List (Nat × Int) :=
  [(0, 140), (2, 84), (3, -40), (4, 19), (5, -5)]

@[expose] def weights : List Rat :=
  [16067, 106300, -48525, 272400, -260550, 427368,
    -260550, 272400, -48525, 106300, 16067]

/-- Closed eleven-node quadrature on [0,1]. -/
@[expose] def quadrature (f : Rat → Rat) : Rat :=
  (weights.zipIdx.map (fun (w,j) => w * f ((j : Rat) / 10))).sum / 598752

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- The weights integrate the eleven monomial basis functions to their exact moments. -/
theorem quadrature_monomials : ∀ k : Fin 11,
    quadrature (fun x => x ^ k.val) = 1 / ((k.val : Rat) + 1) := by decide +kernel

private structure Moments where
  mass : Rat := 0
  x : Rat := 0
  y : Rat := 0
  xx : Rat := 0
  xy : Rat := 0
  yy : Rat := 0

private def Moments.determinant (m : Moments) : Rat :=
  m.mass*(m.xx*m.yy - m.xy^2) - m.x*(m.x*m.yy - m.y*m.xy)
    + m.y*(m.x*m.xy - m.y*m.xx)

/-- Sum the six signed translated triangle moments, multiplied by 24. -/
private def sectionMoments (p q h : Rat) : Moments := Id.run do
  let mut m : Moments := {}
  for i in [:2] do
    for j in [:2] do
      for k in [:2] do
        let a := (i : Rat)*p
        let b := (j : Rat)*q
        let t := max 0 (h-a-b-(k : Rat))
        let sign : Rat := if (i+j+k)%2 == 0 then 1 else -1
        let mass := sign*12*t^2
        let first := sign*4*t^3
        let mixed := sign*t^4
        m := ⟨m.mass+mass, m.x+a*mass+first, m.y+b*mass+first,
               m.xx+a*a*mass+2*a*first+2*mixed, m.xy+a*b*mass+(a+b)*first+mixed,
               m.yy+b*b*mass+2*b*first+2*mixed⟩
  return m

private def integratedSection (p q : Rat) : Rat := Id.run do
  let knots := #[0, q, p, min 1 (p+q), max 1 (p+q), 1+q, 1+p, 1+p+q]
  let mut total := 0
  for i in [:7] do
    let lo := knots[i]!
    let width := knots[i+1]! - lo
    total := total + width * quadrature (fun v => (sectionMoments p q (lo + width*v)).determinant)
  return total / 24^3

private def clearedFormula (p q : Rat) : Rat :=
  let base := (210*(p*q)^5 - (basePolynomial.map fun (j,b) =>
    (b : Rat)*p^(6-j)*q^(5+j)).sum) / 30240
  let s := max 0 (p+q-1)
  base - (corrections.map fun (r,m,c) => (c : Rat)*s^r*(p*q)^(5-m)).sum / 1995840

/-- Compare the coefficients implicitly by unisolvent exact rational evaluation. -/
def checkSectionPolynomials (denominator : Nat := 100) : Bool := Id.run do
  -- This range keeps both 12 × 12 grids strictly inside their respective chambers.
  if denominator < 90 || denominator > 110 then return false
  for (p0,q0) in [(36,8),(76,47)] do
    for i in [:12] do
      for j in [:12] do
        let p : Rat := ((p0+i : Nat) : Rat) / denominator
        let q : Rat := ((q0+j : Nat) : Rat) / denominator
        if integratedSection p q != clearedFormula p q then return false
  return true

end RandomTriangle.SectionAlgebra
