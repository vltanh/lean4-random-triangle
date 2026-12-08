module

public import RandomTriangle.Numerics.Cube
meta import RandomTriangle.Numerics.Cube

public section

def main (args : List String) : IO Unit := do
  unless RandomTriangle.SectionAlgebra.checkSectionPolynomials do
    throw (IO.userError "A section polynomial disagrees with its integrated determinant")
  IO.println "Verified both section polynomials by exact interpolation."
  match args with
  | [] => RandomTriangle.Numerics.display 132
  | [degree] =>
    match degree.toNat? with
    | some n => RandomTriangle.Numerics.display n
    | none => throw (IO.userError "The degree must be a natural number")
  | _ => throw (IO.userError "usage: lean --run scripts/CubeCertificate.lean [degree]")
