module

public meta import Lean.Elab.Command
import all CubeTriangle
import all CubeTriangle.Cube.Boxes
import all CubeTriangle.Cube.ExplicitMoments
import all CubeTriangle.Cube.Mean
import all CubeTriangle.Cube.Moments
import all CubeTriangle.Geometry.Area
import all CubeTriangle.Geometry.CrossProduct
import all CubeTriangle.Geometry.Stereographic
import all CubeTriangle.Geometry.TetrahedronSection
import all CubeTriangle.Numerics.Cube
import all CubeTriangle.Numerics.Octahedron
import all CubeTriangle.Numerics.Polytope.Cubature
import all CubeTriangle.Numerics.Polytope.Distribution
import all CubeTriangle.Numerics.Polytope.Enclosures
import all CubeTriangle.Numerics.Polytope.Hull
import all CubeTriangle.Numerics.Polytope.Moments
import all CubeTriangle.Numerics.Polytope.Sections
import all CubeTriangle.Numerics.Polytope.SlopeCells
import all CubeTriangle.Numerics.SectionAlgebra
import all CubeTriangle.Numerics.Tetrahedron
import all CubeTriangle.Probability.BinomialCDF
import all CubeTriangle.Probability.DensityTail
import all CubeTriangle.Probability.EvenMomentDeterminacy
import all CubeTriangle.Probability.SqrtSeries
import all CubeTriangle.Probability.SqrtSeriesTail
import all Palomar.Solution

/-! Check the axioms of the triangle-area library, including private declarations. -/

open Lean Elab Command

elab "#audit_triangle" : command => do
  let env ← getEnv
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let mut violations : Array String := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`CubeTriangle).isPrefixOf name || name == `Palomar.Solution then
      for decl in data.constNames do
        let axioms ← liftCoreM <| collectAxioms decl
        let unexpected := axioms.filter (!permitted.contains ·)
        unless unexpected.isEmpty do
          violations := violations.push s!"{decl}: {unexpected}"
  unless violations.isEmpty do
    throwError m!"Unexpected axiom dependencies:\n{"\n".intercalate violations.toList}"
  logInfo "The triangle-area library uses only propext, Classical.choice and Quot.sound."

#audit_triangle
