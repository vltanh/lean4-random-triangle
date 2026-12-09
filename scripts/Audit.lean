module

public meta import Lean.Elab.Command
import all RandomTriangle
import all RandomTriangle.Cube.Boxes
import all RandomTriangle.Cube.ExplicitMoments
import all RandomTriangle.Cube.Mean
import all RandomTriangle.Cube.Moments
import all RandomTriangle.Geometry.Area
import all RandomTriangle.Geometry.CrossProduct
import all RandomTriangle.Geometry.Stereographic
import all RandomTriangle.Geometry.TetrahedronSection
import all RandomTriangle.Numerics.Cube
import all RandomTriangle.Numerics.Octahedron
import all RandomTriangle.Numerics.Polytope.Complexity
import all RandomTriangle.Numerics.Polytope.Cubature
import all RandomTriangle.Numerics.Polytope.Distribution
import all RandomTriangle.Numerics.Polytope.Enclosures
import all RandomTriangle.Numerics.Polytope.Hull
import all RandomTriangle.Numerics.Polytope.Moments
import all RandomTriangle.Numerics.Polytope.Orientation
import all RandomTriangle.Numerics.Polytope.OrientationError
import all RandomTriangle.Numerics.Polytope.OrientationMean
import all RandomTriangle.Numerics.Polytope.OrientationRun
import all RandomTriangle.Numerics.Polytope.Sections
import all RandomTriangle.Numerics.Polytope.SlopeCells
import all RandomTriangle.Numerics.SectionAlgebra
import all RandomTriangle.Numerics.Tetrahedron
import all RandomTriangle.Probability.BinomialCDF
import all RandomTriangle.Probability.DensityTail
import all RandomTriangle.Probability.EvenMomentDeterminacy
import all RandomTriangle.Probability.SqrtSeries
import all RandomTriangle.Probability.SqrtSeriesTail
import all Palomar.Solution

/-! Check the axioms of the triangle-area library, including private declarations. -/

open Lean Elab Command

elab "#audit_triangle" : command => do
  let env ← getEnv
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let mut violations : Array String := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`RandomTriangle).isPrefixOf name || name == `Palomar.Solution then
      for decl in data.constNames do
        let axioms ← liftCoreM <| collectAxioms decl
        let unexpected := axioms.filter (!permitted.contains ·)
        unless unexpected.isEmpty do
          violations := violations.push s!"{decl}: {unexpected}"
  unless violations.isEmpty do
    throwError m!"Unexpected axiom dependencies:\n{"\n".intercalate violations.toList}"
  logInfo "The triangle-area library uses only propext, Classical.choice and Quot.sound."

#audit_triangle
