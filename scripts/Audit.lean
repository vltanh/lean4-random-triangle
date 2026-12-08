module

public meta import Lean.Elab.Command
import all CubeTriangle
import all CubeTriangle.Analytic
import all CubeTriangle.BinomialCDF
import all CubeTriangle.Boxes
import all CubeTriangle.Chamber
import all CubeTriangle.CubeNumerics
import all CubeTriangle.DensityRate
import all CubeTriangle.Euclidean
import all CubeTriangle.ExplicitMoments
import all CubeTriangle.Geometry
import all CubeTriangle.Mean
import all CubeTriangle.MomentBounds
import all CubeTriangle.Moments
import all CubeTriangle.OctahedronCubature
import all CubeTriangle.PolytopeCubature
import all CubeTriangle.PolytopeDistribution
import all CubeTriangle.PolytopeEnclosure
import all CubeTriangle.PolytopeGeometry
import all CubeTriangle.PolytopeMoments
import all CubeTriangle.PolytopeSections
import all CubeTriangle.Rate
import all CubeTriangle.SectionAlgebra
import all CubeTriangle.SlopeCells
import all CubeTriangle.Tetrahedron
import all CubeTriangle.TetrahedronCubature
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
