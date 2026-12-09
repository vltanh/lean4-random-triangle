module

public import Lean.Data.Json
public import RandomTriangle.Numerics.Polytope.Cubature

public section

/-! End-to-end regressions for the rational-polytope command line. -/

open Lean System

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def invoke (exe input : FilePath) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output {cmd := exe.toString, args := #[input.toString] ++ args}

private def answer (exe input : FilePath) (args : Array String) : IO Json := do
  let out ← invoke exe input args
  check (out.exitCode == 0) s!"{args}: {out.stderr}"
  IO.ofExcept (Json.parse out.stdout)

private def bounds (j : Json) : IO (Rat × Rat) := do
  let read (key : String) : Except String Rat := do
    let value ← (← j.getObjVal? key).getNum?
    return (value.mantissa : Rat) / (10 ^ value.exponent : Nat)
  return (← IO.ofExcept (read "lower"), ← IO.ofExcept (read "upper"))

private def checkExact (exe input : FilePath) (order : Nat) (expected : String) : IO Unit := do
  let result ← answer exe input #["even", toString order]
  let actual ← IO.ofExcept (result.getObjValAs? String "exact")
  check (actual == expected) s!"even {order}: expected {expected}, got {actual}"

def main : IO Unit := do
  let here ← IO.appPath
  let exe := (here.withFileName "triangleMoments").withExtension (here.extension.getD "")
  IO.FS.withTempDir fun dir => do
    let cube := dir / "cube.json"
    IO.FS.writeFile cube
      "[[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0],[1,1,1]]"
    checkExact exe cube 2 "1/32"
    checkExact exe cube 4 "11/4800"

    let octa := dir / "octa.json"
    IO.FS.writeFile octa "{\"vertices\":[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]]}"
    -- Its coordinate covariance is I/10, giving E[A²] = (3/2)·3/100.
    checkExact exe octa 2 "9/200"

    let shifted := dir / "shifted.json"
    -- Side 3/2, mixed rational/decimal coordinates, an interior point, and a repeated vertex.
    IO.FS.writeFile shifted
      ("[[-2,4.5,10],[-2,6,11.5],[\"-1/2\",4.5,11.5],[-2,6,10],[-0.5,6,10]," ++
       "[\"-1/2\",4.5,10],[-2,4.5,11.5],[-0.5,6,11.5],[-1,5,11],[-2,6,10]]")
    checkExact exe shifted 2 "81/512"

    let flat := dir / "flat.json"
    IO.FS.writeFile flat "[[0,0,0],[1,0,0],[0,1,0],[1,1,0]]"
    let rejected ← invoke exe flat #["even","2"]
    check (rejected.exitCode != 0 && !rejected.stderr.isEmpty) "coplanar input accepted or undiagnosed"

    for (a, value) in [("0", (0 : Rat)), ("1", 1)] do
      let interval ← bounds (← answer exe cube #["cdf", a, "2"])
      check (interval == (value,value)) s!"wrong CDF endpoint at {a}"
    let (lo, hi) ← bounds (← answer exe cube #["cdf","1/8","2"])
    -- On the unit cube the maximum squared area is 3/4; concavity gives F(1/8) ≥ 1/48.
    check (1/48 ≤ lo && lo ≤ hi && hi < 1) s!"invalid interior CDF interval [{lo}, {hi}]"

    let certifiedPrefix : Rat := 151076027132377761/10^18
    let (lo, hi) ← bounds (← answer exe cube #["odd","1","3"])
    check (lo ≤ certifiedPrefix && certifiedPrefix + 1/(10^18 : Rat) ≤ hi && hi-lo < 1/16)
      s!"cube odd-moment bounds miss the reference or lost accuracy: [{lo}, {hi}]"
    let (lo, hi) ← bounds (← answer exe cube #["certify","1/8"])
    check (lo ≤ certifiedPrefix && certifiedPrefix + 1/(10^18 : Rat) ≤ hi && hi-lo ≤ 1/8)
      s!"cube certificate misses its independent reference, or exceeds tolerance: [{lo}, {hi}]"
    let vertices : Array RandomTriangle.PolytopeGeometry.Point := #[
      ⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,1,0⟩, ⟨0,1,1⟩, ⟨1,0,0⟩, ⟨1,0,1⟩, ⟨1,1,0⟩, ⟨1,1,1⟩]
    let target : Rat := 10^23
    let cfg ← IO.ofExcept (RandomTriangle.PolytopeCubature.plan vertices 1 target)
    let result ← IO.ofExcept (RandomTriangle.PolytopeCubature.certifiedCounted vertices 1 target)
    check (0 < result.evaluations && result.evaluations == cfg.nodes)
      "the counted orientation calls disagree with the plan"
    check (result.lower ≤ certifiedPrefix && certifiedPrefix + 1/(10^18 : Rat) ≤ result.upper &&
      result.upper-result.lower ≤ target) "the general orientation interval misses the cube mean"
  IO.println "Polytope CLI regressions passed."
