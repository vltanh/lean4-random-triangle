# Verification

## Lean

Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake test
lake env lean scripts/Audit.lean
lake env lake comparator --config=Palomar/comparator.json
```

The axiom audit covers the `RandomTriangle` library and its Palomar export, including
private declarations. The permitted axioms are `propext`, `Classical.choice` and
`Quot.sound`. The only deliberate proof holes are the theorem bodies of the
Mathlib-only Challenge. The Solution re-exports their proved counterparts.
[Audit](../scripts/Audit.lean) · [Challenge](../Palomar/Challenge.lean) ·
[Solution](../Palomar/Solution.lean)

## Certificates

```sh
lake env lean --run scripts/CubeCertificate.lean
lake env lean --run scripts/TetrahedronCertificate.lean
lake exe triangleMoments examples/octahedron.json certify 1e-42
make -C cpp test
make -C docs/paper check
```

The numerical programs evaluate rational expressions, interpolate with rational
weights and round radicals outwards. The manuscript establishes the plane change of variables, section arithmetic,
and the complex bounds for the general orientation algorithm. Lean uses
those geometric hypotheses to prove the tensor error, integer square-root
rounding, exact orientation call count, and final enclosure of the
volume-uniform mean. The vertex-input theorem covers successful runs.
The even-moment identities for the unit cube have kernel-checked proofs.
[Manuscript](paper/main.pdf) · [Lean enclosure proof](../RandomTriangle/Numerics/Polytope/OrientationMean.lean) · [Cube moments in Lean](../RandomTriangle/Cube/ExplicitMoments.lean)

## Palomar

| Field | Value |
| --- | --- |
| Project root | `.` |
| Comparator configuration | [`Palomar/comparator.json`](../Palomar/comparator.json) |
| Formalization metadata | [`Palomar/formalization.yaml`](../Palomar/formalization.yaml) |
| Statement module | `Palomar.Challenge` |
| Proof module | `Palomar.Solution` |

Palomar's manual full preflight takes the commit SHA and the submitter's
relationship to the work. It fetches the source anonymously and verifies the
specified public snapshot. [Preflight workflow](../.github/workflows/palomar_preflight.yml) ·
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
