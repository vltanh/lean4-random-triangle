# Random triangle areas in convex polytopes

[![Lean Action CI](https://github.com/vltanh/lean4-random-triangle/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-random-triangle/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

Choose three independent points uniformly by volume in a convex body, and let
$A$ be the Euclidean area of their triangle. For every full-dimensional convex
three-polytope with algebraic vertices, even moments of $A$ are algebraic and odd
moments have finite evaluations in logarithms and classical dilogarithms at
algebraic arguments. Given rational vertices, the calculators return exact even
moments and certified intervals for odd moments, cumulative probabilities, and
the mean. [Manuscript](docs/paper/main.pdf)

## Results

| Setting | Result |
| --- | --- |
| Algebraic three-polytopes | For a fixed polytope, a common number field and finite list of special values suffice for every nonnegative integer order. The argument also applies to distinct sampling polytopes with polynomial densities and to a prescribed algebraic vertex. |
| Convex bodies in dimension $d\ge2$ | $A^{d-1}$ has a continuous nonincreasing density. Its value at zero is a two-point energy and determines the leading small-area probability. |
| Parallelepipeds and tetrahedra | The cube and the regular tetrahedron uniquely minimize mean area in their respective classes at fixed volume, up to congruence. |
| Rational three-polytopes | Even moments are rational and determine the area law. The algorithms enclose odd moments and the CDF from the even moments. For fixed geometry, the mean certificate uses $O_K(\log^2(1/\varepsilon))$ orientation evaluations for width $\varepsilon$. |
| Unit cube | The mean has a positive rational series and a faster plane-section series. The latter certifies `0.151076027132377761877644836188464828565…`. The second and fourth moments are $1/32$ and $11/4800$. |

[Full results, proof coverage, and numerical examples](docs/results.md)

## Lean statements

[Challenge.lean](Palomar/Challenge.lean) states the results in Mathlib's
vocabulary. [Solution.lean](Palomar/Solution.lean) imports their proofs.

| Theorems | In words |
| --- | --- |
| `hasSum_integral_sqrt`, `integral_sqrt_bounds`, `integral_sqrt_density_error` | The square-root series integrates under a finite measure for an arbitrary measurable function with values in $[0,1]$ almost everywhere. Finite polynomial integrals enclose the result, with a sharper bound under a continuous bounded density. |
| `areaLaw_eq_of_even_moments`, `binomial_cdf_enclosure` | Even moments determine every bounded nonnegative probability law. Binomial polynomials give CDF bounds for any probability law on $[0,1]$. |
| `lineForm_segment_re`, `lineForm_segment_ne_zero` | The stereographic denominator has an explicit real part on the anchored segment and stays nonzero before the endpoint. |
| `reference_quadratic`, `section_quadratic`, `section_det`, `rightSectionAtThirds_value` | Explicit integrals give the section moment matrix, its determinant, and an exact height integral in the coordinate tetrahedron. |
| `quadrature_rule_monomials` | The rational rule integrates every monomial of degree at most ten exactly on the unit interval. |
| `triangleArea_eq_cross_norm`, `triangleArea_eq_sine`, `areaSq_mem` | The area agrees with the cross-product and sine formulas. Squared area in the unit cube is at most $3/4$. |
| `integral_eval_cube`, `second_area_moment`, `fourth_area_moment`, `meanArea_hasSum`, `meanArea_bounds`, `meanArea_error_le` | Exact cube polynomial integration gives the moments and the rational mean series, with a rational enclosure and a uniform error bound at every truncation. |
| `boxMeanArea_surface_lower`, `boxMeanArea_surface_upper`, `boxMeanArea_cube`, `boxMeanArea_fixed_volume` | The face-area bounds for rectangular boxes are sharp at a cube, and equality in the fixed-volume minimum forces equal sides. |

The manuscript gives the general algebraic-polytope moment theorem, the geometric
density theorem, the full affine shape comparisons, and the correctness and error
analysis for the vertex algorithms. [Formalization metadata](Palomar/formalization.yaml)

## How the proofs work

Parameterize the plane of the triangle by its height and normal. The projected
triangle determinant appears in both the area and the Jacobian. For an odd
moment, their product has an even power of the determinant, so integration in the
projected vertices and plane height yields a rational function of the slopes.
Stereographic coordinates and Stokes' theorem reduce the remaining integral to
rational and logarithmic edge integrals.

The density proof conditions on the line through the first pair of points. A
polar change of variables expresses the density through overlaps of superlevel
sets of the chord-length function. These sets are nested and convex. Their
overlaps decrease with the translation distance by Brunn-Minkowski. The overlap
at zero gives the two-point energy. [Manuscript source](docs/paper/README.md)

## Compute from vertices

```sh
lake exe triangleMoments examples/scalene-tetrahedron.json certify 1e-14
make -C cpp
cpp/build/triangle-moments examples/octahedron.json even 4
```

Both calculators accept rational vertices of a full-dimensional convex
three-polytope. [Example inputs](examples/) · [Calculator commands](cpp/README.md)

## Prior work

Reichenwallner studies triangle-area moments in a tetrahedron and Beck surveys
metric moments of random simplices. Fabila-Monroy, Huemer and Mitsche give the
planar density at zero, and Grimmett and Janson obtain the planar small-area
asymptotic. Weisstein records a numerical estimate for the unit cube.
[Reichenwallner](https://doi.org/10.1007/s00605-017-1077-3) · [Beck](https://www2.karlin.mff.cuni.cz/~beckd/lectures/DISSERTATION.pdf#page=40) · [Fabila-Monroy, Huemer and Mitsche](https://doi.org/10.1556/SSCMATH.52.2015.1.1301) · [Grimmett and Janson](https://arxiv.org/abs/math/0208044) · [MathWorld](https://mathworld.wolfram.com/CubeTrianglePicking.html)

## Layout and verification

The Lean library groups geometry, cube results, probability and numerics by
subject. The [layout guide](docs/layout.md) points to the library modules,
calculators, manuscript, and Palomar entry points.

```sh
lake exe cache get
lake build
lake test
lake env lean scripts/Audit.lean
lake env lake comparator --config=Palomar/comparator.json
make -C cpp test
```

Lean and Mathlib are pinned at `v4.35.0-rc2`. The library audit checks that
proofs depend only on `propext`, `Classical.choice` and `Quot.sound`.
Comparator checks the exported proofs against the Challenge statements.
[Verification guide](docs/verification.md)
