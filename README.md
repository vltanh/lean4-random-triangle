# The mean area of a random triangle in the unit cube, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-random-triangle/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-random-triangle/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

How large is the triangle formed by three independent uniform points in a solid unit cube?
Its mean area is

  `0.151076027132377761877644836188464828565…`.

Lean 4 and Mathlib prove an exact series of rational terms for the mean and bound the
error of every partial sum. A plane-section calculation certifies the decimal value.
The [manuscript](docs/paper/main.pdf) also gives exact moment formulas for algebraic
three-polytopes, a density theorem for convex bodies, and algorithms for computing
moments and probabilities from rational vertices.

## Definitions

The sample consists of nine independent coordinates in `[0,1]`, grouped into three
vertices. Its measure is the product of Lebesgue probability measures on the unit
interval. If the vertices are $X,Y,Z$, let $P=\|(Y-X)\times(Z-X)\|^2/4$. The area is
$\sqrt P$. Integrating every monomial over the cube defines a rational functional
$\mathcal C(u^\alpha)=\prod_{i=1}^{9}(1+\alpha_i)^{-1}$. The definitions and
the geometric interpretation of the area are in [Challenge.lean](Palomar/Challenge.lean).

## Statements

The exact mean is

$$
\mathbb E[A]=\sum_{n\ge0}\frac{\binom{2n}{n}}{4^n}\mathcal C\bigl(P(1-P)^n\bigr).
$$

For rectangular boxes the area scales with the three pairwise products of the side
lengths. Their arithmetic mean and root mean square give lower and upper bounds
relative to the mean in the unit cube.

| Theorems | In words |
| --- | --- |
| `meanArea_hasSum`, `meanArea_bounds`, `meanArea_error_le` | The rational series sums to the cube mean. Its first $N$ terms give a lower bound with a rational upper endpoint and absolute error at most $1/\sqrt{N+1}$. |
| `triangleArea_eq_cross_norm` | The coordinate area equals half the Euclidean norm of the edge cross product. |
| `boxMeanArea_surface_lower`, `boxMeanArea_surface_upper`, `boxMeanArea_fixed_volume` | The face-area bounds are sharp for cubes. At fixed volume a positive rectangular box attains the minimum only when its sides are equal. |
| `lineForm_segment_ne_zero`, `section_det` | The anchored stereographic segment avoids a denominator zero before its endpoint. The quadrilateral section moment matrix has an explicit determinant. |
| `areaLaw_eq_of_even_moments`, `binomial_cdf_enclosure`, `integral_sqrt_density_error` | Even moments determine a bounded nonnegative area law. A binomial polynomial bounds the CDF, and a density bound controls the finite square-root series error. |

[Challenge.lean](Palomar/Challenge.lean) states the results and
[Solution.lean](Palomar/Solution.lean) imports the proofs. The library also proves the
second and fourth cube moments, $1/32$ and $11/4800$. [Proof coverage](docs/RESULTS.md)

## How the proof works

Each component of the cross product is twice the signed area of a projected triangle
in a unit square, so $0\le P\le3/4$. The binomial expansion of $(1-(1-P))^{-1/2}$,
multiplied by $P$, expresses the area as a sum of nonnegative terms, with each term
zero when $P=0$. Monotone convergence moves the expectation through the series.
Each term is then the integral of a rational polynomial. Bounding the remaining
binomial coefficients by the first omitted coefficient gives a geometric tail bound
before integration. [Lean proof](CubeTriangle/Mean.lean)

For faster evaluation, parameterize a triangle by its plane and its three projected
vertices. The area and the Jacobian each supply a factor of the projected
determinant. Integrating their product reduces it to the determinant of a planar
section moment matrix. The remaining integral gives the cube certificate and leads
to the general polytope moment formulas. [Manuscript](docs/paper/main.pdf)

## Prior work

Weisstein records the estimate $0.15107\pm0.00003$ in *Cube Triangle Picking*.
Beck discusses the cube's first triangle-area moment in his survey of metric
moments. Reichenwallner gives bounds for the mean area in a tetrahedron.
[MathWorld](https://mathworld.wolfram.com/CubeTrianglePicking.html) · [Beck, §1.2.2](https://www2.karlin.mff.cuni.cz/~beckd/lectures/DISSERTATION.pdf#page=40) · [Reichenwallner](https://doi.org/10.1007/s00605-017-1077-3)

## Verification

```sh
lake exe cache get
lake build
lake test
lake env lean scripts/Audit.lean
lake env lake comparator --config=Palomar/comparator.json
```

Lean and Mathlib are pinned at `v4.35.0-rc2`. The audit checks the library for
dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. Comparator
checks the Challenge against the Solution with Lean and NanoDa. The
[Palomar metadata](Palomar/formalization.yaml) maps each comparison target to the
manuscript. [Verification guide](docs/verification.md)

## Compute from vertices

```sh
lake exe triangleMoments examples/unit-cube.json certify 1e-39
make -C cpp test
cpp/build/triangle-moments examples/octahedron.json even 4
```

Both implementations accept rational vertices of a full-dimensional convex
three-polytope. They compute exact even moments and enclose odd moments,
cumulative probabilities and the mean. The general geometry and numerical
error guarantees are proved in the manuscript. [C++ guide](cpp/README.md) ·
[Manuscript source and build](docs/paper/README.md)
