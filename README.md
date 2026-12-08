# Random triangle areas in convex polytopes

[![Lean Action CI](https://github.com/vltanh/lean4-random-triangle/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-random-triangle/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

## The question

Pick three points independently at random inside a solid, like a cube or a
triangular pyramid. On each pick, regions of equal volume are equally likely
to contain the point. Join the points to make a triangle.

**If you repeat this over and over, what average triangle area do you get?
Can you calculate that average exactly from the shape's corners?**

![A triangle inside each of two equal-volume solids. As more triangles are sampled, the running averages approach about 0.15108 square units for the cube and 0.17898 for the regular tetrahedron.](docs/figures/triangle-areas.png)

*Both solids have volume one. The curves show running averages from random
samples. The dotted lines mark the calculated averages.*

Beck's 2025 thesis reports that in three dimensions and higher, balls were
the only solids with a known exact average. [Beck, §1.2.2, p. 29](https://www2.karlin.mff.cuni.cz/~beckd/lectures/DISSERTATION.pdf#page=39)

The paper gives an exact recipe for any solid with flat faces and no dents,
as long as its corner coordinates are algebraic numbers, such as fractions
or square roots of whole numbers. For a cube with sides of length one, the
average is about **0.151076 square units**. Lean verifies an infinite sum of
fractions that gives the exact value and bounds the error when you stop
adding terms. [Manuscript](docs/paper/main.pdf) · [Lean proof of the cube mean](RandomTriangle/Cube/Mean.lean)

## Try the C++ evaluator

Give the C++ calculator the corners of a solid as fractions, and it puts the
true average area between two numbers as close together as you specify. It can
also bound the chance of getting a triangle below a given area and calculate
quantities like the exact average of the squared areas. With a C++17 compiler,
Make, and GMP installed, run the following from the repository root.

```sh
make -C cpp
cpp/build/triangle-moments examples/scalene-tetrahedron.json certify 1e-14
cpp/build/triangle-moments examples/scalene-tetrahedron.json even 2
```

For this tetrahedron, `certify` encloses the average near `0.04569733163137`
in an interval of width at most $10^{-14}$. The exact average of the squared
areas is `98677/30720000`. [C++ evaluator guide](cpp/README.md) · [Example inputs](examples/)

## Results

| Setting | Result |
| --- | --- |
| **Algebraic three-polytopes** | Even area moments are algebraic. Odd moments reduce to algebraic numbers, logarithms, products of logarithms, and dilogarithms at algebraic arguments. For a fixed polytope, one number field and a finite list of special values suffice for all nonnegative integer moments. |
| **Rational three-polytopes** | Even moments are rational and determine the area law. The evaluator integrates them exactly and uses them to bound odd moments and cumulative probabilities. |
| **Unit cube** | A positive rational series gives the exact mean. A faster plane-section series certifies `0.151076027132377761877644836188464828565…`. The second and fourth moments are $1/32$ and $11/4800$. |
| **Parallelepipeds and tetrahedra** | At fixed volume, the cube and regular tetrahedron uniquely minimize mean area in their respective classes, up to congruence. |
| **Convex bodies in dimension $d\ge2$** | The power $A^{d-1}$ has a continuous nonincreasing density. Its value at zero is an explicit two-point energy and determines the leading small-area probability. |

[Full results and numerical examples](docs/results.md)

## What the evaluator computes

Write $V=\operatorname{vol}(K)$ and
$Q(X,Y,Z)=\|(Y-X)\times(Z-X)\|^2/4$ for the squared area. The `even` command
computes

$$
\mathbb E[A^{2j}]
=\frac{1}{V^3}\int_{K^3}Q(X,Y,Z)^j\,\mathrm dX\,\mathrm dY\,\mathrm dZ.
$$

It tetrahedralizes $K$ and integrates the resulting polynomial exactly.
The `odd` and `cdf` commands use polynomial bounds in $Q$.
[Even-moment integration](docs/paper/sections/even-moments.tex)

To compute the mean, group the unoriented planes by the dominant coordinate
of their normal. In chart $i$, put that coordinate last and write the plane
as $z=h-px-qy$ with $(p,q)\in[-1,1]^2$. Let $S_i(p,q,h)$ be the projection
of the section of $K$ onto the $(x,y)$ plane, and set

$$
M_i(p,q,h)=\int_{S_i(p,q,h)}v(x,y)v(x,y)^{\mathsf T}\,\mathrm dx\,\mathrm dy,
\qquad v(x,y)=(1,x,y)^{\mathsf T}.
$$

The general mean formula is

$$
\mathbb E[A]
= \frac{3}{V^3}\sum_{i=1}^{3}
\int_{[-1,1]^2}\sqrt{1+p^2+q^2}
\left(\int_{\mathbb R}\det M_i(p,q,h)\,\mathrm dh\right)
\mathrm dp\,\mathrm dq.
$$

At each rational slope, the certificate integrates the height polynomial
exactly between successive vertex heights. The general quadrature then
encloses the integral over the slopes.
[Plane-section derivation](docs/paper/sections/polytope-moments.tex) · [C++ implementation](cpp/include/triangle/cubature.hpp)

## Evaluator complexity

For a fixed polytope, the geometry determines the panel subdivision.
To certify more digits, the planner increases the quadrature degree on
that same subdivision. A degree-$d$ rule uses $d+1$ nodes along each of
the two slope coordinates, for $(d+1)^2$ nodes per panel. At a requested
width of $2^{-b}$, the degree is at most the degree for width one plus
$b$. This gives $O_K(\log^2(1/\varepsilon))$ orientation evaluations to
certify the mean to width $\varepsilon$.
[Mean certificate and cost](docs/paper/sections/mean/orientation.tex)

The manuscript bounds the even-moment calculation through order $2j$
by $O(tj^3+j^{10})$ exact arithmetic operations given a decomposition of
the hull into $t$ tetrahedra. Hull preprocessing, quadrature rule
construction, and exact operand sizes also affect runtime. The `plan`
command reports the selected backend and its degree or node count.
[Even-moment cost](docs/paper/sections/even-moments.tex) · [C++ planning command](cpp/README.md#computational-complexity)

## How the proofs work

For an odd moment of order $2j+1$, the projected determinant appears with
power $2j+2$ because the plane change of variables contributes one factor
of its absolute value. The even power makes the projected integral
polynomial. Integrating it over the section vertices and height leaves a
piecewise rational weight in the slopes. Stereographic coordinates and
Stokes' theorem reduce the remaining integral to rational and logarithmic
edge integrals.

The cube's symmetries reduce its plane integral to one slope wedge. For shape
comparisons, the cube and regular tetrahedron have isotropic area-weighted
normal distributions. Under an affine map, the singular values control the
change of area. The resulting bounds have equality at fixed volume exactly for
the original shapes up to congruence.

The density proof conditions on the line through the first pair of points. A
polar change of variables expresses the density through overlaps of nested
convex superlevel sets of the chord-length function. Brunn-Minkowski makes the
overlaps decrease with translation distance, and evaluating the overlap at zero
gives the two-point energy. [Manuscript source](docs/paper/README.md)

## Lean statements

### Mean evaluator

```lean
theorem cubature_nodes_at_precision (bound target : ℚ) (panels sectors bits : ℕ)
    (htarget : 1 / (2 : ℚ) ^ bits ≤ target) :
    let degreeAt (width : ℚ) := Nat.clog 2 (16 * bound / width).ceil.toNat
    let initialDegree := degreeAt 1
    let degree := degreeAt target
    let scale := max 1 (2 * (sectors : ℚ) / target).ceil.toNat
    degree ≤ initialDegree + bits ∧
      Nat.pow (degree + 1) 2 * panels ≤ Nat.pow (initialDegree + bits + 1) 2 * panels ∧
      2 * (4 * bound / (2 : ℚ) ^ degree) + (sectors : ℚ) / scale ≤ target
```

[Palomar Challenge](Palomar/Challenge.lean) · [Proof and connection to the executable planner](RandomTriangle/Numerics/Polytope/Complexity.lean)

### Other Palomar statements

[Challenge.lean](Palomar/Challenge.lean) states the Palomar comparison
targets in Mathlib's vocabulary. [Solution.lean](Palomar/Solution.lean)
imports their proofs.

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

## Prior work

Reichenwallner studies triangle-area moments in a tetrahedron. Fabila-Monroy,
Huemer and Mitsche give the planar density at zero, and Grimmett and Janson
obtain the planar small-area asymptotic. Weisstein records a numerical
estimate for the unit cube.
[Reichenwallner](https://doi.org/10.1007/s00605-017-1077-3) · [Fabila-Monroy, Huemer and Mitsche](https://doi.org/10.1556/SSCMATH.52.2015.1.1301) · [Grimmett and Janson](https://arxiv.org/abs/math/0208044) · [MathWorld](https://mathworld.wolfram.com/CubeTrianglePicking.html)

## Layout and verification

[RandomTriangle.lean](RandomTriangle.lean) exports the main proofs. The
[layout guide](docs/layout.md) points to the library modules, calculators,
manuscript, and Palomar entry points.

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
