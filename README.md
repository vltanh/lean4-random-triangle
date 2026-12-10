# Random triangle areas in convex polytopes

[![Lean Action CI](https://github.com/vltanh/lean4-random-triangle/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-random-triangle/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

## The question

Pick three points independently at random inside a solid, like a cube or a
triangular pyramid. On each pick, regions of equal volume are equally likely
to contain the point. Join the points to make a triangle.

**If you repeat this over and over, what average triangle area do you get?
Can you calculate that average exactly from the shape's corners?**

Beck's 2025 thesis reports that in three dimensions and higher, balls were
the only solids with a known exact average. [Beck, §1.2.2, p. 29](https://www2.karlin.mff.cuni.cz/~beckd/lectures/DISSERTATION.pdf#page=39)

The paper gives an exact recipe for any solid with flat faces and no dents,
as long as its corner coordinates are algebraic numbers, such as fractions
or square roots of whole numbers. [Manuscript](docs/paper/main.pdf) · [Try the C++ evaluator](#try-the-c-evaluator)

![A triangle inside each of two equal-volume solids. As more triangles are sampled, the running averages approach about 0.15108 square units for the cube and 0.17898 for the regular tetrahedron.](docs/figures/triangle-areas.png)

*Both solids have volume one. The curves show running averages from random
samples. The dotted lines mark the calculated averages.*

## Results

Write $A$ for the triangle area. Its moment of order $m$ is the average of
$A^m$, written $\mathbb E[A^m]$. The mean area is the moment of order one.

| Setting | Result |
| --- | --- |
| **Algebraic coordinates** | In a convex three-dimensional polytope, even moments are algebraic and odd moments have a finite evaluation using algebraic numbers, logarithms, and dilogarithms. For a fixed shape, one finite list of special values suffices for all orders. |
| **Rational coordinates** | Even moments are exact fractions and determine the area distribution. For a fixed shape $K$, the general calculator certifies the mean to interval width $\varepsilon$ using $O_K(\log^2(1/\varepsilon))$ orientation evaluations. |
| **Unit cube** | The mean is about **0.151076 square units**. Lean proves an exact sum of fractions with an error bound for every partial sum. The second and fourth moments are $1/32$ and $11/4800$. |
| **Parallelepipeds and tetrahedra** | At fixed volume, the cube minimizes mean area among parallelepipeds and the regular tetrahedron minimizes it among tetrahedra. Each is unique up to congruence. |
| **Convex bodies in dimension $d\ge2$** | The transformed area $A^{d-1}$ has a continuous, nonincreasing density. Its value at zero gives the leading small-area probability. |

[Full results, numerical values, and proof coverage](docs/results.md)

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

### Mean area formula

The mean calculation groups triangles by the plane through their vertices.
For a solid $K$ of volume $V$, group the planes by the dominant coordinate
$i$ of their normal. Put that coordinate last and write the plane as
$z=h-px-qy$ with $(p,q)\in[-1,1]^2$. Project its slice through $K$ onto the
$(x,y)$ plane to get $S_i(p,q,h)$, and define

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

At a given rational slope $(p,q)$, the general evaluator integrates over
the plane height $h$ exactly between successive vertex heights. A quadrature
rule with an error bound encloses the remaining integral over the slopes.
[Plane-section derivation](docs/paper/sections/polytope-moments.tex) · [C++ implementation](cpp/include/triangle/cubature.hpp)

### Even moments and probabilities

For three points $X,Y,Z$ in $K$, put
$Q(X,Y,Z)=\|(Y-X)\times(Z-X)\|^2/4$, the squared area. The `even` command
computes

$$
\mathbb E[A^{2j}]
=\frac{1}{V^3}\int_{K^3}Q(X,Y,Z)^j\,\mathrm dX\,\mathrm dY\,\mathrm dZ.
$$

It splits $K$ into tetrahedra and integrates the polynomial exactly.
The `odd` and `cdf` commands use polynomial bounds in $Q$.
[Even-moment integration](docs/paper/sections/even-moments.tex) · [Distribution bounds](docs/results.md#recovering-the-distribution)

### Evaluator complexity

**Mean.** For a fixed polytope $K$, the general rule needs
$O_K(\log^2(1/\varepsilon))$ orientation evaluations to enclose the mean
in an interval of width $\varepsilon$. The slope regions stay fixed as
the requested precision increases. At width $2^{-b}$, the degree is at most
the degree for width one plus $b$, and a rule of degree $d$ uses $(d+1)^2$
nodes per panel pair. The Lean theorem bounds the calls made by the rational
evaluator and proves that the returned interval encloses the volume-uniform
mean under the chart, section, and panel hypotheses.
[Mean certificate and cost](docs/paper/sections/mean/orientation.tex) · [Lean enclosure proof](RandomTriangle/Numerics/Polytope/OrientationMean.lean)

**Even moments.** Given a decomposition of the hull into $t$ tetrahedra,
the moments through order $2j$ take $O(tj^3+j^{10})$ exact arithmetic
operations. Hull preprocessing, quadrature rule construction, and operand
sizes also affect runtime. The `plan` command reports the selected method
and its degree or node count.
[Even-moment cost](docs/paper/sections/even-moments.tex) · [C++ planning command](cpp/README.md#computational-complexity)

## Lean statements

The general moment formulas, density theorem, affine shape comparisons, and
geometric hypotheses for the general cubature have manuscript proofs. The Lean results below are
stated in the Palomar Challenge. [Challenge](Palomar/Challenge.lean) · [Solution](Palomar/Solution.lean) · [Statement alignment](Palomar/formalization.yaml)

| Theorems | In words |
| --- | --- |
| `lineForm_segment_re`, `lineForm_segment_ne_zero` | The stereographic denominator has an explicit real part on the anchored segment and stays nonzero before the endpoint. |
| `areaLaw_eq_of_even_moments`, `binomial_cdf_enclosure` | Even moments determine every bounded nonnegative probability law. Binomial polynomials give CDF bounds for any probability law on $[0,1]$. |
| `reference_quadratic`, `section_quadratic`, `section_det`, `rightSectionAtThirds_value` | The reference integral evaluates quadratics. Signed affine pullbacks weighted by $b$ and $a$ give the quadratic integral and matrix determinant formulas for arbitrary real $a,b$. The three-slab height expression at slopes $(1/3,2/3)$ has an exact rational value. |
| `quadrature_rule_monomials` | The rational rule integrates every monomial of degree at most ten exactly on the unit interval. |
| `evaluateOrientations_encloses_mean` | Given a positive-volume rational hull with valid volume charts, exact section weights, bounded panel Taylor series, and a checked rule, the evaluator returns an interval of the requested width containing the mean. It makes $(d+1)^2P$ orientation evaluations, at most $(d_0+b+1)^2P$ for widths at least $2^{-b}$. Here $P$ is the panel-pair count and $d_0$ is the degree for width one. |
| `cubature_nodes_at_precision` | The planner's degree, node count, and arithmetic width budget satisfy the dyadic precision bounds. |
| `hasSum_integral_sqrt`, `integral_sqrt_bounds`, `integral_sqrt_density_error` | The square-root series integrates under a finite measure for an arbitrary measurable function with values in $[0,1]$ almost everywhere. Finite polynomial integrals enclose the result, with a sharper bound under a continuous bounded density. |
| `triangleArea_eq_cross_norm`, `triangleArea_eq_sine`, `areaSq_mem` | The area agrees with the cross-product and sine formulas. Squared area in the unit cube is at most $3/4$. |
| `integral_eval_cube`, `second_area_moment`, `fourth_area_moment`, [`meanArea_hasSum`](RandomTriangle/Cube/Mean.lean#L56), `meanArea_bounds`, `meanArea_error_le` | Exact cube polynomial integration gives the moments and the rational mean series, with a rational enclosure and a uniform error bound at every truncation. |
| `boxMeanArea_surface_lower`, `boxMeanArea_surface_upper`, `boxMeanArea_cube`, `boxMeanArea_fixed_volume` | The face-area bounds for rectangular boxes are sharp at a cube, and equality in the fixed-volume minimum forces equal sides. |

## Proof outline

The manuscript identifies the signed pullbacks with ordinary projected section
moments for $a\ge0$, $b\ge0$, and $a+b\ge1$. The diagonal from $(0,0)$ to
$(a,b)$ splits the convex hull of $(0,0),(1,0),(a,b),(0,1)$ into triangles
whose overlap has area zero. The weights $b$ and $a$ are then the absolute
Jacobians for integration with respect to planar area. Strict inequalities
give a convex quadrilateral.
[Tetrahedron section derivation](docs/paper/appendices/tetrahedron-sections.tex)

For odd moments, the change of variables from the vertices to their plane
adds one power of the projected determinant. The resulting even power
makes the integral over triangle positions polynomial. After integrating
over plane height, stereographic coordinates and Stokes' theorem reduce
the slope integrals to rational and logarithmic integrals along edges.
[Moment proof](docs/paper/sections/polytope-moments.tex)

The Lean proof of the cube mean series and its bounds applies the square-root
series to the squared area. It integrates the polynomial terms in the series
and its remainder bound under the product-uniform cube measure.
[Lean cube mean proof](RandomTriangle/Cube/Mean.lean)

In the manuscript's separate plane-section evaluation for the cube, cube
symmetries reduce the plane integral to one slope wedge.
[Cube plane-section evaluation](docs/paper/appendices/cube-section-series.tex)

For the shape comparisons, the cube and regular tetrahedron have isotropic
area-weighted normal distributions. The singular values of an affine map
give the area bounds and characterize equality at fixed volume.
[Shape comparison proof](docs/paper/sections/shape-comparisons.tex)

The density proof starts with the line through the first two points.
Brunn-Minkowski shows that the relevant overlaps of chord-length
superlevel sets decrease as one set is translated away from the other.
Evaluating the overlap at zero displacement gives the small-area coefficient.
[Density proof](docs/paper/sections/area-distribution.tex) · [Prior work](docs/results.md#prior-work-and-classical-comparisons)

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
