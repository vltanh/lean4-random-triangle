# C++ triangle-area calculator

Choose three points independently and uniformly from the **solid** convex hull of the input vertices. This program computes statistics of their triangle area by deterministic integration. All commands return JSON. The standalone executable uses C++17 and GMP for exact integers and rationals.

## Build and run

Install a C++17 compiler, Make, and the GMP development library with its C++ bindings (Debian/Ubuntu package `libgmp-dev`). From the repository root, run

```sh
make -C cpp
make -C cpp test

cpp/build/triangle-moments examples/unit-cube.json certify 1e-39
cpp/build/triangle-moments examples/octahedron.json even 4
cpp/build/triangle-moments examples/scalene-tetrahedron.json plan 1e-14
```

The cube certificate contains $0.151076027132377761877644836188464828565\ldots$. The octahedron's fourth moment is exactly $937/196000$. The tetrahedron plan chooses three panels per axis and 21,609 tensor nodes. Compiling and running the native program requires no Lean installation.

To evaluate a classical mean directly, use `cpp/build/triangle-moments classical SHAPE [SIZE [TOLERANCE]]`. The result includes an exact expression in rational numbers and $\pi$, plus outward-rounded decimal bounds. The supported laws are the square interior, disk interior, circle circumference, ball interior and sphere surface. The square takes its side length and the others take a radius. The defaults are unit size and absolute width $10^{-18}$. For example, `classical circle 2` gives $6/\pi$. [Classical results and sources](../docs/results.md)

## Inputs and outputs

Use a JSON array of coordinate triples or an object with a `vertices` array. Integers, decimals and scientific notation are parsed exactly in base ten. Quote fractions, for example `"1/3"`. Coordinates are in length units. The tolerance for a mean and the cutoff for a cumulative probability are in area units. Vertex order, repeats and additional points inside the hull do not change the answer. A coplanar hull is rejected. [Example solids](../examples)

| Command after the file | Output |
|---|---|
| `even 4` | Exact rational value of the fourth raw area moment. Any nonnegative even order is supported subject to available resources. |
| `odd 3 4` | Lower and upper bounds on the third raw moment, using even moments through order ten. The last argument is the approximation degree. |
| `cdf 1/8 4` | Lower and upper bounds on the probability that area is at most $1/8$. Degree four uses even moments through order eight. |
| `mean 8` | Floating-point mean estimate at angular quadrature order eight. Increasing the order can improve the estimate. |
| `plan 1e-12` | Chosen method and series degree or quadrature node count for a mean certificate. A zero node count denotes a certificate obtained from exact moments. |
| `certify 1e-12` | Decimal bounds calculated with outward rounding. The program checks that their difference is at most $10^{-12}$. |

## Formulas

Let $V$ be the volume of the input hull $K$ and let
$Q(X,Y,Z)=\|(Y-X)\times(Z-X)\|^2/4$. The `even` command evaluates

$$
\mathbb E[A^{2j}]
=V^{-3}\int_{K^3}Q(X,Y,Z)^j\,\mathrm dX\,\mathrm dY\,\mathrm dZ.
$$

The integrals of the monomials in $Q^j$ factor into moments of one uniform
point in $K$. The `odd` command bounds $Q^{j+1/2}$ and the `cdf` command
bounds $\Pr(Q\le a^2)$ for an area cutoff $a\ge0$. Both evaluate polynomial
bounds using moments of $Q$.
[Moment integration](../docs/paper/sections/even-moments.tex) · [Moment and probability bounds](../docs/results.md#rational-vertices-and-the-c-evaluator)

The general `mean` and `certify` routines use the same plane-section integral.
Let $i$ index the dominant coordinate of the normal, and write $z=h-px-qy$
after putting that coordinate last. For the section projected onto the
$(x,y)$ plane, let $M_i(p,q,h)$ be the raw moment matrix of $(1,x,y)$.
Then

$$
\mathbb E[A]=\frac{3}{V^3}\sum_{i=1}^3\int_{[-1,1]^2}
\sqrt{1+p^2+q^2}\left(\int_{\mathbb R}\det M_i(p,q,h)\,\mathrm dh\right)
\mathrm dp\,\mathrm dq.
$$

If $D$ is the projected doubled signed triangle area, the area contributes
$|D|\sqrt{1+p^2+q^2}/2$ and the plane Jacobian contributes $|D|$.
Integrating $D^2$ over the three projected vertices gives $6\det M_i$, so
the multiplier is $3/V^3$. In certificate mode, the determinant is
integrated exactly in height at each slope node. Directed rounding at
the nodes and an analytic quadrature error bound give the mean interval.
[Projected moment matrix](../README.md#what-the-evaluator-computes) · [Derivation and error bound](../docs/paper/sections/mean/orientation.tex)

`certify` also uses symmetry reductions for cubes and regular octahedra
and a specialized formula for tetrahedra. Even-moment bounds can certify
the same mean at coarse tolerances. [Specialized formulas](../docs/paper/main.pdf)

## Computational complexity

| Task | Bound |
| --- | --- |
| General mean certificate of absolute width $\varepsilon$ | $O_K(\log^2(1/\varepsilon))$ orientation evaluations for fixed $K$. The panel subdivision depends on the shape, and a tensor quadrature rule of degree $O_K(\log(1/\varepsilon))$ supplies the precision. |
| Even moments through order $2j$ | $O(tj^3+j^{10})$ exact arithmetic operations given a partition into $t$ tetrahedra. Point moments account for the first term. Expanding and integrating the powers of squared area accounts for the second. |

Hull construction and tetrahedralization precede these estimates. The mean
bound counts integrand evaluations. Quadrature setup and the growth of GMP
operands also affect elapsed time. Use `plan` with the desired tolerance to
see the selected backend and its degree or node count before running the
certificate.
[Mean cost analysis](../docs/paper/sections/mean/orientation.tex) · [Even-moment cost analysis](../docs/paper/sections/even-moments.tex)

Lean proves the general planner's tensor grid count and its quadratic
bound in the number of tolerance bits.
[Lean planner proof](../RandomTriangle/Numerics/Polytope/Complexity.lean)

## Sample runs

These elapsed times are single runs of the public command on an AMD EPYC 9V74 with GCC 14.2, GMP and `-O2`. Timings depend on the machine. Each interval below overlaps the independently computed Lean enclosure.

| Input | Requested width | Elapsed | Mean rounded to 39 decimal places |
|---|---:|---:|---|
| Unit cube | $10^{-39}$ | 1.19 s | 0.151076027132377761877644836188464828565 |
| Scalene tetrahedron | $10^{-42}$ | 4.90 s | 0.045697331631369670572618078914863704224 |
| Regular octahedron, circumradius one | $10^{-42}$ | 7.90 s | 0.181272505694171368042796647993297127881 |

## Source layout

| Files | Responsibility |
|---|---|
| [main.cpp](src/main.cpp), [input.hpp](include/triangle/input.hpp) | Command selection, exact coordinate input and outward decimal output |
| [geometry.hpp](include/triangle/geometry.hpp), [moments.hpp](include/triangle/moments.hpp) | Convex hull, tetrahedralization, rational moments, odd-moment and probability bounds |
| [mean.hpp](include/triangle/mean.hpp), [cubature.hpp](include/triangle/cubature.hpp) | Plane sections, floating-point estimate, general certified quadrature |
| [classical.hpp](include/triangle/classical.hpp), [pi.hpp](include/triangle/pi.hpp) | Classical sampling laws and rational bounds for $\pi$ |
| [cube.hpp](include/triangle/cube.hpp), [tetrahedron.hpp](include/triangle/tetrahedron.hpp), [octahedron.hpp](include/triangle/octahedron.hpp) | Specialized mean certificates |
| [check.cpp](tests/check.cpp) | Native regression tests against exact moments and certified mean enclosures |

The rigorous numerical bounds use the geometric and analytic proofs in the manuscript. The Palomar package checks the formal theorems independently. [Research results and proof coverage](../docs/results.md)
