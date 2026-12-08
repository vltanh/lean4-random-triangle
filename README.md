# Area of a random triangle in a polytope

Three points sampled independently and uniformly from the solid unit cube span a Euclidean triangle of mean area **0.151076027132377761877644836188464828565…**. An exact series with rational terms and rigorous truncation bounds is proved in Lean. A separate plane-section calculation certifies the displayed 39 decimal places. [Cube proof](paper/cube_triangle_area.pdf)

The `triangleMoments` executable takes the vertices of any full-dimensional rational convex polytope in three dimensions. It computes exact even moments, bounds on odd moments and on cumulative probabilities, and mean-area intervals of prescribed absolute width. [Algorithm and error bounds](paper/area_algorithm.pdf) · [Lean command-line implementation](PolytopeNumerics.lean)

## Compute from vertices

With the pinned Lean toolchain installed, build the executable and try the cube, an octahedron and a scalene tetrahedron.

```sh
lake exe cache get
lake build triangleMoments
lake exe triangleMoments examples/unit-cube.json certify 1e-39
lake exe triangleMoments examples/octahedron.json even 4
lake exe triangleMoments examples/octahedron.json mean 8
lake exe triangleMoments examples/scalene-tetrahedron.json plan 1/10000
lake exe triangleMoments examples/scalene-tetrahedron.json certify 1/10000
```

The cube command certifies the mean to absolute width $10^{-39}$. The octahedron is the convex hull of the six signed coordinate unit vectors. Its fourth area moment is exactly $937/196000$. Order-eight floating quadrature gives a mean near $0.181272506$. For the scalene tetrahedron, the last two commands plan 9,604 nodes and certify an interval contained in $[0.04568479,\,0.04573430]$. The tolerance is in squared coordinate-length units.

| Command after the JSON filename | Result |
|---|---|
| `even 2k` | Exact rational $\mathbb E[A^{2k}]$. Supply the even order as an integer, e.g. `even 4`. |
| `odd m n` | Lower and upper bounds on $\mathbb E[A^m]$ for odd $m$. The degree $n$ uses even moments through order $m-1+2n$. |
| `cdf a n` | Bounds on $\Pr(A\le a)$ from even moments through order $2n$. For example, `cdf 1/8 4` bounds the chance that the area is at most $1/8$. |
| `mean [k]` | Floating-point estimate, using a positive quadrature rule of order $k$ in each orientation variable. The default is 8. |
| `plan eps` | Certified-mean method and its work estimate. The cube reports a series degree, angular quadrature reports a node count, and zero nodes means exact moments suffice. |
| `certify eps` | Outward-rounded decimal endpoints enclosing the mean, with the printed width checked against $\varepsilon$. |

Use a JSON array of coordinate triples, or an object with a `vertices` array. Integers, finite JSON decimals and quoted fractions such as `"1/3"` are exact. Input order is arbitrary. Interior points and duplicate vertices can be included. The program recovers the convex hull and samples with respect to volume. All computations run in Lean. [Octahedron input](examples/octahedron.json) · [Scalene tetrahedron input](examples/scalene-tetrahedron.json)

### How the computation works

The moment calculation tetrahedralizes the polytope, integrates coordinate monomials exactly on each tetrahedron, and uses independence to integrate powers of the squared cross product. Polynomial bounds on the square root then enclose odd moments. A binomial polynomial bounds the CDF from its moments. For fixed $K$, the uniform CDF error is $O_K(n^{-1/2})$. The interval width for an odd moment of order $2j+1$ is $O_{K,j}(n^{-j-3/2})$ using the density bound below.

For the mean, slicing by the plane of the three points reduces nine coordinates to two orientation variables. Within each angular region, the section vertices depend affinely on plane height. A degree-ten polynomial therefore integrates out that height exactly. Rational quadrature and analytic remainder bounds give a certificate with $O_K(\log^2(1/\varepsilon))$ orientation evaluations as $\varepsilon$ tends to zero for fixed $K$. This counts evaluations. Rational operands grow with precision, and the geometric constants can make the general certificate expensive. The executable recognizes cubes and regular octahedra up to similarity and uses specialized formulas for them and for arbitrary tetrahedra. The `plan` command reports the work for the chosen method. [Orientation algorithm](paper/algorithm_orientation.tex) · [Tetrahedron algorithm](paper/algorithm_tetrahedron.tex)

## Exact cube series

Let $P$ be one quarter of the squared norm of the cross product of the two edges. For a rational polynomial in the nine vertex coordinates, define $C$ by linearity from $C(u^a)=\prod_{j=1}^9(a_j+1)^{-1}$. Then

$$\mathbb E[A]=\sum_{n=0}^\infty \frac{\binom{2n}{n}}{4^n}\, C\!\left(P(1-P)^n\right).$$

For any $N$, the first $N$ terms give a rational lower bound. Adding $4^{-N}\binom{2N}{N}C((1-P)^N)$ gives a rational upper bound. The absolute error after $N$ terms is at most $1/\sqrt{N+1}$. Lean proves these statements using the product of nine Lebesgue probability measures, identifies the area with half the Euclidean cross-product norm, and covers degenerate triangles. It also verifies $\mathbb E[A^2]=1/32$ and $\mathbb E[A^4]=11/4800$. [Series](CubeTriangle/Mean.lean) · [Euclidean area](CubeTriangle/Euclidean.lean) · [Explicit moments](CubeTriangle/ExplicitMoments.lean)

The density of $A^2$ gives the sharp asymptotic truncation error of this particular series. If $R_N$ is the mean minus the first $N$ terms and $g(0)$ is the initial density, then $R_N\sim 2g(0)N^{-3/2}/(3\sqrt{\pi})$. For the unit cube $g(0)\approx70.9615149045$, with its exact expression in the [distribution proof](paper/area_distribution.tex). For a continuous density bounded by $L$ on $[0,1]$, Lean proves the finite bound $R_N\le 2L\binom{2N}{N}/(3(N+1)4^N)$. [Density-dependent error proof](CubeTriangle/DensityRate.lean)

The faster degree-132 calculation uses exact rational arithmetic, bivariate polynomial interpolation and explicit enclosures of $\pi$ and $\sqrt2$. Its change of variables, truncation formula and finite reduction to classical logarithms and dilogarithms over $\mathbb Q(i,\sqrt2,\sqrt3)$ appear in the cube manuscript. [Calculation](Numerics.lean) · [Manuscript source](paper/cube_triangle_area.tex)

## Further results

For every full-dimensional convex three-polytope with algebraic vertices, even area moments are algebraic. Every odd moment has a finite evaluation in algebraic numbers, logarithms, products of two logarithms, and classical dilogarithms at algebraic arguments. For a fixed polytope the same finite list of special values works at every integer order. The construction integrates over polygonal sections and applies Stokes' theorem after a stereographic substitution. [Manuscript](paper/polytope_moments.pdf) · [Source](paper/polytope_moments.tex)

For a convex body in dimension $d\ge 2$, the CDF of $A^{d-1}$ is concave. In three dimensions this makes the density of $A^2$ decreasing, and its value at zero is $(12\pi/|K|)\,\mathbb E[1/\|X-Y\|]$ for independent uniform points $X,Y$. These properties sharpen the finite-degree moment and probability bounds. The planar density decreases from $12/|K|$, as recorded in earlier work. [Algorithm manuscript](paper/area_algorithm.pdf) · [Planar density](https://doi.org/10.1556/SSCMATH.52.2015.1.1301) · [Planar small-area limit](https://arxiv.org/abs/math/0208044)

The tetrahedron and octahedron calculations give the following means, rounded to 39 decimal places. At fixed volume, the regular tetrahedron uniquely minimizes the mean among tetrahedra, and the cube uniquely minimizes it among parallelepipeds, up to congruence. [Tetrahedron calculation](TetrahedronNumerics.lean) · [Octahedron calculation](paper/algorithm_octahedron.tex) · [Polytope manuscript](paper/polytope_moments.pdf)

| Solid | Mean area |
|---|---:|
| Regular tetrahedron of edge one | 0.043021225179604712053324985871784239980 |
| Tetrahedron with vertices $0,e_1,e_2,e_3$ | 0.059178969212877485076139253828067627698 |
| Scalene tetrahedron in the example file | 0.045697331631369670572618078914863704224 |
| Regular octahedron with vertices $\pm e_1,\pm e_2,\pm e_3$ | 0.181272505694171368042796647993297127881 |

For comparison, these classical means also use Euclidean triangles with straight edges. The choice between interior and boundary sampling changes the answer.

| Sampling law | Exact mean area | Reference |
|---|---:|---|
| Area-uniform in the unit square | $11/144$ | [Square triangle picking](https://mathworld.wolfram.com/SquareTrianglePicking.html) |
| Area-uniform in the unit disk | $35/(48\pi)$ | [Disk triangle picking](https://mathworld.wolfram.com/DiskTrianglePicking.html) |
| Arc-length-uniform on the unit circle | $3/(2\pi)$ | [Circle triangle picking](https://mathworld.wolfram.com/CircleTrianglePicking.html) |
| Volume-uniform in the unit ball | $9\pi/77$ | [Ball triangle picking](https://mathworld.wolfram.com/BallTrianglePicking.html) |
| Surface-uniform on the unit sphere in $\mathbb R^3$ | $\pi/5$ | [Inscribed polytope area, Theorem 9 with four faces](https://pub.ist.ac.at/~edels/Papers/2021-J-05-RandomTriangle.pdf) |

## Reproduce the proofs and certificates

```sh
lake exe cache get
lake build
lake test
lake comparator
lake env lean --run Numerics.lean
lake env lean --run TetrahedronNumerics.lean
```

The twelve Comparator declarations cover the cube series and its two error bounds, Euclidean area, three rectangular-box results, an orientation denominator lemma, a tetrahedron section determinant, determinacy of a bounded nonnegative law from its even moments, the binomial CDF inequality, and the finite mean-series error bound for a continuous bounded density. The Challenge module contains the statement placeholders, and Solution imports the proofs. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json) · [Formalization metadata](formalization.yaml)

The geometric derivations for general polytopes, the numerical error analyses, the density and its normalization, the finite special-function representation and the sheared-parallelepiped inequality have manuscript proofs. The Lean executables implement the resulting algorithms. The square, disk, circle, ball and sphere values in the comparison table come from the cited literature. [Box proofs](CubeTriangle/Boxes.lean) · [Determinacy proof](CubeTriangle/MomentBounds.lean) · [CDF inequality](CubeTriangle/BinomialCDF.lean)

Earlier references for the cube problem include Weisstein's estimate $0.15107\pm0.00003$ and Beck's discussion of the first area moment. [MathWorld](https://mathworld.wolfram.com/CubeTrianglePicking.html) · [Beck, 2025, §1.2.2](https://www2.karlin.mff.cuni.cz/~beckd/lectures/DISSERTATION.pdf)
