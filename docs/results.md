# Results and proof status

Take three independent uniform points in the specified body. Their straight-line triangle has Euclidean area $A$. The mathematical results below concern volume-uniform points in full-dimensional convex bodies unless a different law is specified.

## Algebraic polytopes

All even moments are algebraic. Every odd moment has a finite evaluation in algebraic numbers, logarithms, products of logarithms and classical dilogarithms of algebraic arguments. For each fixed polytope, one number field and one finite list of constants suffice for every nonnegative integer order. In particular, its nonnegative integer moments span a finite-dimensional vector space over $\mathbb Q$. [Moment theorem and fixed-polytope corollary](paper/main.pdf)

The moment theorem also treats independent points drawn from distinct algebraic polytopes with algebraic-coefficient polynomial probability densities, or triangles with one prescribed algebraic vertex. For rational vertices, the algebraic arguments of the special functions can be constructed with straightedge and compass. [Extensions following the fixed-polytope corollary](paper/sections/polytope-moments.tex)

## Rational vertices and the C++ evaluator

The C++17/GMP calculator and the Lean reference program take rational
vertices and provide exact even moments and bounds on odd moments and
cumulative probabilities. They can estimate the mean quickly or enclose
it in a certified interval.
[C++ guide](../cpp/README.md) · [Example inputs](../examples/)

### Recovering the distribution

For rational vertices, the even moments are rational. A bounded nonnegative
area law is uniquely determined by all its even moments. From $n$ even
moments, the evaluator gives simultaneous CDF bounds of uniform width
$O_K(n^{-1/2})$. It bounds an odd moment of order $2j+1$ using even moments
through order $2j+2n$, with error $O_{K,j}(n^{-j-3/2})$.
[Quantitative bounds](paper/main.pdf)

Lean proves even-moment determinacy and the binomial CDF inequality.
[Determinacy](../RandomTriangle/Probability/EvenMomentDeterminacy.lean) · [Binomial bound](../RandomTriangle/Probability/BinomialCDF.lean)

### Computational cost

For fixed $K$, the general mean rule uses $O_K(\log^2(1/\varepsilon))$
orientation evaluations for interval width $\varepsilon$. The panel count
depends on the shape of $K$, and the degree grows logarithmically with
$1/\varepsilon$. Lean proves that the rational evaluator records one call
per orientation node and that the returned interval contains the
volume-uniform mean with width at most $\varepsilon$. The theorem assumes
the volume change of variables, the rational section formula, and continuous
sector profiles with geometrically bounded panel Taylor coefficients. It
uses the rule with its checked nodes, weights, and monomial identities.
[Mean algorithm](paper/sections/mean/orientation.tex) · [Lean enclosure proof](../RandomTriangle/Numerics/Polytope/OrientationMean.lean)

Given a partition into $t$ tetrahedra, the even moments through order $2j$
take $O(tj^3+j^{10})$ exact arithmetic operations. Rule construction and
exact operand sizes affect bit cost. The calculator's `plan` command
reports the chosen method and its degree or node count.
[Even-moment cost](paper/sections/even-moments.tex) · [Planning command](../cpp/README.md#computational-complexity)

### Numerical examples

Specialized section formulas cover cubes, all tetrahedra, and regular
octahedra. The intervals used to round these means follow from the
manuscript formulas and outward arithmetic.
[Cube](paper/appendices/cube-section-series.tex) · [Tetrahedra](paper/sections/mean/tetrahedron.tex) · [Octahedron](paper/sections/mean/octahedron.tex)

| Solid | Mean area rounded to 39 decimal places |
|---|---|
| Unit cube | 0.151076027132377761877644836188464828565 |
| Unit-edge regular tetrahedron | 0.043021225179604712053324985871784239980 |
| Coordinate tetrahedron with vertices $0,e_1,e_2,e_3$ | 0.059178969212877485076139253828067627698 |
| Scalene tetrahedron in [the example file](../examples/scalene-tetrahedron.json) | 0.045697331631369670572618078914863704224 |
| Regular octahedron with vertices $\pm e_i$ | 0.181272505694171368042796647993297127881 |

For the stated octahedron, $\mathbb E[A^2]=9/200$,
$\mathbb E[A^4]=937/196000$, and $\mathbb E[A^6]=938881/1185408000$.
[Examples and proofs](paper/main.pdf)

## The unit cube

| Result | What is established | Proof |
|---|---|---|
| Unit cube | A positive rational series sums to the exact mean. Each partial sum gives a rational lower bound on the mean and comes with a computable rational upper bound. The uniform error bound after $N$ terms is $1/\sqrt{N+1}$. Also $0\le A^2\le 3/4$, $\mathbb E A^2=1/32$ and $\mathbb E A^4=11/4800$. | [Series and bounds](../RandomTriangle/Cube/Mean.lean) · [Even moments](../RandomTriangle/Cube/ExplicitMoments.lean) |
| Faster cube evaluation | A second series converges geometrically. Its orientation moments lie in $\mathbb Q+\mathbb Q\pi^2$. A finite endpoint rule expresses the mean in logarithms, products of two logarithms and classical dilogarithms over $\mathbb Q(i,\sqrt2,\sqrt3)$. | [Manuscript](paper/main.pdf) |

For the cube series put $P=A^2$, $c_n=4^{-n}\binom{2n}{n}$, and define $C$ by linearity from $C(u^\alpha)=\prod_{i=1}^{9}(1+\alpha_i)^{-1}$. Then $\mathbb E[A]=\sum_{n\ge0}c_n C(P(1-P)^n)$. The area polynomial is one quarter the squared norm of the edge cross product. [Definition and geometric identity](../RandomTriangle/Geometry/CrossProduct.lean)

For the unit cube the small-area coefficient and the asymptotic error $R_N$ of the positive rational mean series are

$$g(0)=12\pi\left[2\log\big((2+\sqrt3)(1+\sqrt2)\big)-2\pi/3+\tfrac25(1+\sqrt2-2\sqrt3)\right],\qquad R_N\sim\frac{2g(0)}{3\sqrt\pi}\,N^{-3/2}.$$

The manuscript proves the specialization to the cube, including the geometric density formula. Lean proves the finite mean-series inequality for a continuous bounded density. [Asymptotic proof](paper/main.pdf) · [Lean inequality](../RandomTriangle/Probability/DensityTail.lean)

## Parallelepipeds and tetrahedra

Among parallelepipeds of prescribed volume, the cube uniquely minimizes mean triangle area up to congruence. Among tetrahedra of prescribed volume, the regular tetrahedron uniquely minimizes it. Two-sided bounds use the arithmetic mean and root-mean-square of the three pairwise products of the singular values of the affine map from the reference shape. [Affine comparison](paper/sections/shape-comparisons.tex) · [Lean rectangular-box bounds and equality](../RandomTriangle/Cube/Boxes.lean)

## Convex bodies in higher dimensions

For a convex body $K\subset\mathbb R^d$ of volume $V>0$, $d\ge2$, the variable $B=A^{d-1}$ has a **continuous nonincreasing density** $g$. Its CDF is concave. If $\kappa_j$ is unit $j$-ball volume and $X,Y$ are independent uniform points of $K$, then

$$g(0)=\frac{3\,2^{d-1}\kappa_{d-1}}{V}\,\mathbb E\lVert X-Y\rVert^{2-d}.$$

Consequently $\Pr(A\le a)\le g(0)a^{d-1}$ and the two sides are asymptotic as $a\downarrow0$. Equivalently $B$ is a mixture of uniform interval laws, yielding bounds on odd moments from even moments in three dimensions. [Distribution proof and references](paper/sections/area-distribution.tex)

## Formal comparison

The compared theorems give the square-root integral series and truncation bounds for arbitrary finite measures, even-moment determinacy, a binomial CDF inequality, and a finite bound under a continuous bounded density. They give the stereographic denominator formula, the signed tetrahedron pullback and determinant formulas for arbitrary real $a,b$, and the exact value of the three-slab height expression at slopes $(1/3,2/3)$. The cube comparison includes exact polynomial integration, the second and fourth area moments, the mean series and its truncation bounds, and extremality among rectangular boxes. The cubature statements cover degree-ten exactness of the height rule and a joint bound on the general evaluator’s actual orientation calls and its mean enclosure under explicit geometric hypotheses. [Challenge](../Palomar/Challenge.lean) · [Statement alignment](../Palomar/formalization.yaml)

## Prior work and classical comparisons

Beck's 2025 thesis reports that exact mean triangle areas in dimension three
and higher were known only for balls. Weisstein records a numerical estimate
for the cube, and Reichenwallner gives polynomial moment bounds for the mean
in a tetrahedron. [Beck, §1.2.2, p. 29](https://www2.karlin.mff.cuni.cz/~beckd/lectures/DISSERTATION.pdf#page=39) · [MathWorld](https://mathworld.wolfram.com/CubeTrianglePicking.html) · [Reichenwallner, §2](https://doi.org/10.1007/s00605-017-1077-3)

The mean in the unit square is $11/144$. For radius one the means are $35/(48\pi)$ in the disk, $3/(2\pi)$ on the circle, $9\pi/77$ in the ball, and $\pi/5$ on the sphere in three dimensions. Circle and sphere here use uniform boundary points joined by straight chords. Planar area-density monotonicity also predates this project. [Square](https://mathworld.wolfram.com/SquareTrianglePicking.html) · [Disk](https://mathworld.wolfram.com/DiskTrianglePicking.html) · [Circle](https://mathworld.wolfram.com/CircleTrianglePicking.html) · [Ball, Buchta–Müller](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/random-polytopes-in-a-ball/35C9530881B0C052B51A8F38E0B88FF0) · [Sphere, Akopyan–Edelsbrunner–Nikitenko, Thm. 9](https://pub.ista.ac.at/~edels/Papers/2021-J-05-RandomTriangle.pdf) · [Planar density, Fabila-Monroy–Huemer–Mitsche, Lemma 2.2](https://doi.org/10.1556/SSCMATH.52.2015.1.1301)

Grimmett and Janson derive the small-area asymptotic in the plane.
[On smallest triangles](https://arxiv.org/abs/math/0208044)

Exact polynomial integration on rational simplices also has established algorithms. The even-moment calculation applies such integration after tetrahedralizing the solid and exploiting the independence of the three sampled points. The odd-moment reduction must additionally integrate an area radical. [Baldoni et al., *How to integrate a polynomial over a simplex*](https://www.math.ucdavis.edu/~deloera/researchsummary/mathcompintegration.pdf)

## Remaining questions

1. **A compact formula for the cube mean.** Carry out the endpoint evaluation symbolically, combine equivalent dilogarithm values and validate the resulting expression against the existing certificate. The endpoint rule gives a finite special-function expression. The length of a simplification and whether dilogarithms can be eliminated remain undetermined here. [Cube endpoint rule](paper/appendices/cube-dilogarithms.tex)
2. **The full cube area distribution.** The even moments determine the distribution uniquely and the algorithm gives converging CDF bounds. Find an explicit formula over its support, or a tractable differential equation with the critical intervals and initial data needed to evaluate it. The formula for the density at zero gives an endpoint check. [Distribution theorem](paper/sections/area-distribution.tex) · [Historical distribution question](https://mathworld.wolfram.com/CubeTrianglePicking.html)
3. **High precision for general input.** The general geometric mean algorithm takes $O_K(\log^2(1/\varepsilon))$ angular evaluations for fixed $K$. Quantify the dependence of actual bit cost on vertex count, coordinate bit length and nearly degenerate shapes. For rational $K$, the mean times $|K|^3$ is the volume under the graph of $A$ on $K^3$, a compact rational semialgebraic set. General algorithms can approximate such volumes at arbitrary prescribed precision. [Geometric cost analysis](paper/sections/mean/orientation.tex) · [Lairez–Mezzarobba–Safey El Din, ISSAC 2019](https://arxiv.org/abs/1904.11705)

**Remaining verification work.** The manuscript establishes the chart volume
formula, section algorithm, and complex disk estimates. The comparison
takes the corresponding geometric facts as hypotheses. The vertex-input
theorem applies the enclosure to successful runs, and the rule
construction’s termination has a manuscript proof.
[Plane reduction and proof coverage](paper/main.pdf)
