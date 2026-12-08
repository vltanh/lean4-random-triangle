# Results and proof status

Take three independent uniform points in the specified body. Their straight-line triangle has Euclidean area $A$. The mathematical results below concern volume-uniform points in full-dimensional convex bodies unless a different law is specified. The manuscripts, formalization and software are collected in [PR #4](https://github.com/vltanh/lean4-random-triangle/pull/4).

## Exact mean and moments

| Result | What is established | Proof |
|---|---|---|
| Unit cube | A positive rational series sums to the exact mean. Each partial sum gives a rational lower bound on the mean and comes with a computable rational upper bound. The uniform error bound after $N$ terms is $1/\sqrt{N+1}$. Also $0\le A^2\le 3/4$, $\mathbb E A^2=1/32$ and $\mathbb E A^4=11/4800$. | [Series and bounds](../CubeTriangle/Mean.lean) · [Even moments](../CubeTriangle/ExplicitMoments.lean) |
| Faster cube evaluation | A second series converges geometrically. Its orientation moments lie in $\mathbb Q+\mathbb Q\pi^2$. A finite endpoint rule expresses the mean in logarithms, products of two logarithms and classical dilogarithms over $\mathbb Q(i,\sqrt2,\sqrt3)$. | [Manuscript](../paper/cube_triangle_area.pdf) |
| Every algebraic three-polytope | All even moments are algebraic. They are rational for rational vertices. Every odd moment has a finite evaluation in algebraic numbers, logarithms, products of logarithms and classical dilogarithms of algebraic arguments. For each fixed polytope, one number field and one finite list of constants suffice for **all** moment orders. In particular, its nonnegative integer moments span a finite-dimensional vector space over $\mathbb Q$. | [Manuscript, Theorem 1 and fixed-polytope corollary](../paper/polytope_moments.pdf) |
| Shape comparisons | Among parallelepipeds of prescribed volume, the cube uniquely minimizes mean triangle area up to congruence. Among tetrahedra of prescribed volume, the regular tetrahedron uniquely minimizes it. Two-sided bounds use the arithmetic mean and root-mean-square of the three pairwise products of the singular values of the affine map from the reference shape. | [Manuscript](../paper/polytope_moments.pdf) · [Lean rectangular-box bounds and equality condition](../CubeTriangle/Boxes.lean) |

For the cube series put $P=A^2$, $c_n=4^{-n}\binom{2n}{n}$, and define $C$ by linearity from $C(u^\alpha)=\prod_{i=1}^{9}(1+\alpha_i)^{-1}$. Then $\mathbb E[A]=\sum_{n\ge0}c_n C(P(1-P)^n)$. The area polynomial is one quarter the squared norm of the edge cross product. [Definition and geometric identity](../CubeTriangle/Euclidean.lean)

The three-polytope manuscript also treats independent points drawn from **three different algebraic polytopes** with algebraic-coefficient polynomial probability densities. It gives the odd-moment evaluation when one vertex is a prescribed algebraic point. For rational vertices, the algebraic arguments of the special functions can be constructed with straightedge and compass. [Extensions following the fixed-polytope corollary](../paper/polytope_moments.tex)

Reichenwallner described the status of three-dimensional means in 2017. Beck still listed the cube's first area moment among unknown values in 2025. These are historical comparisons. [Cube manuscript](../paper/cube_triangle_area.pdf) · [Reichenwallner, §2](https://doi.org/10.1007/s00605-017-1077-3) · [Beck, §1.2.2, p. 29](https://www2.karlin.mff.cuni.cz/~beckd/lectures/DISSERTATION.pdf#page=40)

## Distribution and endpoints

For a convex body $K\subset\mathbb R^d$ of volume $V>0$, $d\ge2$, the variable $B=A^{d-1}$ has a **continuous nonincreasing density** $g$. Its CDF is concave. If $\kappa_j$ is unit $j$-ball volume and $X,Y$ are independent uniform points of $K$, then

$$g(0)=\frac{3\,2^{d-1}\kappa_{d-1}}{V}\,\mathbb E\lVert X-Y\rVert^{2-d}.$$

Consequently $\Pr(A\le a)\le g(0)a^{d-1}$ and the two sides are asymptotic as $a\downarrow0$. Equivalently $B$ is a mixture of uniform interval laws, yielding bounds on odd moments from even moments in three dimensions. The planar density result and planar small-area asymptotic predate this project. [Distribution proof and references](../paper/area_distribution.tex)

For the unit cube the small-area coefficient and the asymptotic error $R_N$ of the positive rational mean series are

$$g(0)=12\pi\left[2\log\big((2+\sqrt3)(1+\sqrt2)\big)-2\pi/3+\tfrac25(1+\sqrt2-2\sqrt3)\right],\qquad R_N\sim\frac{2g(0)}{3\sqrt\pi}\,N^{-3/2}.$$

The manuscript proves the specialization to the cube, including the geometric density formula. Lean proves the finite mean-series inequality for a continuous bounded density. [Asymptotic proof](../paper/area_algorithm.pdf) · [Lean inequality](../CubeTriangle/DensityRate.lean)

## Algorithms and numerical results

From $n$ even moments, the algorithm gives simultaneous CDF bounds of uniform width $O_K(n^{-1/2})$. It bounds an odd moment of order $2j+1$ using even moments through order $2j+2n$, with error $O_{K,j}(n^{-j-3/2})$. A bounded nonnegative area law is uniquely determined by all its even moments. The determinacy theorem and the basic binomial CDF inequality have Lean proofs. The quantitative geometric bounds have manuscript proofs. [Reconstruction](../paper/area_algorithm.pdf) · [Determinacy](../CubeTriangle/MomentBounds.lean) · [Binomial bound](../CubeTriangle/BinomialCDF.lean)

For a rational three-polytope triangulated into $t$ tetrahedra, the first $j$ even moments can be computed in $O(tj^3+j^{10})$ exact arithmetic operations after constructing the hull. For fixed $K$, the general certified mean rule uses $O_K(\log^2(1/\varepsilon))$ orientation evaluations for interval width $\varepsilon$. These counts exclude bit growth of exact operands. Specialized section formulas cover cubes, all tetrahedra and regular octahedra. [General algorithm](../paper/algorithm_orientation.tex) · [Tetrahedra](../paper/algorithm_tetrahedron.tex) · [Octahedron](../paper/algorithm_octahedron.tex)

| Solid | Mean area rounded to 39 decimal places |
|---|---|
| Unit cube | 0.151076027132377761877644836188464828565 |
| Unit-edge regular tetrahedron | 0.043021225179604712053324985871784239980 |
| Coordinate tetrahedron with vertices $0,e_1,e_2,e_3$ | 0.059178969212877485076139253828067627698 |
| Scalene tetrahedron in [the example file](../examples/scalene-tetrahedron.json) | 0.045697331631369670572618078914863704224 |
| Regular octahedron with vertices $\pm e_i$ | 0.181272505694171368042796647993297127881 |

For the stated octahedron the first three positive even moments are $9/200$, $937/196000$ and $938881/1185408000$. The C++17/GMP calculator and the Lean reference program provide exact even moments, odd-moment and CDF bounds, a fast floating estimate, work estimates and mean certificates. The numerical enclosures rely on the manuscript derivations and outward arithmetic. [Examples and proofs](../paper/area_algorithm.pdf) · [C++ guide](../cpp/README.md)

## Formal comparison

Palomar's package specifies twelve declarations covering the exact cube series, two truncation bounds, Euclidean area, three rectangular-box bounds/equality results, an orientation denominator lemma, a tetrahedron section determinant, moment determinacy, a binomial CDF inequality and a finite density-dependent mean-series bound. Additional Lean results include the two explicit cube moments, an exact tetrahedron section weight, and degree-ten quadrature identities. [Comparator configuration](../comparator.json) · [Scope and axiom declarations](../formalization.yaml)

## Comparisons that are already known

The mean in the unit square is $11/144$. For radius one the means are $35/(48\pi)$ in the disk, $3/(2\pi)$ on the circle, $9\pi/77$ in the ball, and $\pi/5$ on the sphere in three dimensions. Circle and sphere here use uniform boundary points joined by straight chords. Planar area-density monotonicity also predates this project. [Square](https://mathworld.wolfram.com/SquareTrianglePicking.html) · [Disk](https://mathworld.wolfram.com/DiskTrianglePicking.html) · [Circle](https://mathworld.wolfram.com/CircleTrianglePicking.html) · [Ball, Buchta–Müller](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/random-polytopes-in-a-ball/35C9530881B0C052B51A8F38E0B88FF0) · [Sphere, Akopyan–Edelsbrunner–Nikitenko, Thm. 9](https://pub.ista.ac.at/~edels/Papers/2021-J-05-RandomTriangle.pdf) · [Planar density, Fabila-Monroy–Huemer–Mitsche, Lemma 2.2](https://doi.org/10.1556/SSCMATH.52.2015.1.1301)

Exact polynomial integration on rational simplices also has established algorithms. The even-moment calculation applies such integration after tetrahedralizing the solid and exploiting the independence of the three sampled points. The odd-moment reduction must additionally integrate an area radical. [Baldoni et al., *How to integrate a polynomial over a simplex*](https://www.math.ucdavis.edu/~deloera/researchsummary/mathcompintegration.pdf)

## Remaining questions

1. **A compact formula for the cube mean.** Carry out the endpoint evaluation symbolically, combine equivalent dilogarithm values and validate the resulting expression against the existing certificate. The existence of a finite special-function expression is already a manuscript result. The length of a simplification and whether dilogarithms can be eliminated remain undetermined here. [Cube endpoint rule](../paper/cube_triangle_area.tex)
2. **The full cube area distribution.** The even moments determine the distribution uniquely and the algorithm gives converging CDF bounds. Find an explicit formula over its support, or a tractable differential equation with the critical intervals and initial data needed to evaluate it. The formula for the density at zero gives an endpoint check. [Distribution theorem](../paper/area_distribution.tex) · [Historical distribution question](https://mathworld.wolfram.com/CubeTrianglePicking.html)
3. **High precision for general input.** The general geometric mean algorithm takes $O_K(\log^2(1/\varepsilon))$ angular evaluations for fixed $K$. Quantify the dependence of actual bit cost on vertex count, coordinate bit length and nearly degenerate shapes. For rational $K$, the mean times $|K|^3$ is the volume under the graph of $A$ on $K^3$, a compact rational semialgebraic set. General algorithms can approximate such volumes at arbitrary prescribed precision. [Geometric cost analysis](../paper/algorithm_orientation.tex) · [Lairez–Mezzarobba–Safey El Din, ISSAC 2019](https://arxiv.org/abs/1904.11705)

**Remaining verification work.** The most useful next formalization is the change of variables from the three sampled points to the plane integral, followed by its quadrature error bound. A fully checked proof would connect vertex input to the reported general mean interval. The current geometric justification is in the manuscript. [Plane reduction and proof coverage](../paper/area_algorithm.pdf)
