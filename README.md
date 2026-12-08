# Area of a random triangle in a polytope

For three independent uniform interior points of a full-dimensional convex polytope in $\mathbb R^3$ with algebraic vertices, let $A$ denote their triangle area. Every odd moment, including the mean, has a finite evaluation using algebraic numbers, logarithms, products of two logarithms, and classical dilogarithms at algebraic arguments. Even moments are algebraic, and rational vertices give rational even moments. The proof gives an algorithm from the vertices and the moment order. [Manuscript](paper/polytope_moments.pdf) · [LaTeX source](paper/polytope_moments.tex)

The proof sorts vertex heights in each possible direction. The Jacobian for the plane through the three points turns an odd area power into an even power of a planar determinant. After polynomial section integration, two slope variables remain. A stereographic substitution and Stokes' theorem reduce those integrals to logarithms and dilogarithms along the polygon edges.

For a fixed polytope, the same finite list of logarithms and dilogarithms suffices for every moment order. Only the algebraic coefficients change. Corollary 4 gives the construction.

The tetrahedron calculation supplies an explicit formula for arbitrary tetrahedra. Two evaluations, rounded to 39 decimal places, are

| Solid | Mean triangle area |
|---|---:|
| Regular tetrahedron of edge one | 0.043021225179604712053324985871784239980 |
| Tetrahedron with vertices $0,e_1,e_2,e_3$ | 0.059178969212877485076139253828067627698 |

The section formula and analytic quadrature error bound are proved in the manuscript. Lean reproduces the enclosures using exact rational arithmetic. Within their respective fixed-volume classes, the regular tetrahedron and cube uniquely minimize mean triangle area among tetrahedra and parallelepipeds. [Tetrahedron calculation](TetrahedronNumerics.lean)

Lean proves both rectangular-box bounds and the equality condition for fixed volume. It also proves the nonvanishing denominator lemma for the boundary integration and the determinant identity for a quadrilateral tetrahedron section. The all-polytope moment theorem, the reduction to special functions, and the extension of the box inequalities to sheared parallelepipeds are manuscript proofs. [Box proofs](CubeTriangle/Boxes.lean) · [Denominator proof](CubeTriangle/Chamber.lean) · [Section proofs](CubeTriangle/Tetrahedron.lean)

## Unit cube

Choose three vertices independently and uniformly from the solid cube $[0,1]^3$. Their mean Euclidean triangle area begins

$$0.151076027132377761877644836188464828565\ldots$$

### Exact series

Let $P$ be one quarter of the squared norm of the cross product of the two edges. For a rational polynomial in the nine vertex coordinates, define $C$ by linearity from $C(u^a)=\prod_{j=1}^9(a_j+1)^{-1}$. The mean is

$$\sum_{n=0}^\infty \frac{\binom{2n}{n}}{4^n} C\!\left(P(1-P)^n\right).$$

A further theorem identifies the coordinate area with half the Euclidean norm of Mathlib’s edge cross product, including degenerate triangles. The Lean theorem starts with the product of nine copies of Lebesgue probability measure on the unit interval. It verifies $0\le P\le 3/4$, integrates each monomial using Fubini, and proves the binomial identity through the degenerate case $P=0$.

For any $N$, the first $N$ rational terms give a lower bound. Adding $4^{-N}\binom{2N}{N} C((1-P)^N)$ gives a rational upper bound. The absolute error after the first $N$ terms is at most $1/\sqrt{N+1}$. The degree can therefore be chosen before the moments are evaluated.

The auxiliary [moment proofs](CubeTriangle/ExplicitMoments.lean) evaluate $\mathbb E[A^2]=1/32$ and $\mathbb E[A^4]=11/4800$. They expand the three projected determinants and check the rational arithmetic in the Lean kernel.

### Numerical evaluation

The [paper](paper/cube_triangle_area.pdf) and [LaTeX source](paper/cube_triangle_area.tex) give a faster evaluation. Parameterizing the plane of the triangle reduces the integral to two slopes. A degree-132 expansion then certifies the displayed digits. The final two sections give a finite reduction to classical logarithms and dilogarithms with arguments in $\mathbb Q(i,\sqrt2,\sqrt3)$.

The numerical companion uses Lean's exact rational arithmetic. It checks the two section-weight polynomials by bivariate interpolation, evaluates the truncated series, encloses $\pi$ and $\sqrt2$, and checks the rounding. The change of variables for the faster series, its connection to the 39-digit interval, and the dilogarithm reduction have paper proofs. The four cube declarations in Comparator cover the rational series, both finite-degree bounds, and the Euclidean cross-product interpretation.

## Reproduce

The project pins Lean and Mathlib through the toolchain and Lake manifest. In a checkout with Lean installed, run

```sh
lake exe cache get
lake build
lake comparator
lake env lean --run Numerics.lean
lake env lean --run TetrahedronNumerics.lean
```

[Challenge.lean](Challenge.lean) states the results using only Mathlib imports. Its statement placeholders are deliberate. [Solution.lean](Solution.lean) imports the proof development. [comparator.json](comparator.json) gives the compared names and permitted axioms. [formalization.yaml](formalization.yaml) records authorship, provenance and formal scope.

## References

- E. W. Weisstein, “Cube Triangle Picking,” gives the earlier numerical estimate $0.15107\pm0.00003$. [MathWorld](https://mathworld.wolfram.com/CubeTrianglePicking.html)
- D. Beck, *Random polytopes*, Charles University, 2025, §1.2.2, p. 29, describes the status of the first area moment. [Thesis](https://www2.karlin.mff.cuni.cz/~beckd/lectures/DISSERTATION.pdf)
