# Manuscript

[Read the paper](main.pdf), *Moments and distributions of random triangle areas in convex bodies*.

The paper gives the exact cube series, a finite special-function reduction for
moments in algebraic three-polytopes, the density of the area power in general
convex bodies, and algorithms for rational vertices. The appendices work out
the cube and tetrahedron section weights. The verification section identifies
the statements covered by the Lean formalization.

## Build

From this directory, run `make` with `latexmk` and `pdflatex` installed.
With Tectonic, run `make TECTONIC=tectonic`. Both commands build `main.pdf`
from the same sources. Run `make check` to check references and overflowing
lines.

[main.tex](main.tex) defines the notation and orders the sections. The proofs
are in [sections/](sections/) and [appendices/](appendices/). The bibliography is in [references.tex](references.tex).
