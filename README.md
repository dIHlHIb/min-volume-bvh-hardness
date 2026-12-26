# Minimum-volume bounding box hierarchies on tetrahedral fans

**dIHlHIb** · [Paper](paper.pdf) · [TeX source](paper.tex) · [Citation](CITATION.cff)

**Lean status.** Strong NP-completeness (Theorem 1) is **not** proved in Lean. Lean proves the finite objective reduction from a lattice network budget to the scaled volume threshold, with separators constrained only by coordinate bounds. Mesh validity, the passage from embedded networks to the lattice, polynomial encoding and hardness are not formalized. See [Lean proof of the finite reduction](#lean-proof-of-the-finite-reduction).

## Question and answer

Problem BoundingVolumeHierarchy in [Ten Problems in Geobotics, version 2, pp. 20–22](https://arxiv.org/pdf/2408.12657v2#page=22), by Mikkel Abrahamsen and Dan Halperin, specifies a polyhedron together with a tetrahedralization. Can a polynomial-time algorithm find a rooted binary tree of minimum total axis-aligned bounding box volume? Each tetrahedron labels one leaf. Each node, including the root and every leaf, pays for the tight box around its descendant cells.

**The threshold problem is strongly NP-complete.** An exact polynomial-time optimizer would imply P = NP. This holds with integer vertices and budget, even in a pyramid whose tetrahedra share an edge. Every node box has the same lower corner and height. Dropping the apex gives the planar area result. Omitting leaves subtracts a computable constant from the threshold.

The proof turns shared path lengths in a directed network into sums of coordinate minima. A large integer separates consecutive lengths even after multiplying two box dimensions. Each tip of a triangulated fan produces two cells with equal boxes. Removing one of those leaves also removes a parent costing at least as much. This lower bound holds even when the two copies belong to opposite sides of the root.

## Lean proof of the finite reduction

Lean proves the finite objective reduction but not Theorem 1. Run `sh check.sh` with Lean 4.19.0 and Std. For all nonempty finite sets of nonnegative integer grid terminals and all nonnegative integer budgets, `Fan.integerReduction` proves both directions from a monotone lattice network budget to the scaled all-node volume threshold on two labelled cells per terminal. It allows any integer separators in the scaled unit square. Lean also checks the floor decoder and proves the four-terminal optimum. The geometry needed for a valid mesh, passage from arbitrary embedded networks to the lattice, and complexity claims remain outside the proof. See [coverage](STATUS.md).

## One-command check

From this directory, with Python 3.9 or later, run

```sh
python3 -B check.py
```

Only the standard library is needed. The test is deterministic, offline and single-process. It writes no files.

```text
PASS   133 instances, 620469 labeled trees
Example   L=5, trees=135135, volume=240810, ties=9
K=4   240810 > 240606   NO
K=5   240810 <= 240864   YES
Integer volume=4135553424720, unscaled half surface area=244611
```

[The exhaustive searches](exhaustive.py) enumerate grid vertex sets for the network and all unordered labeled full binary trees for the mesh. Each root split is oriented by its first label. Cartesian products retain every score, including ties. Volumes come from scaled integer vertices. [The test driver](check.py) checks the fan, the deletion inequality for each tree, both decision boundaries, the decoded length and the residual for volume and half surface area.

There are 129 nonempty subsets of size at most three on a 3 by 3 grid. Four further cases test a diagonal, an antichain, a square and the paper example. The tests use budgets L−1 and L. For the origin alone the former is a negative boundary test. The example uses a scale factor of 258. Divide integer volumes by its cube and integer surface areas by its square to compare with the unscaled values.

To rebuild the five-page paper, run `pdflatex -no-shell-escape paper.tex` with a standard TeX installation. No external figure files are required.

## Prior work

* The reduction starts from the rectilinear Steiner arborescence problem. [Theorem 2.8 of Shi and Su](https://doi.org/10.1137/S0097539704371353) supplies its strong NP-completeness. [Section 2 of the flip-distance paper](https://arxiv.org/pdf/1209.0579#page=2) by Aichholzer, Mulzer and Pilz explicitly records the polynomial grid. [Proposition 3.1 of Maßberg](https://arxiv.org/pdf/1508.06792#page=4) on binary branch placement already gives the coordinatewise minima. The enclosing-interval version follows directly. A fixed leaf order instead permits dynamic programming over consecutive intervals.
* [The graphics construction paper](https://doi.org/10.1145/2492054.2492055) by Karras and Aila, Section 3, describes hardness as a belief. [The ray-tracing survey](https://doi.org/10.1111/cgf.142662) by Meister and coauthors, Section 10, identifies a proof as an open problem. The paper here also treats the fixed-leaf surface area heuristic under its specified assumptions.
* [Binary set merging](https://doi.org/10.1109/ICDCS.2015.53) by Ghosh and coauthors, Theorem A.7, permits arbitrary set systems. *Sort-based Query-adaptive Loading of R-trees* by Achakeev and coauthors, technical report, Section 4, Theorem 1, minimizes a single level of rectangle buckets of sizes two and three. A full binary tree charges additional nodes inside triples and above buckets.

## Limits and status

The proof concerns exact optimization with one primitive per leaf and no duplication of primitives. Cells may be thin. It gives no constant relative approximation gap or performance guarantee for actual collision tests or ray tracing. The finite checks stop at eight cells and do not prove the theorem. Priority is a literature-search judgment.

AI was used heavily for the proofs, software, review and writing. There have been two independent AI reviews, and the first of them also revised the text. No human expert or journal has reviewed this work.

The code is under MIT. The paper, figure and documentation are under CC BY 4.0. See [LICENSE](LICENSE).
