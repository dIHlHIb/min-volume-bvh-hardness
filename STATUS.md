# Lean coverage of Theorem 1

**Partial proof of Theorem 1.** The principal result is
`quantitativeReduction : FanReduction`. The source in
[Statement.lean](lean/Statement.lean) is a finite branching description
with potentially nonintegral Steiner points. The target is a hierarchy on
an explicitly constructed integer fan, with a signed integer budget.

All names below are in namespace `Fan`. The results use Lean 4.19.0 and
Std. Run `sh check.sh` at the package root. It checks a clean copy of the
sources, prints dependencies and tests three changes to the example.
There is no native proof computation. Code by dIHlHIb under MIT. Text under
CC BY 4.0.

## PROVED

* **Integer network model and Lemma 2** — `lattice`, `draw`, `normalize`.
  A `Grid` starts at the origin and adds distinct points with a west or
  south predecessor. Each addition costs one. Terminals can be anywhere,
  including the origin. The proof removes overlap charges by extending a
  grid only at missing points. Conversely it grafts branches at predecessor
  labels, filters unused vertices and normalizes to a full binary tree.
  `length` subtracts the height of the coordinatewise minimum at each fork.
* **Lemma 3** — `expand_labels`, `expand_cost`, `project`. Expansion adds
  exactly twice the sum of the leaf costs. Deleting one copy of each label
  saves at least this much in every tree. Neither siblinghood nor contiguous
  labels are assumed.
* **Sections 3–4** — `distinctRays`, `separate`, `between_short`,
  `enclosing`, `scaled_score`. Different terminals give different slopes.
  Adding adjacent tip vectors gives an intermediate ray in the scaled
  unit square. `corners` lists the four scaled vertices for each side of
  a tip. A fold of coordinate maxima gives the exact box since the origin
  is present. Every node is charged, including the root and leaves.
* **Gap and decoder** — `identity`, `residualBound`, `gap`, `threshold`,
  `decoder`. Adding 2MS on both sides avoids signed budgets. For any
  least route length and cheapest unscaled double-copy tree supplied to the decoder, natural division gives the exact
  floor, even in a tie. There is no uniqueness assumption.
* **Decision equivalence** — `integerReduction`. For every nonempty
  duplicate-free list of lattice terminals, any upper coordinate bound U,
  any natural K and any two short separators per terminal, the grid
  budget K is attainable iff a tree on the distinct side labels fits the
  scaled threshold. The paper uses the least such U. The multiplier is
  (2M)³. The right side uses permutations, so either child order is allowed.
* **Section 5 example** — `valid`, `sampleRoute`, `sampleOptimal`,
  `sampleBoundary`, `sampleScore`. Minimum length 5, optimality of the
  displayed expansion, rejection at 4, acceptance at 5 and scaled score
  4135553424720. The lower bound uses `diagonal` and `tall`, without a
  search cutoff.

## Construction and bounds

* [Continuous.lean](lean/Continuous.lean) proves `latticeEmbedded`.
  A step increases both coordinates weakly and costs their total increment.
  At a split, both arms start from the same point and their costs add.
  `normalizeEmbedded` pushes each split to the coordinate minima of
  its descendants without increasing length. The reverse direction embeds
  a lattice route. The abstract scale only needs addition, order, cancellation
  and an order-preserving and reflecting additive embedding of the naturals.
* [Mesh.lean](lean/Mesh.lean) proves `buildFan_valid`. Merge sort compares
  slopes by cross products. The two outer separators are on the axes,
  and `stitch` puts each interior sum on both adjacent tips. The resulting
  list is a permutation of the cell labels. Every sector has strictly
  positive determinant and the chain goes from the horizontal axis to
  the vertical axis. Coordinates are bounded by 2M² and heights by 2M.
* [Faces.lean](lean/Faces.lean) proves `faces` and `intersections`.
  Membership in a tetrahedron is expressed by weights on its two base
  rays and the common apex. The unused weight belongs to the origin.
  For either order of two distinct cells the chain gives a separating
  plane through the axis. If the two adjacent base rays are equal the
  intersection is precisely their triangle with that axis. Otherwise
  it is exactly the axis segment. These results hold for any scale
  obeying the stated laws, including the usual interpretation over reals.
* [Reduction.lean](lean/Reduction.lean) converts the shifted inequality to
  an integer threshold and bounds its absolute value by 80nM⁵, with
  M = (n+1)(2U+1)²+4. Thus the numeric bounds are explicit polynomials
  on a polynomial grid. The two-cell-per-terminal certificate tree has
  exactly 4n−1 nodes (`witnessSize`).
* [Verifier.lean](lean/Verifier.lean) proves `encodedReduction` for a
  concrete finite input. The instance contains 2n four-vertex lists with
  distinct integer labels and a signed budget. The Boolean verifier checks
  the leaf permutation, looks up each cell by label, computes coordinate
  maxima and sums volumes in a single traversal of the tree. This suffices
  because all lower corners on this family are the origin. It proves the
  equivalence to existence of an accepted tree, with the node count and
  coordinate and threshold bounds. It assumes an input in the constructed
  family and does not validate arbitrary tetrahedral meshes.

## What remains by hand

* Shi and Su, Theorem 2.8, supplies strong NP-completeness of rectilinear
  Steiner arborescence. The polynomial-grid restriction is discussed by
  Aichholzer, Mulzer and Pilz, Section 2. See the paper for references.
  Neither result is a Lean axiom.
* The real interpretation of `Scale` and the passage from geometric
  networks to `Embedded` by pruning, splitting at terminals and resolving
  multiway branches are informal. Segment unions with crossings or
  overlaps are handled by the paper. The kernel covers the lattice
  construction and finite branching descriptions.
* The angular and intersection results give a face-to-face description.
  The determinant criterion for affine independence, the identification
  of the base polygon and pyramid as a disk and ball, and the vertex
  corner argument remain by hand.
* Bit encodings, computation time, the general mesh validity algorithm,
  membership in NP, and the complexity-theoretic composition with the
  source hardness result are outside Lean. No claim is made here about
  additional objectives or the test suite.
