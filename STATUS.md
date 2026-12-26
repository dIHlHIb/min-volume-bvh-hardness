# Lean coverage of Theorem 1

**Main theorem: NOT proved.** Strong NP-completeness is not proved in Lean. `Fan.integerReduction` proves the finite objective reduction for separators that satisfy only coordinate bounds; that such separators form a valid tetrahedral mesh, the passage from embedded networks to the lattice, polynomial encoding and source hardness are not covered.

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

## PROVED in part

* **Theorem 1** — `integerReduction` proves both directions of the finite
  objective reduction. `short` constrains separator coordinates only.
  Arbitrary short choices need not make a valid mesh. The paper's
  separators satisfy this bound, with the endpoint rays on the axes.

## NOT covered

* The passage from arbitrary real embedded networks to the lattice,
  existence of sorted fan data as a mesh, intersection and topology claims,
  polynomial encoding and verification, source hardness and NP-completeness.
* Surface area, expected query cost, tie counts and the exhaustive suite.
