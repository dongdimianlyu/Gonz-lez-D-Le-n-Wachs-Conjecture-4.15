# González D’León–Wachs Conjecture 4.15

**Formalization in progress.** The manuscript proves the informal result. The unconditional declaration is the target in Challenge.lean. Solution.lean still needs its proof. This commit is unsuitable for Palomar registration.

Every finite simple graph can be numbered by Fin n. The edge table has symmetry and diagonal-false fields. The polynomial coefficients in the Challenge are computed directly from the definitions in sections 2–4 of arXiv:2608.08692v2. The list recursions enumerate subsets and set partitions by processing each numbered vertex exactly once. In elements, each connected block independently receives a weight from zero to its size minus one. In below, the blocks inside each upper block must cover it and their total weight must differ from its weight by less than their count, with nonnegative difference. mobius sums over strict refinements. Each refinement increases the block count, so n steps suffice. muCoeff sums the Möbius values on partitions with the minimum possible number of connected blocks at the specified total weight.

For the graph associahedron, hCoeff enumerates nested or disjoint nonadjacent proper tubes, excluding whole components. A tubing of size c indexes a face of dimension n-k-c. Expanding its contribution (t-1)^(n-k-c) gives exactly the binomial term in the code. This works componentwise including isolated vertices. The target uses signed integers for the difference, with separate support, nonnegativity, symmetry, and middle-increase clauses. These include a zero difference in every ambient degree.

The proof and attribution are in proof.pdf. The checked auxiliary lemmas govern the effects of deleting the maximum- and minimum-labeled vertices, transferring inequalities after averaging, and canceling the signed sum of independent attachment choices. LabelOrders.lean enumerates orders largest label first and proves membership, uniqueness, reversal invariance, both extremal-label recurrences, and symmetric unimodality of the count over orders. ParentCounts.lean supplies the parent bound and edge count for a parent function. GraphForests.lean defines the weak and ordinary families and proves unconditional all-labelings unimodality for the extra forests, including the double counting identity. Support.lean establishes vanishing above n-k directly for both graph invariants.

The two outstanding graph enumerations appear as explicit hypotheses of GDW.from_both_enumerations. This auxiliary reduction is outside the Comparator selection. The selected Challenge still requires an unconditional declaration. WeightedInversion.lean proves uniqueness, fuel stability, and the one-block weight-window recurrence. For a positive-rank upper partition, the missing step is to identify its lower-interval sum with the marked-forest choices on its blocks. FaceSum.lean proves the binomial transformation over all subsets of descending edges. The missing step there is a dimension-preserving correspondence between tubings and pairs consisting of an ordinary forest and a subset of its descending edges.

## Local verification

Run in the repository root with elan and Python 3.10 or later.

```sh
lake build
lake env lean --run Check.lean | python3 compare_rows.py
python3 verify_definitions.py
```

The first command builds the auxiliary development and statement. Comparator must additionally find and verify the proof of GDW.conjecture415 in Solution.lean. The Challenge contains the usual statement hole. The workflow dispatches the pinned Palomar verifier on the selected public commit with comparator.json. Registration requires passing that check on a completed version.

## Verification record

The pinned Lean build checked the empty graph at every coefficient index. An export restricted to GDW.MarkedState.toggle_twice, GDW.MarkedState.toggle_ne, GDW.MarkedState.toggle_preserves_exponent, GDW.cancel_incident, GDW.vertex_deletion_step and GDW.of_labeling_sum passed the bundled NanoDa, lean4lean, con-ron, con-leche and Lean kernels. The reported axioms were Quot.sound and propext. This was a local export replay on macOS with Lake's Linux sandbox disabled. Comparing the main target failed at Solution export because GDW.conjecture415 is absent. The protected Linux preflight remains pending.

Lean and Python independently agreed on the difference coefficients of all 76 labeled graphs of orders zero through four. The Python checker separately passed all 1,100 labeled graphs through order five and all 156 six-vertex isomorphism classes.

A second targeted export passed the same independent kernels for GDW.from_both_enumerations, GDW.extra_count_by_order, GDW.allExtra_unimodal, GDW.of_dimension_bijection, GDW.one_top_recurrence and GDW.identify_mobius. The replay reported propext, Classical.choice and Quot.sound. The expanded executable checks compare each forest identity separately on all 76 graphs. Comparator again failed to export the unconditional declaration.

## Checked graph structure

PartitionEnumeration.lean verifies that listed bond partitions cover every
vertex exactly once, that each block lies in a unique component, and that
the minimum-block elements in the Möbius coefficient have precisely the
component blocks. ParentEnumeration.lean verifies that every parent
function occurs exactly once. InducedConnectivity.lean verifies the cut
criterion and the component decomposition of an arbitrary induced set.
TubingStructure.lean proves that a compatible family of proper tubes
leaves some vertex uncovered and that deleting any such root localizes
each tube inside a unique remaining component.

The remaining weighted-poset proof can work within each upper interval.
On each upper block, equip the lower blocks with weak trees. Their total
descent count gives their total weight. The upper weight minus this
total fixes the rank, starting from zero, of the marked root among the
lower roots of that upper block. Whenever an upper block has more than
one vertex, the neighbor toggle there pairs the forests in the interval,
preserving the upper weight and reversing the sign. The remaining
formalization must implement this bijection and its finite sum,
including the case where the lower forest has one tree on an upper
block.

For the tubing correspondence, refine each connected ambient set by
taking its largest uncovered vertex in the given label order.
Recursively split at that vertex into induced components, restricting
the proper tubes in each component. Retain the tree edges whose child
sets are original tubes. If a child edge is omitted, the child's root
was also available when its parent was chosen, so that edge descends.
Conversely, removing any subset of a search tree's descending edges
from the list of child tubes produces a tubing. Along the omitted edges
the root is larger than every other vertex in its contracted block, so
the largest-uncovered-vertex procedure reconstructs the search tree.
The remaining formalization must implement the mutually inverse
constructions and show that the number of omitted edges is the face
dimension.
