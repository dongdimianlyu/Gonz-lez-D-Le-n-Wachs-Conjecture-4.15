# González D’León–Wachs Conjecture 4.15

**Formalization in progress.** The manuscript proves the informal result. The unconditional declaration is the target in Challenge.lean. Solution.lean still needs its proof. This commit is unsuitable for Palomar registration.

Every finite simple graph can be numbered by Fin n. The edge table has symmetry and diagonal-false fields. The polynomial coefficients in the Challenge are computed directly from the definitions in sections 2–4 of arXiv:2608.08692v2. The list recursions enumerate subsets and set partitions by processing each numbered vertex exactly once. In elements, each connected block independently receives a weight from zero to its size minus one. In below, the blocks inside each upper block must cover it and their total weight must differ from its weight by less than their count, with nonnegative difference. mobius sums over strict refinements. Each refinement increases the block count, so n steps suffice. muCoeff sums the Möbius values on partitions with the minimum possible number of connected blocks at the specified total weight.

For the graph associahedron, hCoeff enumerates nested or disjoint nonadjacent proper tubes, excluding whole components. A tubing of size c indexes a face of dimension n-k-c. Expanding its contribution (t-1)^(n-k-c) gives exactly the binomial term in the code. This works componentwise including isolated vertices. The target uses signed integers for the difference, with separate support, nonnegativity, symmetry, and middle-increase clauses. These include a zero difference in every ambient degree.

The proof and attribution are in proof.pdf. The checked auxiliary lemmas govern the effects of deleting the maximum- and minimum-labeled vertices, transferring inequalities after averaging, and canceling the signed sum of independent attachment choices. Outstanding work includes deriving these hypotheses on actual forests and identifying their counts with the two coefficient definitions.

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
