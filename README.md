# González D’León–Wachs Conjecture 4.15

This repository contains a Lean 4 proof of Conjecture 4.15 of González
D’León and Wachs. For each finite simple graph with \(n\) vertices and
\(k\) connected components, the coefficients of the difference between
the sign-adjusted weighted bond Möbius polynomial and the graph
associahedron \(h\)-polynomial are nonnegative, symmetric about
\((n-k)/2\), and weakly increasing up to the middle. The statement
includes disconnected graphs, the empty graph, and zero polynomials.
[Conjecture 4.15 in arXiv:2608.08692v2](https://arxiv.org/html/2608.08692v2#S4.SS2)

## Statement and proof

The selected declaration is `GDW.conjecture415`. [Challenge.lean](Challenge.lean)
contains the complete statement and its coefficient definitions.
[Solution.lean](Solution.lean) proves the declaration using both
unconditional coefficient identities. Lean's `Fin n` numbers the
vertices and the graph structure requires symmetric adjacency and
a false diagonal.

In the weighted bond poset, each connected block has a weight from
zero to its size minus one. In a refinement, the lower blocks contained
in an upper block must cover it. Its weight must be the sum of their
weights plus an integer from zero to one less than their count.
The Möbius recursion sums over strict lower refinements, starting at
the partition into singletons. The coefficient selects maximal
elements of the specified total weight. Lean proves why the minimal
block count gives the connected components and why the recursion's
fuel suffices. The sign adjustment is \((-1)^{n-k}\).
[Weighted enumeration](WeightedEnumeration.lean)

For the graph associahedron, a face of dimension \(n-k-c\) is indexed by
a tubing of size \(c\). The Challenge sums the coefficients of
\((t-1)^{n-k-c}\) over those tubings. It enumerates proper connected
tubes, excludes whole components, and requires distinct tubes to be
nested or disjoint and nonadjacent. This is the graphical tubing
description of the face lattice. The formal proof starts with this
combinatorial polynomial. [Faces of generalized permutohedra, Section 8](https://arxiv.org/abs/math/0609184)

The weighted calculation uses weak parent forests. For each nonroot
vertex, its parent must have a graph neighbor in the vertex's
descendant set. The finite list of parent functions contains each
function exactly once. The descendant sets of roots give a canonical
weighted partition whose weights count descents. Marking one bottom
forest root in every upper block encodes the excess weight by the
mark's label rank. In a positive-rank interval, choose a nonsingleton
upper block and a graph neighbor of its mark. Attach or detach the
branch containing that neighbor. The branch and the marks survive
the move, which exchanges the attaching descent with the change
in the mark's rank and changes the sign. This cancels the closed
lower-interval sum and identifies the signed count by Möbius inversion.
[Marked intervals](MarkedIntervals.lean) · [Möbius forest identity](MobiusForests.lean)

For the \(h\)-polynomial, recursively refine each tubing by choosing
the largest uncovered vertex in each connected induced set. Its
child sets are the components after deleting that vertex. A child
tube omitted from the original tubing has a smaller root than its
parent. Conversely, an ordinary forest and a subset of its descending
edges determine the tubing by retaining every other child tube.
Lean proves that the refinement and retention correspond bijectively
and that the number of omitted edges is the face dimension. The
binomial sum over subsets yields the descent enumerator.
[Tubing realization](TubingRealization.lean) · [Tubing coefficient identity](TubingEnumeration.lean)

Ordinary forests form a subfamily of weak forests. Their difference
counts the remaining forests for every vertex order. Average over
all orders. On any fixed forest, deleting the largest or smallest
label gives recurrences shifted by the number of children or by the
number of parents, respectively. The parent count is at most one.
Induction proves symmetry and unimodality. Every forest in the
difference has \(n-k\) edges, so the coefficient inequalities have
a common center and survive averaging.
[Label-order induction](LabelOrders.lean) · [Averaging](Averaging.lean) ·
[Grady–Poznanović, Section 2](https://arxiv.org/abs/1908.11760)

## Provenance

The supplied research dossier proposed the weak-tree family and
the label-averaging strategy. Astra developed the marked-root
cancellation and a separate algebraic check in the included
[manuscript](proof.pdf). Codex implemented the Lean proof, including
the tubing refinement and both finite counting bijections, and ran
the verification checks. Nicolás Ávila announced related tree-descent
models. Priority for the full result remains unverified.
[2023 abstract](https://sites.google.com/view/minisimposioacc2023/inicio) ·
[2026 seminar abstract](https://fermat.math.luc.edu/taco_seminar/old/spring2026/index.html)

Human author and responsible maintainer for registry metadata is
Jiaren Lyu. The repository retains its [MIT license](LICENSE).

## Verification and preflight

With the pinned toolchain on Linux, place `bwrap` and the toolchain's
kernel binaries on `PATH` and run:

```sh
lake build
lake comparator --config comparator.json --paranoid
```

The local macOS Comparator run checked the selected declaration and
replayed it in NanoDa with the Linux sandbox disabled. The protected
Palomar preflight runs on Linux. After publishing the exact commit to
the default branch, open **Actions → Palomar mechanical preflight →
Run workflow**, select that branch and the applicable authorization
basis, and open the resulting mechanical report. Check that it records
the exact commit, `comparator.json`, and an accepted comparison and
independent replay before submitting that record to Palomar.

The auxiliary executable comparisons are independently repeatable.

```sh
lake exe gdw-check | python3 compare_rows.py
python3 verify_definitions.py
```
