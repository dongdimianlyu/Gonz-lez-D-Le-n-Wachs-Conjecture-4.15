"""Compare the weighted poset, tubings, and rooted forests on all graphs up to order five.

Run with Python 3.10+. The default check uses only the standard library.
With NetworkX installed, --atlas-six also checks all graphs of order six up to isomorphism.
"""

from functools import cache
from itertools import combinations, product
from math import comb
from argparse import ArgumentParser


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def partitions(mask):
    if not mask:
        yield ()
        return
    bit = mask & -mask
    for partition in partitions(mask ^ bit):
        yield (bit,) + partition
        for i, block in enumerate(partition):
            yield partition[:i] + (block | bit,) + partition[i + 1:]


def refines(lower, upper):
    for block, weight in upper:
        parts = [(part, w) for part, w in lower if part & block == part]
        if sum(part for part, _ in parts) != block:
            return False
        if not 0 <= weight - sum(w for _, w in parts) < len(parts):
            return False
    return True


@cache
def universal_poset(n):
    elements = []
    for blocks in sorted(partitions((1 << n) - 1), key=len, reverse=True):
        for weights in product(*(range(block.bit_count()) for block in blocks)):
            elements.append(tuple(zip(blocks, weights)))
    lower_indices = [
        [j for j, lower in enumerate(elements[:i])
         if len(lower) > len(upper) and refines(lower, upper)]
        for i, upper in enumerate(elements)
    ]
    return elements, lower_indices


def mobius_polynomial(n, components, connected):
    elements, lower_indices = universal_poset(n)
    values = [0] * len(elements)
    degree = n - len(components)
    coefficients = [0] * (degree + 1)
    for i, element in enumerate(elements):
        if all(block in connected for block, _ in element):
            values[i] = 1 if i == 0 else -sum(values[j] for j in lower_indices[i])
            if len(element) == len(components):
                coefficients[sum(w for _, w in element)] += (-1) ** degree * values[i]
    return coefficients


def tubing_polynomial(n, components, connected):
    degree = n - len(components)
    tubes = sorted(connected.difference(components))
    faces = [0] * (degree + 1)

    def compatible(a, b):
        return a & b in (a, b) or (a & b == 0 and (a | b) not in connected)

    def visit(candidates, codimension):
        faces[degree - codimension] += 1
        for i, tube in enumerate(candidates):
            visit([b for b in candidates[i + 1:] if compatible(tube, b)], codimension + 1)

    visit(tubes, 0)
    return [sum(faces[i] * comb(i, j) * (-1) ** (i - j) for i in range(j, degree + 1))
            for j in range(degree + 1)]


@cache
def rooted_trees(block):
    """Brute-force parent functions, recording branches and pairs of sibling branches."""
    nodes = tuple(vertices(block))
    trees = []
    for parents in product(nodes, repeat=len(nodes)):
        parent = dict(zip(nodes, parents))
        roots = [v for v in nodes if parent[v] == v]
        if len(roots) != 1:
            continue
        root, = roots
        descendants = dict.fromkeys(nodes, 0)
        for v in nodes:
            u = v
            while not descendants[u] & (1 << v):
                descendants[u] |= 1 << v
                if u == root:
                    break
                u = parent[u]
        if descendants[root] != block:
            continue
        branches = [(parent[v], descendants[v]) for v in nodes if v != root]
        siblings = [(a, b) for (p, a), (q, b) in combinations(branches, 2) if p == q]
        trees.append((sum(parent[v] > v for v in nodes), branches, siblings))
    return trees


def tree_polynomials(components, adjacent):
    enumerators = [[1], [1]]
    for block in components:
        weak = [0] * block.bit_count()
        ordinary = weak.copy()
        for descents, branches, siblings in rooted_trees(block):
            if all(adjacent[p] & b for p, b in branches):
                weak[descents] += 1
                if all(all(adjacent[u] & b == 0 for u in vertices(a)) for a, b in siblings):
                    ordinary[descents] += 1
        for which, factor in enumerate((weak, ordinary)):
            current = enumerators[which]
            result = [0] * (len(current) + len(factor) - 1)
            for i, x in enumerate(current):
                for j, y in enumerate(factor):
                    result[i + j] += x * y
            enumerators[which] = result
    return enumerators


def check(n, edges):
    adjacent = [0] * n
    for u, v in edges:
        adjacent[u] |= 1 << v
        adjacent[v] |= 1 << u
    connected = set()
    for block in range(1, 1 << n):
        seen = block & -block
        frontier = seen
        while frontier:
            bit = frontier & -frontier
            new = adjacent[bit.bit_length() - 1] & block & ~seen
            frontier = (frontier ^ bit) | new
            seen |= new
        if seen == block:
            connected.add(block)
    components = {b for b in connected if not any(b != c and b & c == b for c in connected)}
    mobius = mobius_polynomial(n, components, connected)
    faces = tubing_polynomial(n, components, connected)
    weak, ordinary = tree_polynomials(components, adjacent)
    difference = [a - b for a, b in zip(mobius, faces)]
    first_half = difference[:(len(difference) + 1) // 2]
    if (mobius != weak or faces != ordinary or min(difference) < 0
            or difference != difference[::-1] or first_half != sorted(first_half)):
        raise AssertionError((n, edges, mobius, weak, faces, ordinary, difference))
    return difference


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-six", action="store_true")
    options = parser.parse_args()
    for order in range(6):
        possible = list(combinations(range(order), 2))
        count = 1 << len(possible)
        for mask in range(count):
            check(order, [possible[i] for i in vertices(mask)])
        print(f"Order {order}: {count} labeled graphs passed.")
    cycle = [(0, 1), (1, 2), (2, 3), (3, 0)]
    print("C4 difference:", check(4, cycle))
    if options.atlas_six:
        from networkx import graph_atlas_g

        graphs = [graph for graph in graph_atlas_g() if len(graph) == 6]
        for graph in graphs:
            check(6, list(graph.edges))
        print(f"Order 6: {len(graphs)} unlabeled graphs passed.")
