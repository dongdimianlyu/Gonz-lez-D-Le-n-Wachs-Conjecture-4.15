"""Compare Check.lean output on stdin to the independent Python enumerators."""
import ast
import sys
from verify_definitions import check

rows = {}
for line in sys.stdin:
    n, mask, coeffs = line.split(maxsplit=2)
    n, mask = int(n), int(mask)
    edges = [(a, b) for b in range(n) for a in range(b)
             if mask & (1 << (b * (b - 1) // 2 + a))]
    expected = check(n, edges)
    assert ast.literal_eval(coeffs) == expected + [0] * (n + 2 - len(expected))
    assert (n, mask) not in rows
    rows[n, mask] = True
assert set(rows) == {(n, m) for n in range(5) for m in range(2 ** (n*(n-1)//2))}
print(f"{len(rows)} Lean/Python comparisons passed.")
