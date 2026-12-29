"""Small independent checks of the susceptibility expansion in Section 2.
Uses the actual odd and even high-temperature sums with one bit per edge.
Python 3.10+, standard library. Run with assertions enabled.
"""
from itertools import combinations
assert __debug__


def cycle(n):
    return [(v, (v + 1) % n) for v in range(n)]


def check(name, n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        assert x != y and x not in adj[y]
        adj[x].add(y)
        adj[y].add(x)
    b = len(adj[0])
    assert all(len(a) == b for a in adj)
    # count nonbacktracking walks from the root, retaining the previous site
    frontier = [(-1, 0)]
    for g in range(1, n + 1):
        frontier = [(u, v) for p, u in frontier for v in adj[u] if v != p]
        closed = sum(v == 0 for u, v in frontier)
        if closed:
            break
    assert closed
    # In all graphs tested the automorphism group is transitive, so g is the girth.
    even = [0] * (g + 1)
    odd = [0] * (g + 1)
    for k in range(g + 1):
        for chosen in combinations(edges, k):
            out = 0
            for x, y in chosen:
                out ^= (1 << x) ^ (1 << y)
            if out == 0:
                even[k] += 1
            if (out ^ 1).bit_count() == 1:
                odd[k] += 1
    assert even[0] == odd[0] == 1
    chi = [1]
    for k in range(1, g + 1):
        chi.append(odd[k] - sum(even[i] * chi[k - i] for i in range(1, k + 1)))
        assert b * (b - 1) ** (k - 1) - chi[k] == (closed if k == g else 0)
    print(f"{name}   b={b}   g={g}   oriented returns={closed}   coefficients={chi}")


for n in (3, 5, 6, 9):
    check(f"cycle {n}", n, cycle(n))
check("K4", 4, list(combinations(range(4), 2)))
check("K3,3", 6, [(x, y) for x in range(3) for y in range(3, 6)])
check("cube", 8, [(x, x | y) for x in range(8) for y in (1, 2, 4) if not x & y])
check("Petersen", 10, cycle(5) + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
      + [(i, i + 5) for i in range(5)])
print("All eight checks passed.")
