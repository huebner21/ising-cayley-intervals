#!/usr/bin/env python3
"""Exact finite checks for the Cayley–Ising manuscript, equations (5)–(7).

Run with Python 3.9 or later. Uses only the standard library.
These checks concern finite examples and do not prove the uniform estimates.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


T = Fraction(1, 5)
BASE_EDGES = list(combinations(range(4), 2))


def spin_correlations(n, edges):
    """The weights 3 and 2 have ratio exp(2K) = 3/2 at t = 1/5."""
    total = 0
    values = [[0] * n for _ in range(n)]
    for spins in product((1, -1), repeat=n):
        equal = sum(spins[i] == spins[j] for i, j in edges)
        weight = 3 ** equal * 2 ** (len(edges) - equal)
        total += weight
        for i in range(n):
            for j in range(n):
                values[i][j] += weight * spins[i] * spins[j]
    return [[Fraction(entry, total) for entry in row] for row in values]


def recursive_susceptibility(n, edges):
    """Use rational odds R = exp(2H) and D = dH/dh in the deletion recursion."""
    neighbours = [[] for _ in range(n)]
    for x, y in edges:
        neighbours[x].append(y)
        neighbours[y].append(x)

    def visit(vertex, deleted, shifts):
        odds = Fraction(3, 2) ** shifts[vertex]
        derivative = 1
        children = [w for w in neighbours[vertex] if w not in deleted]
        for k, child in enumerate(children):
            new_shifts = shifts.copy()
            for other in children[:k]:
                new_shifts[other] += 1
            for other in children[k + 1:]:
                new_shifts[other] -= 1
            m, d = visit(child, deleted + (vertex,), new_shifts)
            odds *= (1 + T * m) / (1 - T * m)
            derivative += T * (1 - m * m) / (1 - (T * m) ** 2) * d
        return (odds - 1) / (odds + 1), derivative

    values = [visit(i, (), [0] * n) for i in range(n)]
    assert all(m == 0 for m, _ in values)
    return [d for _, d in values]


def check_covers():
    base = spin_correlations(4, BASE_EDGES)
    counts = Counter()
    for twist in product((0, 1), repeat=6):
        counts["covers"] += 1
        edge_bit = dict(zip(BASE_EDGES, twist))
        edges = [(2 * i + sheet, 2 * j + (sheet ^ edge_bit[i, j]))
                 for i, j in BASE_EDGES for sheet in (0, 1)]
        corr = spin_correlations(8, edges)
        direct = list(map(sum, corr))
        assert recursive_susceptibility(8, edges) == direct
        counts["root derivatives"] += 8
        for i in range(8):
            x = i // 2
            for j in range(4):
                diff = corr[i][2 * j] + corr[i][2 * j + 1] - base[x][j]
                assert diff >= 0
                counts["fibre comparisons"] += 1
                counts["strict" if diff > 0 else "equal"] += 1
            for triangle in combinations(range(4), 3):
                if x not in triangle:
                    continue
                if sum(edge_bit[e] for e in combinations(triangle, 2)) % 2:
                    # Each odd-twist triangle lifts to the other sheet.
                    assert direct[i] - sum(base[x]) >= T ** 3
                    counts["twisted triangle witnesses"] += 1
    assert (counts["covers"], counts["root derivatives"], counts["fibre comparisons"],
            counts["strict"], counts["equal"]) == (64, 512, 2048, 1792, 256)
    print("K4 double covers at t = 1/5")
    for label, count in counts.items():
        print(f"  {label}: {count}")


MOVES = (1, 2, 3, 4)
DISPLACEMENTS = ((1,), (1, 2))
MAX_LENGTH = 14


def step(position, move):
    """Right multiplication in the free product of four involutions."""
    if position and position[-1] == move:
        return position[:-1]
    return position + (move,)


@lru_cache(None)
def moved(position, displacement):
    for move in displacement:
        position = step(position, move)
    return position


def trivial_before(lamps, displacement):
    """Cancel equal lamps past commuting letters.

    After the change every pair commutes. Before it a lamp at x fails to
    commute only with the lamps at xw and xw^(-1).
    """
    normal = []
    for a in lamps:
        forbidden = (moved(a, displacement), moved(a, displacement[::-1]))
        for i in range(len(normal) - 1, -1, -1):
            if a == normal[i]:
                normal.pop(i)
                break
            if normal[i] in forbidden:
                normal.append(a)
                break
        else:
            normal.append(a)
    return not normal


@lru_cache(None)
def radial_count(distance, length):
    """Coefficient of z^length in G_distance via the radial recurrence."""
    if length < 0 or distance > length:
        return 0
    if length == 0:
        return int(distance == 0)
    if distance == 0:
        neighbours = 4 * radial_count(1, length - 1)
    else:
        neighbours = (radial_count(distance - 1, length - 1)
                      + 3 * radial_count(distance + 1, length - 1))
    return (neighbours + radial_count(distance, length - 1)
            - 4 * radial_count(distance, length - 2)
            - int(length == 2 and distance == 0))


@lru_cache(None)
def convolution(distance, length, factors):
    if factors == 1:
        return radial_count(distance, length)
    return sum(radial_count(distance, i)
               * convolution(distance, length - i, factors - 1)
               for i in range(length + 1))


def check_words():
    new = Counter()
    closures = Counter()

    def enumerate_words(length, last, position, lamps, parity):
        # A return needs at least this many moves and outstanding toggles.
        if length + len(position) + len(parity) > MAX_LENGTH:
            return
        if not parity and not position and last != 0:
            # First label is fixed to a toggle. Double-count distinguished
            # toggle positions and rotations to recover all labelled words,
            # including periodic words. No four-visit criterion is used.
            weight = Fraction(length, len(lamps))
            closures[length] += weight
            for w in DISPLACEMENTS:
                if not trivial_before(lamps, w):
                    new[w, length] += weight
        if length == MAX_LENGTH:
            return
        if last != 0:
            enumerate_words(length + 1, 0, position, lamps + (position,), parity ^ {position})
        for move in MOVES:
            if move != last:
                enumerate_words(length + 1, move, step(position, move), lamps, parity)

    # Every newly closing word contains a toggle. Label 0 denotes the toggle.
    enumerate_words(1, 0, (), ((),), {()})
    assert closures == {8: 8, 12: 36, 14: 336}
    assert new == {((1,), 8): 2, ((1,), 14): 126,
                   ((1, 2), 12): 6, ((1, 2), 14): 42}
    print(f"Cyclically reduced words through length {MAX_LENGTH}")
    print("  All commuting closures with a toggle:", {k: int(v) for k, v in sorted(closures.items())})
    print("  displacement   length   newly closed   upper bound (7)")
    for w in DISPLACEMENTS:
        for length in range(1, MAX_LENGTH + 1):
            cap = 2 * length * convolution(len(w), length - 4, 4)
            count = new[w, length]
            assert count <= cap
            assert not count or length >= 4 * len(w) + 4
            if count:
                print(f"  {str(w):<14} {length:>6} {int(count):>14} {cap:>17}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_covers()
    check_words()
    print("All checks passed.")
