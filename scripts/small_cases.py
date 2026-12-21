"""Small exact searches. No result in this file is an input to a Lean proof."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod


def rank(rows, prime):
    """Elimination over a prime field, on a copy of the nonzero rows."""
    basis = {}
    for row in rows:
        x = [z % prime for z in row]
        for j in range(len(x)):
            v = x[j]
            if v == 0:
                continue
            if j not in basis:
                inv = pow(v, -1, prime)
                basis[j] = [z * inv % prime for z in x]
                break
            x = [(a - v * b) % prime for a, b in zip(x, basis[j])]
    return len(basis)


def shared_cases():
    count = 0
    for n in range(1, 5):
        full = (1 << n) - 1
        for k in range(3):
            for supports in combinations_with_replacement(range(1, full + 1), k):
                dims = (2, 3)[:k]
                for cut in range(full + 1):
                    # Construct raw tensor entries, omitting identically zero rows/columns.
                    entries = []
                    for a in product(*(range(d) for d in dims)):
                        local = [tuple(x for s, x in zip(supports, a) if s >> v & 1)
                                 for v in range(n)]
                        entries.append(tuple(tuple(t for v, t in enumerate(local) if side >> v & 1)
                                             for side in (cut, full ^ cut)))
                    rows, cols = (sorted({pair[i] for pair in entries}) for i in range(2))
                    mat = [[entries.count((r, c)) for c in cols] for r in rows]
                    want = prod(d for d, s in zip(dims, supports) if s & cut and s & ~cut)
                    for p in (2, 3):
                        assert rank(mat, p) == want
                        count += 1
    return count


def graph_cases():
    counts = []
    for n in range(2, 5):
        edges = list(combinations(range(n), 2))
        conn = bad = 0
        for mask in range(1 << len(edges)):
            d = [[0 if a == b else n for b in range(n)] for a in range(n)]
            for i, (u, v) in enumerate(edges):
                if mask >> i & 1:
                    d[u][v] = d[v][u] = 1
            for k, a, b in product(range(n), repeat=3):
                d[a][b] = min(d[a][b], d[a][k] + d[k][b])
            if max(d[0]) == n:
                continue
            conn += 1
            bad += any(d[a][c]**2 + d[b][e]**2 >
                       d[a][b]**2 + d[b][c]**2 + d[c][e]**2 + d[e][a]**2
                       for a, b, c, e in product(range(n), repeat=4))
        counts.append((n, conn, bad))
    return counts


def four_point_cases():
    """Recover every four-point pseudometric in a small box from seven cuts."""
    pairs = list(combinations(range(4), 2))
    shores = (1, 2, 4, 8, 3, 5, 9)
    count = degenerate = 0
    for values in product(range(5), repeat=6):
        d = [[0] * 4 for _ in range(4)]
        for (i, j), value in zip(pairs, values):
            d[i][j] = d[j][i] = value
        if any(d[i][j] > d[i][k] + d[k][j] for i, j in pairs for k in range(4)):
            continue
        count += 1
        degenerate += 0 in values
        opposite = [d[0][1] + d[2][3], d[0][2] + d[1][3], d[0][3] + d[1][2]]
        m = max(opposite)
        twice = [sum(row) - m for row in d] + [m - x for x in opposite]
        assert min(twice) >= 0
        for i, j in pairs:
            assert 2*d[i][j] == sum(w for s, w in zip(shores, twice) if (s >> i ^ s >> j) & 1)
    return count, degenerate


K23_LINKS = list(product(range(2), range(2, 5)))
K23_LABELS = [3, 12, 24, 20]  # ab, uv, vw, wu


def cut_examples():
    # (links, binary terminal sets, primal rates, dual cut weights)
    cases = [
        ([(0, 1), (1, 2), (2, 0)], [7], [Fraction(1, 2)] * 3,
         {1: Fraction(1, 2), 2: Fraction(1, 2), 4: Fraction(1, 2)}),
        ([(0, 1), (1, 2), (2, 3), (3, 0)], [5, 10], [1] * 4, {3: 1, 6: 1}),
        (K23_LINKS, K23_LABELS, [1] * 6, {4: 1, 8: 1, 16: 1}),
    ]
    for links, labels, x, y in cases:
        n = 1 + max(max(e) for e in links)
        for cut in range(1, 2**n - 1):
            crosses = [i for i, (a, b) in enumerate(links) if (cut >> a ^ cut >> b) & 1]
            d = sum(bool(cut & s and ~cut & s) for s in labels)
            assert sum(x[i] for i in crosses) >= d
        for a, b in links:
            assert sum(w for c, w in y.items() if (c >> a ^ c >> b) & 1) <= 1
        dual = sum(w * sum(bool(c & s and ~c & s) for s in labels) for c, w in y.items())
        assert dual == sum(x)
        yield str(dual)


def k23_cases():
    slack = Counter()
    for cut in range(1, 31):
        r = sum((cut >> i) & 1 for i in range(2))
        s = sum((cut >> i) & 1 for i in range(2, 5))
        capacity = sum((cut >> i ^ cut >> j) & 1 for i, j in K23_LINKS)
        demand = sum(bool(cut & p and ~cut & p) for p in K23_LABELS)
        assert capacity - demand == (r - s) * (r - s + 1)
        slack[capacity - demand] += 1
    assert slack == {0: 18, 2: 10, 6: 2}

    # Coordinates multiplied by 2√31, with the last coordinate in units of √3.
    points = [(-4, 0, 0), (4, 0, 0), (0, 0, 6), (0, 9, -3), (0, -9, -3)]
    def squared(i, j):
        return sum(c*(x-y)**2 for c, x, y in zip((1, 1, 3), points[i], points[j]))
    assert all(squared(i, j) == 4*31 for i, j in K23_LINKS)
    assert [squared(i, j) for i, j in [(0, 1), (2, 3), (3, 4), (4, 2)]] == [8**2] + [18**2]*3
    assert 8 + 3*18 == 2*31
    return dict(sorted(slack.items()))


def k23_divisible_cuts():
    """One copy below the spectral bound. Test the necessary cut conditions only."""
    # Product <= 80. Each of u,v,w needs a pair product >= 4, hence <= 5.
    pairs = [(x, y) for x, y in product(range(1, 6), repeat=2) if 4 <= x*y <= 5]
    candidates = []
    for columns in product(pairs, repeat=3):
        a, b = zip(*columns)
        if prod(a) * prod(b) <= 80:
            candidates.append(a + b)
    count = len(candidates)
    for cut in range(1, 31):
        demand = sum(bool(cut & s and ~cut & s) for s in K23_LABELS)
        edges = [e for e, (i, j) in enumerate(K23_LINKS) if (cut >> i ^ cut >> j) & 1]
        candidates = [d for d in candidates if prod(d[e] for e in edges) >= 2**demand]
    assert count == 81 and candidates == [(2,)*6]
    return count, candidates


def dyadic_search(b, q):
    """Minimum relative squared error for rank ≤ 1 in a finite 2×2 numerator box."""
    t = 2**b
    mod = 2**(q+b)
    box = range(-mod, mod + 1)
    def error(a):
        return min(a % mod, (-a) % mod)**2
    # Solve a*d = x*y before evaluating the error. Each entry of A is optimized separately.
    best = 2*t*t
    for a, x, y in product(box, repeat=3):
        if a and x*y % a == 0:
            candidates = (x*y // a,)
        elif a == 0 and x*y == 0:
            candidates = box
        else:
            continue
        for d in candidates:
            if d in box:
                best = min(best, error(t-a) + error(x) + error(y) + error(t-d))
    return Fraction(best, 2*t*t)


def index_check():
    words = list(product(range(2), repeat=3))
    matrix = [[int(x[i] == y) for i, y in product(range(3), range(2))] for x in words]
    assert all(rank(matrix, p) == 4 for p in (2, 3, 5))
    fooling = [(tuple(b if i <= j else 1 - b for j in range(3)), i)
               for i, b in product(range(3), range(2))]
    assert all(x[j] != y[j] or y[i] != x[i] for (x, i), (y, j) in combinations(fooling, 2))
    return len(fooling)


if __name__ == "__main__":
    print("Rank checks including empty families and trivial cuts", shared_cases())
    print("Vertices, connected labelled graphs, violating graphs", graph_cases())
    print("Four-point pseudometrics, including degenerate", four_point_cases())
    print("Exact matching primal and dual values", list(cut_examples()))
    print("K2,3 proper cut slack counts", k23_cases())
    print("K2,3 divisibility candidates before and after all cuts", k23_divisible_cuts())
    print("2x2 minimum relative error squared in the box",
          [(b, q, str(dyadic_search(b, q))) for q in range(1, 4) for b in (0, q)])
    print("Index fooling set size", index_check())
