#!/usr/bin/env python3
"""Exact integer and rational verification for NATG Paper 01 Deep Revision R1.

All checks use pure Python arbitrary-precision integers and fractions.Fraction.
No floating-point arithmetic or tolerances are used in any verification logic.
No output from this script is injected into any Lean 4 proof; it serves solely
as an independent finite cross-check.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


# CE8: Five-point integer metric passing squared-quadrilateral Q on all 625
# ordered 4-tuples, yet violating 3T <= sqrt(10) W (and Berg-Nikolaev cosq <= 1).
# Vertices: 0 = a, 1 = b, 2 = u, 3 = v, 4 = w.
CE8_NAMES = ("a", "b", "u", "v", "w")
CE8_DIST = (
    (0, 12, 19, 19, 19),
    (12, 0, 17, 17, 17),
    (19, 17, 0, 34, 34),
    (19, 17, 34, 0, 34),
    (19, 17, 34, 34, 0),
)

# CE19 (C4+): Leaf-augmented 4-cycle (4-cycle 0-1-2-3-0 plus pendant edge 0-4).
# Lies in the cut cone CUT_5: d = delta_{1,2} + delta_{2,3} + delta_{4}.
# Satisfies T <= W (hence 9T^2 <= 10W^2) on all 3125 ordered 5-tuples,
# yet violates squared-quadrilateral Q on 16 ordered 4-tuples.
CE19_NAMES = ("0", "1", "2", "3", "4")
CE19_DIST = (
    (0, 1, 2, 1, 1),
    (1, 0, 1, 2, 2),
    (2, 1, 0, 1, 3),
    (1, 2, 1, 0, 2),
    (1, 2, 3, 2, 0),
)
CE19_EDGES = ((0, 1), (1, 2), (2, 3), (3, 0), (0, 4))
CE19_CUTS = (frozenset({1, 2}), frozenset({2, 3}), frozenset({4}))

# H2 auxiliary exact integer metric: passes ALL 625 unweighted Q AND ALL 625
# Berg-Nikolaev cosq <= 1 inequalities, yet strictly violates 9T^2 <= 10W^2.
# (Demonstrates that on non-geodesic finite 5-point spaces, even cosq <= 1
# does not imply 3T <= sqrt(10) W, whereas parameterized CAT(0)_4 does.)
BN_PASS_F_FAIL_NAMES = ("a", "b", "u", "v", "w")
BN_PASS_F_FAIL_DIST = (
    (0, 2000, 2962, 3362, 3162),
    (2000, 0, 3362, 2962, 3162),
    (2962, 3362, 0, 6012, 6002),
    (3362, 2962, 6012, 0, 6002),
    (3162, 3162, 6002, 6002, 0),
)


def verify_metric_axioms(dist):
    """Exhaustively verify metric axioms on all n^2 pairs and n^3 ordered triples."""
    n = len(dist)
    for i in range(n):
        assert len(dist[i]) == n
        assert dist[i][i] == 0, f"Nonzero diagonal at {i}"
        for j in range(n):
            assert isinstance(dist[i][j], int)
            assert dist[i][j] == dist[j][i], f"Asymmetry at ({i},{j})"
            if i != j:
                assert dist[i][j] > 0, f"Non-positive off-diagonal at ({i},{j})"
    tri_violations = 0
    tri_tight_distinct = 0
    for i, j, k in product(range(n), repeat=3):
        if dist[i][k] > dist[i][j] + dist[j][k]:
            tri_violations += 1
        elif i != j and j != k and i != k and dist[i][k] == dist[i][j] + dist[j][k]:
            tri_tight_distinct += 1
    assert tri_violations == 0, f"Found {tri_violations} triangle violations"
    return {
        "n": n,
        "triples_checked": n**3,
        "triangle_violations": tri_violations,
        "distinct_tight_triples": tri_tight_distinct,
    }


def verify_four_point_conditions(dist):
    """Exhaustively check unweighted squared-quadrilateral Q and Berg-Nikolaev cosq <= 1
    over all n^4 ordered 4-tuples (i, j, k, l).
    """
    n = len(dist)
    q_violations = []
    q_distinct_tight = []
    bn_violations = []
    bn_max_cosq = None
    bn_max_witness = None

    for i, j, k, l in product(range(n), repeat=4):
        # Unweighted squared-quadrilateral (roundness-2) Q:
        # d(i,k)^2 + d(j,l)^2 <= d(i,j)^2 + d(j,k)^2 + d(k,l)^2 + d(l,i)^2
        q_lhs = dist[i][k] ** 2 + dist[j][l] ** 2
        q_rhs = dist[i][j] ** 2 + dist[j][k] ** 2 + dist[k][l] ** 2 + dist[l][i] ** 2
        if q_lhs > q_rhs:
            q_violations.append(((i, j, k, l), q_lhs, q_rhs))
        elif len({i, j, k, l}) == 4 and q_lhs == q_rhs:
            q_distinct_tight.append(((i, j, k, l), q_lhs, q_rhs))

        # Berg-Nikolaev quadrilateral cosine condition (cosq <= 1):
        # d(i,l)^2 + d(j,k)^2 - d(i,k)^2 - d(j,l)^2 <= 2 * d(i,j) * d(k,l)
        bn_num = dist[i][l] ** 2 + dist[j][k] ** 2 - dist[i][k] ** 2 - dist[j][l] ** 2
        bn_den = 2 * dist[i][j] * dist[k][l]
        if bn_num > bn_den:
            bn_violations.append(((i, j, k, l), bn_num, bn_den))
        if bn_den > 0:
            cosq = Fraction(bn_num, bn_den)
            if bn_max_cosq is None or cosq > bn_max_cosq:
                bn_max_cosq = cosq
                bn_max_witness = ((i, j, k, l), bn_num, bn_den)

    return {
        "quadruples_checked": n**4,
        "q_violations": q_violations,
        "q_distinct_tight_count": len(q_distinct_tight),
        "bn_violations": bn_violations,
        "bn_max_cosq": bn_max_cosq,
        "bn_max_witness": bn_max_witness,
    }


def verify_five_point_conditions(dist):
    """Exhaustively check T <= W and 9*T^2 <= 10*W^2 over all n^5 ordered 5-tuples
    (a, b, u, v, w), including repetitions, handling W == 0 explicitly without division.
    """
    n = len(dist)
    f_violations = []
    tw_violations = []
    w0_tuples = []
    w0_t_nonzero = 0

    max_ratio = None
    max_tuples = []
    max_distinct_ratio = None
    max_distinct_tuples = []

    for a, b, u, v, w in product(range(n), repeat=5):
        T = dist[a][b] + dist[u][v] + dist[v][w] + dist[w][u]
        W = (
            dist[a][u]
            + dist[a][v]
            + dist[a][w]
            + dist[b][u]
            + dist[b][v]
            + dist[b][w]
        )
        assert T >= 0 and W >= 0
        if 9 * T * T > 10 * W * W:
            f_violations.append(((a, b, u, v, w), T, W, 9 * T * T, 10 * W * W))
        if T > W:
            tw_violations.append(((a, b, u, v, w), T, W))
        if W == 0:
            w0_tuples.append((a, b, u, v, w))
            if T != 0:
                w0_t_nonzero += 1
        else:
            ratio = Fraction(T, W)
            if max_ratio is None or ratio > max_ratio:
                max_ratio = ratio
                max_tuples = [((a, b, u, v, w), T, W)]
            elif ratio == max_ratio:
                max_tuples.append(((a, b, u, v, w), T, W))

            if len({a, b, u, v, w}) == 5:
                if max_distinct_ratio is None or ratio > max_distinct_ratio:
                    max_distinct_ratio = ratio
                    max_distinct_tuples = [((a, b, u, v, w), T, W)]
                elif ratio == max_distinct_ratio:
                    max_distinct_tuples.append(((a, b, u, v, w), T, W))

    assert w0_t_nonzero == 0, "Found W == 0 with T != 0"
    assert len(w0_tuples) == n, "In a true metric, W == 0 iff a=b=u=v=w"

    return {
        "quintuples_checked": n**5,
        "f_violations": f_violations,
        "tw_violations": tw_violations,
        "w0_count": len(w0_tuples),
        "w0_t_nonzero": w0_t_nonzero,
        "max_ratio": max_ratio,
        "max_tuples": max_tuples,
        "max_distinct_ratio": max_distinct_ratio,
        "max_distinct_tuples": max_distinct_tuples,
    }


def verify_ce19_structure():
    """Verify CE19 equals shortest-path metric of C4+ and cut sum delta_{1,2}+delta_{2,3}+delta_{4}."""
    n = 5
    # 1. Shortest-path metric via exact integer Floyd-Warshall
    INF = 10**9
    sp = [[0 if i == j else INF for j in range(n)] for i in range(n)]
    for u, v in CE19_EDGES:
        sp[u][v] = sp[v][u] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if sp[i][j] > sp[i][k] + sp[k][j]:
                    sp[i][j] = sp[i][k] + sp[k][j]
    assert tuple(tuple(row) for row in sp) == CE19_DIST, "CE19 != shortest-path metric of C4+"

    # 2. Cut decomposition d = delta_{1,2} + delta_{2,3} + delta_{4}
    for i in range(n):
        for j in range(n):
            cut_sum = sum(1 for S in CE19_CUTS if (i in S) != (j in S))
            assert cut_sum == CE19_DIST[i][j], f"Cut decomposition mismatch at ({i},{j})"
    return True


def verify_cut_cone_identity():
    """Verify W(delta_S) - T(delta_S) == (r - s)*(r - s + 1) >= 0 across all
    2^5 = 32 subsets S of {0,1,2,3,4} and all 5^5 = 3125 ordered 5-tuples
    (100,000 cases, including all repetitions).
    """
    slack_counts = Counter()
    total = 0
    for mask in range(32):
        in_S = [(mask >> v) & 1 for v in range(5)]
        for a, b, u, v, w in product(range(5), repeat=5):
            r = in_S[a] + in_S[b]
            s = in_S[u] + in_S[v] + in_S[w]
            T = (
                (in_S[a] ^ in_S[b])
                + (in_S[u] ^ in_S[v])
                + (in_S[v] ^ in_S[w])
                + (in_S[w] ^ in_S[u])
            )
            W = (
                (in_S[a] ^ in_S[u])
                + (in_S[a] ^ in_S[v])
                + (in_S[a] ^ in_S[w])
                + (in_S[b] ^ in_S[u])
                + (in_S[b] ^ in_S[v])
                + (in_S[b] ^ in_S[w])
            )
            slack = W - T
            expected = (r - s) * (r - s + 1)
            assert slack == expected, f"Identity mismatch: {slack} != {expected}"
            assert slack >= 0, f"Negative cut slack: {slack}"
            assert 9 * T * T <= 10 * W * W
            slack_counts[slack] += 1
            total += 1
    assert total == 32 * 3125 == 100000
    return total, dict(sorted(slack_counts.items()))


def verify_k23_cut_coverings():
    """Exact combinatorial check for M3 (finite-block two-error lower bound on K_{2,3})."""
    A = (0, 1)
    B = (2, 3, 4)
    edges = [(i, j) for i in A for j in B]  # 6 cross-edges
    demands = [(0, 1), (2, 3), (3, 4), (4, 2)]  # 4 intra-part binary demands

    def bdry(S):
        return [e for e in edges if (e[0] in S) != (e[1] in S)]

    def crossing(S):
        return [d for d in demands if (d[0] in S) != (d[1] in S)]

    # 1. Three B-singleton cuts {u}, {v}, {w}:
    singleton_cuts = [{j} for j in B]
    edge_mult_sing = Counter()
    for S in singleton_cuts:
        b = bdry(S)
        c = crossing(S)
        assert len(b) == 2 and len(c) == 2
        for e in b:
            edge_mult_sing[e] += 1
    assert set(edge_mult_sing.keys()) == set(edges)
    assert all(m == 1 for m in edge_mult_sing.values())

    # 2. Six mixed cuts {i, j} (i in A, j in B):
    mixed_cuts = [{i, j} for i in A for j in B]
    edge_mult_mix = Counter()
    for S in mixed_cuts:
        b = bdry(S)
        c = crossing(S)
        assert len(b) == 3 and len(c) == 3
        for e in b:
            edge_mult_mix[e] += 1
    assert set(edge_mult_mix.keys()) == set(edges)
    assert all(m == 3 for m in edge_mult_mix.values())

    return {
        "singleton_cuts": len(singleton_cuts),
        "singleton_edges_per_cut": 2,
        "singleton_demands_per_cut": 2,
        "singleton_edge_coverage": 1,
        "mixed_cuts": len(mixed_cuts),
        "mixed_edges_per_cut": 3,
        "mixed_demands_per_cut": 3,
        "mixed_edge_coverage": 3,
    }


def main():
    print("=== 1. CE8 Verification (5-point integer metric: d_ab=12, d_B=34, d_ax=19, d_bx=17) ===")
    m8 = verify_metric_axioms(CE8_DIST)
    q8 = verify_four_point_conditions(CE8_DIST)
    f8 = verify_five_point_conditions(CE8_DIST)

    assert len(q8["q_violations"]) == 0
    assert q8["q_distinct_tight_count"] == 24
    assert len(q8["bn_violations"]) == 24
    assert q8["bn_max_cosq"] == Fraction(325, 323)
    assert len(f8["f_violations"]) == 12
    assert len(f8["tw_violations"]) == 12
    assert f8["max_ratio"] == Fraction(19, 18)
    assert len(f8["max_tuples"]) == 12
    assert f8["max_distinct_ratio"] == Fraction(19, 18)
    assert len(f8["max_distinct_tuples"]) == 12

    print(f"  Metric axioms (all {m8['triples_checked']} triples): PASS (0 violations; {m8['distinct_tight_triples']} distinct tight triples)")
    print(f"  Squared-quadrilateral Q (all {q8['quadruples_checked']} 4-tuples): {len(q8['q_violations'])} violations ({q8['q_distinct_tight_count']} distinct tight equalities: 1300 == 1300)")
    print(f"  Berg-Nikolaev cosq <= 1 (all {q8['quadruples_checked']} 4-tuples): {len(q8['bn_violations'])} violations, max cosq = {q8['bn_max_cosq']} (witness {q8['bn_max_witness'][0]}: {q8['bn_max_witness'][1]} > {q8['bn_max_witness'][2]})")
    print(f"  Five-point F (9T^2 <= 10W^2, all {f8['quintuples_checked']} 5-tuples): {len(f8['f_violations'])} violations")
    print(f"  Strong cut bound (T <= W, all {f8['quintuples_checked']} 5-tuples): {len(f8['tw_violations'])} violations")
    print(f"  W == 0 tuples: {f8['w0_count']} (all with T == 0)")
    w_t = f8["f_violations"][0]
    print(f"  Exact max T/W (W > 0): {f8['max_ratio']} (attained by {len(f8['max_tuples'])} tuples; sample {w_t[0]}: T={w_t[1]}, W={w_t[2]}, 9T^2={w_t[3]} > 10W^2={w_t[4]})")

    print("\n=== 2. CE19 Verification (C4+: leaf-augmented 4-cycle) ===")
    m19 = verify_metric_axioms(CE19_DIST)
    verify_ce19_structure()
    q19 = verify_four_point_conditions(CE19_DIST)
    f19 = verify_five_point_conditions(CE19_DIST)

    assert len(q19["q_violations"]) == 16
    assert len(q19["bn_violations"]) == 16
    assert len(f19["f_violations"]) == 0
    assert len(f19["tw_violations"]) == 0
    assert f19["max_ratio"] == Fraction(1, 1)
    assert f19["max_distinct_ratio"] == Fraction(1, 1)

    q19_by_gap = Counter((lhs, rhs) for _, lhs, rhs in q19["q_violations"])
    assert q19_by_gap == {(8, 4): 8, (13, 10): 8}

    print(f"  Metric axioms (all {m19['triples_checked']} triples): PASS (0 violations)")
    print("  Graph & cut structure: d == shortest_path(C4+) == delta_{1,2} + delta_{2,3} + delta_{4} (exact on all 25 pairs)")
    print(f"  Squared-quadrilateral Q (all {q19['quadruples_checked']} 4-tuples): {len(q19['q_violations'])} violations (breakdown (LHS,RHS): {dict(sorted(q19_by_gap.items()))}; witness (0,1,2,3): 8 > 4)")
    print(f"  Berg-Nikolaev cosq <= 1 (all {q19['quadruples_checked']} 4-tuples): {len(q19['bn_violations'])} violations, max cosq = {q19['bn_max_cosq']}")
    print(f"  Five-point F (9T^2 <= 10W^2, all {f19['quintuples_checked']} 5-tuples): {len(f19['f_violations'])} violations")
    print(f"  Strong cut bound (T <= W, all {f19['quintuples_checked']} 5-tuples): {len(f19['tw_violations'])} violations")
    print(f"  W == 0 tuples: {f19['w0_count']} (all with T == 0)")
    print(f"  Exact max T/W (W > 0): {f19['max_ratio']} (attained by {len(f19['max_tuples'])} total tuples, including {len(f19['max_distinct_tuples'])} distinct 5-tuples; sample distinct: {f19['max_distinct_tuples'][0]})")

    print("\n=== 3. General Cut-Cone Identity Verification (all 32 cuts x 3125 5-tuples) ===")
    total_cut_checks, slack_dist = verify_cut_cone_identity()
    print(f"  Verified W(delta_S) - T(delta_S) == (r-s)(r-s+1) >= 0 on all {total_cut_checks} cases")
    print(f"  Slack value distribution: {slack_dist}")

    print("\n=== 4. H2 Auxiliary Witness (passes Q AND Berg-Nikolaev cosq <= 1, fails F) ===")
    mb = verify_metric_axioms(BN_PASS_F_FAIL_DIST)
    qb = verify_four_point_conditions(BN_PASS_F_FAIL_DIST)
    fb = verify_five_point_conditions(BN_PASS_F_FAIL_DIST)
    assert len(qb["q_violations"]) == 0
    assert len(qb["bn_violations"]) == 0
    assert qb["bn_max_cosq"] <= Fraction(1, 1)
    assert len(fb["f_violations"]) == 12  # 2 orders of {a,b} x 6 permutations of {u,v,w}
    assert fb["max_ratio"] == Fraction(20016, 18972) == Fraction(1668, 1581) == Fraction(556, 527)
    # Verify exact Sturm (s,t)-box failure on (x0,x1;y0,y1)=(a,b;u,w)=(0,1;2,4) at s=2/5, t=1/2:
    s_b, t_b = Fraction(2, 5), Fraction(1, 2)
    db = BN_PASS_F_FAIL_DIST
    box_slack = (
        (1 - s_b) * (1 - t_b) * db[0][2] ** 2
        + s_b * (1 - t_b) * db[1][2] ** 2
        + (1 - s_b) * t_b * db[0][4] ** 2
        + s_b * t_b * db[1][4] ** 2
        - s_b * (1 - s_b) * db[0][1] ** 2
        - t_b * (1 - t_b) * db[2][4] ** 2
    )
    assert box_slack == Fraction(-74237, 1)
    w_b = fb["f_violations"][0]
    print(f"  Metric axioms (all {mb['triples_checked']} triples): PASS")
    print(f"  Q violations: {len(qb['q_violations'])}/625; Berg-Nikolaev cosq <= 1 violations: {len(qb['bn_violations'])}/625 (max cosq = {qb['bn_max_cosq']})")
    print(f"  Sturm (s,t)-box slack on (a,b;u,w) at s=2/5, t=1/2: {box_slack} < 0 (FAILS CAT(0)_4)")
    print(f"  F violations: {len(fb['f_violations'])}/3125; exact max T/W = {fb['max_ratio']} (sample {w_b[0]}: T={w_b[1]}, W={w_b[2]}, 9T^2={w_b[3]} > 10W^2={w_b[4]})")

    print("\n=== 5. K_{2,3} Cut-Covering Verification (for M3 finite-block two-error bound) ===")
    kc = verify_k23_cut_coverings()
    print(f"  Singleton B-cuts: {kc['singleton_cuts']} cuts, each {kc['singleton_edges_per_cut']} edges & {kc['singleton_demands_per_cut']} demands, edge multiplicity = {kc['singleton_edge_coverage']} => 6n + 3 log2(t)")
    print(f"  Mixed (i,j)-cuts: {kc['mixed_cuts']} cuts, each {kc['mixed_edges_per_cut']} edges & {kc['mixed_demands_per_cut']} demands, edge multiplicity = {kc['mixed_edge_coverage']} => 6n + 2 log2(t)")

    print("\n=== Summary Comparison Table (Exact) ===")
    print(f"{'Space':<16} {'Tri viol':>8} {'Q viol':>8} {'BN viol':>8} {'F viol':>8} {'T>W viol':>9} {'Max T/W (W>0)':>15}")
    print(f"{'CE8':<16} {m8['triangle_violations']:>8} {len(q8['q_violations']):>8} {len(q8['bn_violations']):>8} {len(f8['f_violations']):>8} {len(f8['tw_violations']):>9} {str(f8['max_ratio']):>15}")
    print(f"{'CE19 (C4+)':<16} {m19['triangle_violations']:>8} {len(q19['q_violations']):>8} {len(q19['bn_violations']):>8} {len(f19['f_violations']):>8} {len(f19['tw_violations']):>9} {str(f19['max_ratio']):>15}")
    print(f"{'BN-pass/F-fail':<16} {mb['triangle_violations']:>8} {len(qb['q_violations']):>8} {len(qb['bn_violations']):>8} {len(fb['f_violations']):>8} {len(fb['tw_violations']):>9} {str(fb['max_ratio']):>15}")
    print("\nALL EXACT CHECKS PASSED.")


if __name__ == "__main__":
    main()
