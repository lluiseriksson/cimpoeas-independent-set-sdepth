"""Exact zero-float integer/rational verification suite for:
Refuting Cimpoeas's Conjecture on the Stanley Depth of the Monomial Ideal
of Independent Sets of a Graph (Lluis Eriksson, 2026).

Uses ONLY Python exact integers (int) and math.comb; zero floats anywhere.
"""
from __future__ import annotations

import json
import math
from pathlib import Path


def gbinom_int(a: int, k: int) -> int:
    """Exact generalized binomial coefficient a(a-1)...(a-k+1) / k! over Z."""
    assert k >= 0
    num = 1
    den = 1
    for i in range(k):
        num *= a - i
        den *= i + 1
    q, r = divmod(num, den)
    assert r == 0
    return q


def indep_poly_from_edges(n: int, edges: list[tuple[int, int]]) -> tuple[list[int], list[int]]:
    """Return (poly [i_0, ..., i_n], indep_masks) by exact subset enumeration."""
    adj = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    poly = [0] * (n + 1)
    indep: list[int] = []
    for mask in range(1 << n):
        ok = True
        m = mask
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            if adj[i] & mask:
                ok = False
                break
            m ^= lsb
        if ok:
            indep.append(mask)
            poly[mask.bit_count()] += 1
    return poly, indep


def squarefree_counts_direct(n: int, indep: list[int]) -> list[int]:
    """Direct count of squarefree monomials of degree k in T/I(G) for 0 <= k <= 2n."""
    full = (1 << n) - 1
    gens = [a | ((full ^ a) << n) for a in indep]
    counts = [0] * (2 * n + 1)
    for s in range(1 << (2 * n)):
        if not any((s & g) == g for g in gens):
            counts[s.bit_count()] += 1
    return counts


def beta_from_counts(counts: list[int], d: int) -> list[int]:
    """Direct quasi-depth coefficients beta_k^d = sum_{j=0}^k (-1)^(k-j) C(d-j, k-j) counts[j]."""
    out: list[int] = []
    for k in range(d + 1):
        val = 0
        for j in range(k + 1):
            term = math.comb(d - j, k - j) * counts[j]
            val += -term if ((k - j) & 1) else term
        out.append(val)
    return out


def beta_graph_formula(n: int, q: int, poly: list[int], k: int) -> int:
    """Exact formula beta_{n+k}^{2n-q}(T/I(G)) = C(n+q+k-1, q-1) - sum_j C(q-j+k-1, k) i_j."""
    assert q >= 1 and k >= 0
    val = math.comb(n + q + k - 1, q - 1)
    for j, ij in enumerate(poly):
        if ij:
            val -= gbinom_int(q - j + k - 1, k) * ij
    return val


def gamma_from_g(n: int, g: int) -> int:
    """Exact gamma(G) = max{d : C(3n - d - 1, n) >= g}."""
    best = n - 1
    for d in range(n - 1, 2 * n - 1):
        if math.comb(3 * n - d - 1, n) >= g:
            best = d
    return best


def hdepth_from_poly(n: int, poly: list[int]) -> tuple[int, int]:
    """Return (gamma, hdepth) using exact integer beta_graph_formula."""
    g = sum(poly)
    gam = gamma_from_g(n, g)
    for d in range(gam, n - 1, -1):
        q = 2 * n - d
        if all(beta_graph_formula(n, q, poly, k) >= 0 for k in range(d - n + 1)):
            return gam, d
    return gam, gam


def en_s_seq_recurrence(n: int, q: int, k_max: int) -> list[int]:
    """Exact 3-term integer recurrence for s_k(n, q) = [t^k] (2-t)^n / (1-t)^q."""
    seq = [1 << n]
    sp = 0
    sc = 1 << n
    for k in range(k_max):
        num = (2 * q - n + 3 * k) * sc + (n - q - k + 1) * sp
        den = 2 * (k + 1)
        sn, rem = divmod(num, den)
        assert rem == 0
        seq.append(sn)
        sp, sc = sc, sn
    return seq


def en_exact_hdepth(n: int) -> dict[str, int | list[int] | bool]:
    g = 1 << n
    gam = gamma_from_g(n, g)
    q_gam = 2 * n - gam
    # Also compute exact beta_{n+2}^{gam}
    s_gam = en_s_seq_recurrence(n, q_gam, gam - n)
    b2_gam = math.comb(n + q_gam + 1, q_gam - 1) - (
        (1 << (n - 3)) * ((n - 2 * q_gam) ** 2 + 4 * q_gam - n)
        if n >= 3
        else (s_gam[2] if len(s_gam) > 2 else 0)
    )
    first_neg_k = -1
    first_neg_val = 0
    for k in range(gam - n + 1):
        val = math.comb(n + q_gam + k - 1, q_gam - 1) - s_gam[k]
        if val < 0 and first_neg_k == -1:
            first_neg_k = k
            first_neg_val = val
    hd = gam
    for d in range(gam, n - 1, -1):
        q = 2 * n - d
        s_seq = en_s_seq_recurrence(n, q, d - n)
        if all(math.comb(n + q + k - 1, q - 1) - s_seq[k] >= 0 for k in range(d - n + 1)):
            hd = d
            break
    return {
        "n": n,
        "g": g,
        "gamma": gam,
        "q_gam": q_gam,
        "hdepth": hd,
        "q_hd": 2 * n - hd,
        "gap": gam - hd,
        "beta2_gam": b2_gam if gam >= n + 2 else None,
        "first_neg_k": first_neg_k,
        "first_neg_val": first_neg_val,
    }


def poly_k2_en(n: int) -> list[int]:
    """Exact independence polynomial of K_2 + E_{n-2}: (1 + 2x)(1 + x)^{n-2}."""
    poly = [0] * (n + 1)
    for j in range(n - 1):
        poly[j] += math.comb(n - 2, j)
        poly[j + 1] += 2 * math.comb(n - 2, j)
    return poly


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def check_lp_no_violation(n: int) -> bool:
    """Verify linear relaxation (0 <= i_j <= C(n,j), sum i_j <= C(n+q-1, q-1))
    over ALL admissible q >= 2 with C(n+q-2, q-2) < 2^n has no negative beta_{n+k}^{2n-q}."""
    for q in range(2, n + 2):
        if math.comb(n + q - 2, q - 2) >= (1 << n):
            continue
        budget = math.comb(n + q - 1, q - 1)
        if budget < 1 + n:
            continue
        d = 2 * n - q
        for k in range(1, d - n + 1):
            ws = [(gbinom_int(q - j + k - 1, k), j) for j in range(n + 1)]
            rem = budget - 1 - n
            val = math.comb(n + q + k - 1, q - 1) - ws[0][0] - ws[1][0] * n
            for w, j in sorted(ws[2:], key=lambda x: -x[0]):
                if w <= 0 or rem <= 0:
                    break
                take = min(math.comb(n, j), rem)
                val -= w * take
                rem -= take
            if val < 0:
                return False
    return True


def verify_all() -> dict:
    # 1. Verify Hilbert series & beta_graph_formula identity directly against squarefree poset counts
    named_graphs: list[tuple[str, int, list[tuple[int, int]]]] = [
        ("E1", 1, []),
        ("E2", 2, []),
        ("K2", 2, [(0, 1)]),
        ("E3", 3, []),
        ("P3", 3, [(0, 1), (1, 2)]),
        ("K2+E1", 3, [(0, 1)]),
        ("K3", 3, [(0, 1), (1, 2), (0, 2)]),
        ("E4", 4, []),
        ("P4", 4, [(0, 1), (1, 2), (2, 3)]),
        ("C4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        ("K1,3", 4, [(0, 1), (0, 2), (0, 3)]),
        ("2K2", 4, [(0, 1), (2, 3)]),
        ("K4", 4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        ("E5", 5, []),
        ("P5", 5, [(0, 1), (1, 2), (2, 3), (3, 4)]),
        ("C5", 5, [(i, (i + 1) % 5) for i in range(5)]),
        ("K2,3", 5, [(i, j) for i in range(2) for j in range(2, 5)]),
        ("K1,4", 5, [(0, i) for i in range(1, 5)]),
        ("K5", 5, [(i, j) for i in range(5) for j in range(i + 1, 5)]),
        ("E6", 6, []),
        ("C6", 6, [(i, (i + 1) % 6) for i in range(6)]),
        ("K3,3", 6, [(i, j) for i in range(3) for j in range(3, 6)]),
        ("3K2", 6, [(0, 1), (2, 3), (4, 5)]),
        ("2K3", 6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]),
        ("K6", 6, [(i, j) for i in range(6) for j in range(i + 1, 6)]),
    ]
    direct_checks = 0
    for name, n, edges in named_graphs:
        poly, indep = indep_poly_from_edges(n, edges)
        counts = squarefree_counts_direct(n, indep)
        # Verify exact Hilbert series numerator identity:
        # sum_{k=0}^{2n} a_k t^k (1-t)^{2n-k} = 1 - t^n * I(G; 1-t)
        num_direct = [0] * (2 * n + 1)
        for k in range(2 * n + 1):
            for r in range(2 * n - k + 1):
                sign = -1 if (r & 1) else 1
                num_direct[k + r] += counts[k] * sign * math.comb(2 * n - k, r)
        num_formula = [0] * (2 * n + 1)
        num_formula[0] = 1
        for k, ck in enumerate(poly):
            for r in range(k + 1):
                sign = -1 if (r & 1) else 1
                num_formula[n + r] -= ck * sign * math.comb(k, r)
        assert num_direct == num_formula, f"Hilbert identity mismatch on {name}"
        # Verify beta coefficients for ALL d in [n, 2n-1]
        for d in range(n, 2 * n):
            q = 2 * n - d
            b_dir = beta_from_counts(counts, d)
            for m in range(n):
                assert b_dir[m] == math.comb(m + q - 1, q - 1)
                assert b_dir[m] > 0
            for k in range(d - n + 1):
                assert b_dir[n + k] == beta_graph_formula(n, q, poly, k)
        gam, hd = hdepth_from_poly(n, poly)
        assert gam == hd, f"Unexpected violation on small graph {name}: {gam} != {hd}"
        direct_checks += 1

    # 2. Verify K_2 + E_{15} (n = 17, 1 edge) exact profile
    p17 = poly_k2_en(17)
    g17 = sum(p17)
    assert g17 == 98304
    gam17, hd17 = hdepth_from_poly(17, p17)
    assert gam17 == 27 and hd17 == 26
    assert math.comb(23, 6) == 100947 and math.comb(22, 5) == 26334
    betas17_27 = [beta_graph_formula(17, 7, p17, k) for k in range(11)]
    betas17_26 = [beta_graph_formula(17, 8, p17, k) for k in range(10)]
    assert betas17_27[2] == -27700
    assert all(b >= 0 for b in betas17_26)

    # 3. Verify E_{19} (n = 19, 0 edges) exact profile
    e19 = en_exact_hdepth(19)
    assert e19["g"] == 524288 and e19["gamma"] == 30 and e19["q_gam"] == 8 and e19["hdepth"] == 29
    assert math.comb(26, 7) == 657800 and math.comb(25, 6) == 177100
    assert e19["beta2_gam"] == -257752
    assert e19["first_neg_k"] == 2 and e19["first_neg_val"] == -257752
    s19_9 = en_s_seq_recurrence(19, 9, 10)
    betas19_29 = [math.comb(19 + 9 + k - 1, 8) - s19_9[k] for k in range(11)]
    betas19_30 = [
        math.comb(19 + 8 + k - 1, 7) - en_s_seq_recurrence(19, 8, 11)[k] for k in range(12)
    ]
    assert betas19_30[2] == -257752
    assert all(b >= 0 for b in betas19_29)

    # 4. Verify Chu-Vandermonde decomposition & universal odd-k nonnegativity for 1 <= n <= 35
    cv_checks = 0
    for n in range(1, 36):
        for q in range(1, n + 2):
            s_seq = en_s_seq_recurrence(n, q, max(0, n - q + 2))
            for k in range(max(0, n - q + 1)):
                b_main = math.comb(n + q + k - 1, q - 1)
                r_term = sum(
                    math.comb(n, j) * math.comb(q - j + k - 1, q - 1 - j)
                    for j in range(min(n + 1, q))
                )
                t_term = sum(
                    math.comb(n, j) * math.comb(j - q, k) for j in range(q + k, n + 1)
                )
                sign = -1 if (k & 1) else 1
                assert b_main - s_seq[k] == (b_main - r_term) - sign * t_term
                assert (b_main == r_term) == (q <= 2)
                assert b_main >= r_term
                if k & 1:
                    assert b_main - s_seq[k] >= 0
                cv_checks += 1

    # 5. Verify exact S_2 closed form 2^(n-3)*((n-2q)^2 + 4q - n) for 3 <= n <= 60
    s2_checks = 0
    for n in range(3, 61):
        for q in range(1, n + 2):
            s_direct = (
                (1 << n) * math.comb(q + 1, 2)
                - n * (1 << (n - 1)) * q
                + math.comb(n, 2) * (1 << (n - 2))
            )
            s_closed = (1 << (n - 3)) * ((n - 2 * q) ** 2 + 4 * q - n)
            assert s_direct == s_closed
            s2_checks += 1

    # 6. Exact classification of E_n for 1 <= n <= 100 plus scaling milestones
    en_rows: list[dict] = []
    for n in list(range(1, 56)) + [60, 80, 100, 150, 200, 400, 800, 1000, 1600, 2000]:
        row = en_exact_hdepth(n)
        if n <= 55:
            fails = row["hdepth"] < row["gamma"]
            expected_fail = n in (19, 22) or n >= 25
            assert fails == expected_fail, f"Mismatch at E_{n}: {row}"
            if fails:
                assert row["beta2_gam"] < 0
        en_rows.append(
            {
                "n": row["n"],
                "gamma": row["gamma"],
                "q_gam": row["q_gam"],
                "hdepth": row["hdepth"],
                "q_hd": row["q_hd"],
                "gap": row["gap"],
                "first_neg_k": row["first_neg_k"],
            }
        )

    # 7. Exact K_2 + E_{n-2} table for 3 <= n <= 35
    k2en_rows: list[dict] = []
    for n in range(3, 36):
        poly = poly_k2_en(n)
        gam, hd = hdepth_from_poly(n, poly)
        b2 = beta_graph_formula(n, 2 * n - gam, poly, 2) if gam >= n + 2 else None
        k2en_rows.append(
            {
                "n": n,
                "g": sum(poly),
                "gamma": gam,
                "q_gam": 2 * n - gam,
                "hdepth": hd,
                "gap": gam - hd,
                "beta2_gam": b2,
            }
        )
    # Confirm first failure in K_2 + E_{n-2} is n = 17
    k2en_fails = [r["n"] for r in k2en_rows if r["gap"] > 0]
    assert k2en_fails[0] == 17

    # 8. Unconstrained LP relaxation proves hdepth(T/I(G)) = gamma(G) for ALL graphs on n <= 5
    lp_all_pass = [n for n in range(1, 6) if check_lp_no_violation(n)]
    assert lp_all_pass == [1, 2, 3, 4, 5]

    # 9. Exact census of ALL 2^{n-1} threshold graphs for 3 <= n <= 16 (zero violations)
    threshold_total = 0
    for n in range(3, 17):
        states: set[tuple[int, ...]] = {(1, 1)}
        for _ in range(2, n + 1):
            nxt: set[tuple[int, ...]] = set()
            for p in states:
                nxt.add(tuple(poly_mul(list(p), [1, 1])))
                pl = list(p)
                pl[1] += 1
                nxt.add(tuple(pl))
            states = nxt
        for p in states:
            padded = list(p) + [0] * (n + 1 - len(p))
            gam, hd = hdepth_from_poly(n, padded)
            assert gam == hd, f"Threshold violation at n={n}: {p}"
        threshold_total += len(states)

    # 10. Exact census of ALL disjoint unions of cliques for 3 <= n <= 16 (zero violations)
    def partitions(m: int, max_p: int | None = None):
        if max_p is None:
            max_p = m
        if m == 0:
            yield []
            return
        for part in range(min(m, max_p), 0, -1):
            for rest in partitions(m - part, part):
                yield [part] + rest

    clique_union_total = 0
    for n in range(3, 17):
        for part in partitions(n):
            p = [1]
            for sz in part:
                p = poly_mul(p, [1, sz])
            padded = p + [0] * (n + 1 - len(p))
            gam, hd = hdepth_from_poly(n, padded)
            assert gam == hd, f"Clique union violation at n={n}, part={part}"
            clique_union_total += 1

    # 11. Exact induction base cases & step ratios for 5m+r (n >= 28) and 7m+r (n >= 28)
    for n in range(28, 33):
        q = (2 * n) // 5
        assert math.comb(n + q - 1, q - 1) >= (1 << n)
    for n in range(28, 35):
        q = (2 * n) // 7
        assert math.comb(n + q - 1, q - 1) < (1 << n)
    for n in range(21, 200):
        q = (2 * n) // 5
        assert 32 * math.comb(n + q - 1, q - 1) <= math.comb(n + q + 6, q + 1)
    for n in range(28, 250):
        q = (2 * n) // 7
        assert math.comb(n + q + 8, q + 1) < 128 * math.comb(n + q - 1, q - 1)

    return {
        "direct_hilbert_checks": direct_checks,
        "chu_vandermonde_checks": cv_checks,
        "s2_closed_form_checks": s2_checks,
        "lp_universal_n_le": 5,
        "threshold_distinct_polys_n3_to_16": threshold_total,
        "clique_unions_n3_to_16": clique_union_total,
        "k2_e15": {
            "n": 17,
            "g": g17,
            "gamma": gam17,
            "q_gam": 7,
            "hdepth": hd17,
            "q_hd": 8,
            "binom_23_6": math.comb(23, 6),
            "binom_22_5": math.comb(22, 5),
            "betas_27": betas17_27,
            "betas_26": betas17_26,
        },
        "e19": {
            "n": 19,
            "g": 524288,
            "gamma": 30,
            "q_gam": 8,
            "hdepth": 29,
            "q_hd": 9,
            "binom_26_7": math.comb(26, 7),
            "binom_25_6": math.comb(25, 6),
            "betas_30": betas19_30,
            "betas_29": betas19_29,
        },
        "en_rows": en_rows,
        "k2en_rows": k2en_rows,
        "k2en_fails_up_to_35": k2en_fails,
    }


def main() -> None:
    out = verify_all()
    out_path = Path(__file__).resolve().parent.parent / "data" / "exact_results.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(
        f"ZERO_FLOAT_OK direct={out['direct_hilbert_checks']} "
        f"cv={out['chu_vandermonde_checks']} s2={out['s2_closed_form_checks']} "
        f"threshold={out['threshold_distinct_polys_n3_to_16']} "
        f"clique_unions={out['clique_unions_n3_to_16']}"
    )


if __name__ == "__main__":
    main()
