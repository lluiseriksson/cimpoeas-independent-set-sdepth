"""50-digit mpmath verification of asymptotic constants and saddle-point bounds
for E_n (edgeless graphs) in Cimpoeas (2015/2016) Conjecture 2.7.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp


def r_of(c: mp.mpf, kap: mp.mpf) -> mp.mpf:
    """Unique positive root of (1 - c - kap) r^2 + (1 - 2c - 3kap) r - 2kap = 0."""
    a = 1 - c - kap
    b = 1 - 2 * c - 3 * kap
    d = -2 * kap
    if abs(a) < mp.mpf("1e-40"):
        return -d / b
    return (-b + mp.sqrt(b * b - 4 * a * d)) / (2 * a)


def s_rate(c: mp.mpf, kap: mp.mpf) -> mp.mpf:
    r = r_of(c, kap)
    return mp.log(2 + r) - c * mp.log(1 + r) - kap * mp.log(r)


def b_rate(c: mp.mpf, kap: mp.mpf) -> mp.mpf:
    tot = 1 + c + kap
    return tot * mp.log(tot) - c * mp.log(c) - (1 + kap) * mp.log(1 + kap)


def exact_sk(n: int, q: int, k: int) -> int:
    sp, sc = 0, 1 << n
    for i in range(k):
        sn = ((2 * q - n + 3 * i) * sc + (n - q - i + 1) * sp) // (2 * (i + 1))
        sp, sc = sc, sn
    return sc


def main() -> None:
    mp.mp.dps = 60

    c_gam = mp.findroot(
        lambda c: (1 + c) * mp.log(1 + c) - c * mp.log(c) - mp.log(2),
        mp.mpf("0.2938"),
    )

    def sys(c: mp.mpf, kap: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
        x = 1 + kap
        eq1 = 1 / (3 * x + 2 * c) - c / (2 * x + c) - (x - 1) / x
        eq2 = mp.log(x * (3 * x + 2 * c)) - 2 * mp.log(x + c) - c * mp.log((2 * x + c) / c)
        return (eq1, eq2)

    c_hd, kap_star = mp.findroot(sys, (mp.mpf("0.3720"), mp.mpf("0.1132")))
    x_star = 1 + kap_star
    r_star = x_star / (x_star + c_hd)
    sig2_star = 2 * r_star / (2 + r_star) ** 2 - c_hd * r_star / (1 + r_star) ** 2

    res1, res2 = sys(c_hd, kap_star)
    assert abs(res1) < mp.mpf("1e-50")
    assert abs(res2) < mp.mpf("1e-50")
    assert abs(s_rate(c_hd, kap_star) - b_rate(c_hd, kap_star)) < mp.mpf("1e-50")
    assert abs(r_star - r_of(c_hd, kap_star)) < mp.mpf("1e-50")
    assert 0 < r_star < 1
    assert sig2_star > 0

    # Verify exact analytic saddle dominance F(-r*)/F(r*) = 1 / (r* * (2 - r*)) > 1
    f_neg = (2 + r_star) / (1 + r_star) ** c_hd
    f_pos = (2 - r_star) / (1 - r_star) ** c_hd
    assert f_neg > f_pos
    assert abs(f_neg / f_pos - 1 / (r_star * (2 - r_star))) < mp.mpf("1e-50")

    # Verify M(c_gam) > 0 > M(1/2) and exact analytic upper bound M(2/5) < 0
    def unique_kap(c: mp.mpf) -> mp.mpf:
        return (
            mp.findroot(
                lambda x: 1 / (3 * x + 2 * c) - c / (2 * x + c) - (x - 1) / x,
                mp.mpf("1.1"),
            )
            - 1
        )

    assert 7**7 == 823543 and 3**5 * 5**5 == 759375 and 7**7 > 3**5 * 5**5
    two_fifths_bound = -mp.log(mp.mpf(7**7) / mp.mpf(3**5 * 5**5)) / 5
    m_two_fifths = s_rate(mp.mpf("0.4"), unique_kap(mp.mpf("0.4"))) - b_rate(
        mp.mpf("0.4"), unique_kap(mp.mpf("0.4"))
    )
    assert m_two_fifths < two_fifths_bound < 0
    assert abs(
        (mp.log(3) - mp.mpf("0.4") * mp.log(2) - b_rate(mp.mpf("0.4"), mp.mpf(0)))
        - two_fifths_bound
    ) < mp.mpf("1e-50")

    m_gam = s_rate(c_gam, unique_kap(c_gam)) - b_rate(c_gam, unique_kap(c_gam))
    m_half = s_rate(mp.mpf("0.5"), unique_kap(mp.mpf("0.5"))) - b_rate(
        mp.mpf("0.5"), unique_kap(mp.mpf("0.5"))
    )
    assert m_gam > mp.mpf("0.01")
    assert m_half < mp.mpf("-0.01")

    # Verify exact saddle-point convergence across n = 100, 200, 400, 800, 1600
    saddle_checks: list[dict] = []
    for n in [100, 200, 400, 800, 1600]:
        q = int(mp.nint(c_hd * n))
        k = int(mp.nint(kap_star * n))
        if k % 2 == 1:
            k += 1
        sk = exact_sk(n, q, k)
        assert sk > 0
        cn = mp.mpf(q) / n
        kn = mp.mpf(k) / n
        rn = r_of(cn, kn)
        sig2n = 2 * rn / (2 + rn) ** 2 - cn * rn / (1 + rn) ** 2
        log_asym = (
            n * mp.log(2 + rn)
            - q * mp.log(1 + rn)
            - k * mp.log(rn)
            - mp.mpf("0.5") * mp.log(2 * mp.pi * n * sig2n)
        )
        ratio = mp.exp(mp.log(mp.mpf(sk)) - log_asym)
        saddle_checks.append(
            {
                "n": n,
                "q": q,
                "k": k,
                "exact_over_asym": mp.nstr(ratio, 10),
            }
        )
        assert abs(ratio - 1) < mp.mpf("0.02")

    # Verify constant bounds for step_lb_7_poly (n >= 178)
    assert 128 * (7**7 * 10 * 20) > 9**7 * 47 * 93
    assert 153125 >= 32 * 4096

    out = {
        "c_gam": mp.nstr(c_gam, 20),
        "gamma_limit": mp.nstr(2 - c_gam, 20),
        "c_hd": mp.nstr(c_hd, 20),
        "hdepth_limit": mp.nstr(2 - c_hd, 20),
        "gap_limit": mp.nstr(c_hd - c_gam, 20),
        "kappa_star": mp.nstr(kap_star, 20),
        "r_star": mp.nstr(r_star, 20),
        "sigma2_star": mp.nstr(sig2_star, 20),
        "f_neg": mp.nstr(f_neg, 12),
        "f_pos": mp.nstr(f_pos, 12),
        "f_ratio": mp.nstr(f_neg / f_pos, 12),
        "m_at_cgam": mp.nstr(m_gam, 12),
        "m_at_half": mp.nstr(m_half, 12),
        "saddle_checks": saddle_checks,
    }
    out_path = Path(__file__).resolve().parent.parent / "data" / "hp_results.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(
        f"HP_OK c_gam={out['c_gam']} c_hd={out['c_hd']} "
        f"gap={out['gap_limit']} kappa*={out['kappa_star']} r*={out['r_star']}"
    )


if __name__ == "__main__":
    main()
