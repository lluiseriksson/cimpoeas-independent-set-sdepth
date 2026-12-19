"""Comprehensive pytest suite (-W error) for cimpoeas-independent-set-sdepth."""
from __future__ import annotations

import ast
import json
import math
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_strict() -> None:
    """Verify scripts/verify_zero_float.py contains (0, 0, 0) float literals, float calls, and float imports."""
    src = (ROOT / "scripts" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = 0
    float_calls = 0
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in ("float", "complex"):
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in ("sqrt", "log", "exp", "sin", "cos", "pi", "e"):
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("numpy", "scipy", "mpmath", "decimal", "fractions"):
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module in (
            "numpy",
            "scipy",
            "mpmath",
            "decimal",
            "fractions",
        ):
            float_imports += 1
    assert (float_lits, float_calls, float_imports) == (0, 0, 0)


def test_single_edge_n17_exact() -> None:
    p = vzf.poly_k2_en(17)
    assert sum(p) == 98304
    assert math.comb(23, 6) == 100947
    assert math.comb(22, 5) == 26334
    assert 26334 < 98304 <= 100947
    assert vzf.gamma_from_g(17, 98304) == 27
    assert vzf.beta_graph_formula(17, 7, p, 2) == -27700
    assert all(vzf.beta_graph_formula(17, 8, p, k) >= 0 for k in range(10))
    assert vzf.hdepth_from_poly(17, p) == (27, 26)


def test_edgeless_n19_exact() -> None:
    r = vzf.en_exact_hdepth(19)
    assert r["g"] == 524288
    assert r["gamma"] == 30
    assert r["q_gam"] == 8
    assert r["hdepth"] == 29
    assert r["beta2_gam"] == -257752
    assert r["first_neg_k"] == 2
    assert math.comb(26, 7) == 657800
    assert math.comb(25, 6) == 177100


def test_en_classification_1_to_80() -> None:
    for n in range(1, 81):
        r = vzf.en_exact_hdepth(n)
        fails = r["hdepth"] < r["gamma"]
        expected = n in (19, 22) or n >= 25
        assert fails == expected
        if fails:
            assert r["beta2_gam"] < 0


def test_chu_vandermonde_and_odd_k() -> None:
    for n in range(1, 25):
        for q in range(1, n + 2):
            s_seq = vzf.en_s_seq_recurrence(n, q, max(0, n - q + 2))
            for k in range(max(0, n - q + 1)):
                b = math.comb(n + q + k - 1, q - 1)
                r = sum(
                    math.comb(n, j) * math.comb(q - j + k - 1, q - 1 - j)
                    for j in range(min(n + 1, q))
                )
                t = sum(math.comb(n, j) * math.comb(j - q, k) for j in range(q + k, n + 1))
                sign = -1 if (k & 1) else 1
                assert b - s_seq[k] == (b - r) - sign * t
                assert b >= r
                if k & 1:
                    assert b - s_seq[k] >= 0


def test_exact_data_json_present_and_consistent() -> None:
    p = ROOT / "data" / "exact_results.json"
    assert p.exists()
    d = json.loads(p.read_text(encoding="utf-8"))
    assert d["k2_e15"]["betas_27"][2] == -27700
    assert d["e19"]["betas_30"][2] == -257752
    assert d["lp_universal_n_le"] == 5
    assert d["direct_hilbert_checks"] == 25


def test_hp_results_json_present_and_consistent() -> None:
    p = ROOT / "data" / "hp_results.json"
    assert p.exists()
    d = json.loads(p.read_text(encoding="utf-8"))
    assert d["c_gam"].startswith("0.2938153733")
    assert d["c_hd"].startswith("0.3720211459")
    assert d["gap_limit"].startswith("0.0782057725")
    assert d["kappa_star"].startswith("0.1132212266")
    assert d["r_star"].startswith("0.7495215913")


def test_gbinom_edge_cases() -> None:
    assert vzf.gbinom_int(0, 0) == 1
    assert vzf.gbinom_int(-3, 0) == 1
    assert vzf.gbinom_int(-3, 1) == -3
    assert vzf.gbinom_int(-3, 2) == 6
    assert vzf.gbinom_int(5, 2) == 10
    assert vzf.gbinom_int(2, 5) == 0


def test_no_forbidden_dashes_or_accented_author_in_paper() -> None:
    tex = ROOT / "paper" / "main.tex"
    if not tex.exists():
        return
    txt = tex.read_text(encoding="utf-8")
    assert "\u2014" not in txt, "em-dash found in paper/main.tex"
    assert "\u2013" not in txt, "en-dash found in paper/main.tex"
    assert "Llu\u00eds" not in txt, "accented author name found in paper/main.tex"
    # Check no raw '--' outside LaTeX comments / tabular rules / TikZ
    for lineno, line in enumerate(txt.splitlines(), 1):
        code = line.split("%", 1)[0]
        if "--" in code:
            raise AssertionError(f"double hyphen '--' on line {lineno}: {line}")
