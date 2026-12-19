"""Verify parity between numerical claims/tables in paper/main.tex and
data/exact_results.json, data/hp_results.json, and lean/AuditAxioms.lean.
Also verifies: zero em-dashes, zero en-dashes, zero '--', author 'Lluis Eriksson',
and zero hardcoded commit SHAs in paper/main.tex.
"""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def parse_table_rows(tex: str, env_label: str) -> list[list[str]]:
    """Extract data rows (cells split by '&') from the tabular containing env_label."""
    idx = tex.find(env_label)
    assert idx != -1, f"Label {env_label} not found"
    start = tex.find(r"\begin{tabular}", idx)
    end = tex.find(r"\end{tabular}", start)
    assert start != -1 and end != -1, f"Tabular for {env_label} not found"
    block = tex[start:end]
    rows: list[list[str]] = []
    for raw in block.split(r"\\"):
        line = re.sub(r"%.*", "", raw)
        for cmd in (r"\toprule", r"\midrule", r"\bottomrule", r"\hline"):
            line = line.replace(cmd, "")
        line = line.strip()
        if not line or "&" not in line:
            continue
        cells = [c.strip().strip("$").replace(",", "") for c in line.split("&")]
        rows.append(cells)
    return rows


def main() -> None:
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    exact = json.loads((ROOT / "data" / "exact_results.json").read_text(encoding="utf-8"))
    hp = json.loads((ROOT / "data" / "hp_results.json").read_text(encoding="utf-8"))

    # 1. Style and hygiene checks
    assert "\u2014" not in tex, "Forbidden em-dash in paper/main.tex"
    assert "\u2013" not in tex, "Forbidden en-dash in paper/main.tex"
    assert "Llu\u00eds" not in tex, "Accented author name in paper/main.tex"
    assert "Lluis Eriksson" in tex, "Author 'Lluis Eriksson' missing"
    for lineno, line in enumerate(tex.splitlines(), 1):
        code = line.split("%", 1)[0]
        assert "--" not in code, f"Forbidden '--' on line {lineno}: {line}"
    assert not re.search(r"\b[0-9a-f]{40}\b", tex), "Hardcoded 40-char commit SHA found"

    # 2. Parse Table 1 (tab:en_scaling) and verify every cell against exact_results.json
    en_map = {r["n"]: r for r in exact["en_rows"]}
    t1 = parse_table_rows(tex, r"\label{tab:en_scaling}")
    t1_data = [r for r in t1 if r[0].isdigit()]
    assert len(t1_data) >= 12, f"Expected >=12 rows in tab:en_scaling, got {len(t1_data)}"
    for cells in t1_data:
        n = int(cells[0])
        assert n in en_map, f"n={n} not in exact_results.json"
        rec = en_map[n]
        assert int(cells[1]) == rec["gamma"], f"gamma mismatch at n={n}: {cells}"
        assert int(cells[2]) == rec["q_gam"], f"q_gam mismatch at n={n}: {cells}"
        assert int(cells[3]) == rec["hdepth"], f"hdepth mismatch at n={n}: {cells}"
        assert int(cells[4]) == rec["q_hd"], f"q_hd mismatch at n={n}: {cells}"
        assert int(cells[5]) == rec["gap"], f"gap mismatch at n={n}: {cells}"

    # 3. Parse Table 2 (tab:saddle_check) and verify against hp_results.json
    hp_map = {r["n"]: r for r in hp["saddle_checks"]}
    t2 = parse_table_rows(tex, r"\label{tab:saddle_check}")
    t2_data = [r for r in t2 if r[0].isdigit()]
    assert len(t2_data) == len(hp_map), f"Expected {len(hp_map)} rows in tab:saddle_check"
    for cells in t2_data:
        n = int(cells[0])
        rec = hp_map[n]
        assert int(cells[1]) == rec["q"], f"q mismatch at n={n}"
        assert int(cells[2]) == rec["k"], f"k mismatch at n={n}"
        assert rec["exact_over_asym"].startswith(cells[3][:8]), f"ratio mismatch at n={n}: {cells[3]} vs {rec['exact_over_asym']}"

    # 4. Key numeric facts in text
    for needle in [
        "98{,}304",
        "100{,}947",
        "26{,}334",
        "-27{,}700",
        "524{,}288",
        "657{,}800",
        "177{,}100",
        "-257{,}752",
        "0.2938153733",
        "0.3720211459",
        "0.0782057725",
        "0.1132212266",
        "0.7495215913",
        "0.1071906658",
        "1.7061846266",
        "1.6279788540",
        "65{,}532",
        "911",
        "7{,}770",
        "1{,}885",
    ]:
        assert needle in tex, f"Expected exact value {needle} in paper/main.tex"

    # 5. Parse Lean AuditAxioms declaration count
    audit_src = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
    decls = re.findall(r"^#print axioms (\S+)", audit_src, flags=re.M)
    assert len(decls) == 31, f"Expected 31 audited Lean declarations, found {len(decls)}"
    tex_unescaped = tex.replace(r"\_", "_")
    for d in decls:
        short = d.split(".")[-1]
        assert short in tex_unescaped, f"Audited Lean declaration {short} missing from Appendix A"

    print(
        f"TEX_PARITY_OK t1_rows={len(t1_data)} t2_rows={len(t2_data)} lean_decls={len(decls)}"
    )


if __name__ == "__main__":
    main()
