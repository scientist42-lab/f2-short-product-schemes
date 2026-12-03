#!/usr/bin/env python3
"""
Repository-wide consistency & artifact-integrity checker (Python 3 stdlib only).

Checks:
  1. table.json <-> TABLE.md exact row-for-row match (105 rows, exact count, max gap).
  2. README.md reported counts (exact cells, unverified derived count, report count) & SVG asset presence.
  3. Zero hardcoded local user paths (/home/... or /Users/...) across verification scripts, C/Python solvers, docs, and SVGs.
  4. SHA-256 verification for all stored artifacts in MANIFEST.md, MANIFEST_2026_11_28.md, MANIFEST_2026_11_29.md, and MANIFEST_2026_11_30.md.
  5. Exact scheme verification via verify.py on all 105 main schemes + 3 extra F2 schemes + >= 31 tensor schemes + 13 lifted schemes (incl. --selftest).
  6. Algebraic & barrier verification via lower_bounds/p7_and_m68/verify_p7_ge20_python.py.
  7. Paper integrity via paper/check_paper_integrity.py.
  8. GFM Markdown table column-count linting across core docs and manifests (catching unescaped interior pipes).
"""
import glob
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_tables():
    tdata = json.load(open(REPO / "table.json", encoding="utf-8"))
    rows = tdata["rows"]
    assert len(rows) == 105, f"Expected 105 rows in table.json, got {len(rows)}"

    tmd_lines = [ln.strip() for ln in open(REPO / "TABLE.md", encoding="utf-8") if ln.startswith("| F")]
    assert len(tmd_lines) == 105, f"Expected 105 rows in TABLE.md, got {len(tmd_lines)}"

    for r, ln in zip(rows, tmd_lines):
        cols = [c.strip() for c in ln.strip("|").split("|")]
        exp_cell = r["cell"].replace(":", " ")
        exp_ubp = "" if r["upper_bound_published"] is None else str(r["upper_bound_published"])
        assert cols == [
            exp_cell,
            str(r["lower_bound"]),
            r["lower_bound_kind"],
            exp_ubp,
            str(r["scheme_rank"]),
            str(r["gap"]),
            r["status"],
        ], f"TABLE.md mismatch for {exp_cell}: {cols}"
        assert r["gap"] == r["scheme_rank"] - r["lower_bound"]
        assert (r["status"] == "exact") == (r["gap"] == 0)

    n_exact = sum(1 for r in rows if r["status"] == "exact")
    max_gap = max(r["gap"] for r in rows)
    n_unver = sum(1 for r in rows if r["lower_bound_kind"] == "derived, rule not verified")
    print(f"[OK 1] table.json <-> TABLE.md: 105 rows identical, exact={n_exact}, max_gap={max_gap}, unverified_derived={n_unver}")
    return n_exact, max_gap, n_unver


def check_readme(n_exact: int, max_gap: int, n_unver: int):
    rm = (REPO / "README.md").read_text(encoding="utf-8")
    assert f"**{n_exact} of 105 cells are exact**" in rm, "README exact count mismatch"
    assert f"The largest gap is {max_gap}." in rm, "README max gap mismatch"
    assert f"- {n_unver} lower bounds are marked `\"derived, rule not verified\"` in `TABLE.md`" in rm, "README unverified count mismatch"

    imgs = [m for m in re.findall(r"!\[[^\]]*\]\(([^)]+)\)", rm) if not m.startswith(("http://", "https://"))]
    assert len(imgs) == 6, f"Expected 6 embedded SVG graphics, found {len(imgs)}"
    for img in imgs:
        p = REPO / img
        assert p.is_file() and p.stat().st_size > 1000, f"Missing/empty asset {img}"
        head = p.read_text(encoding="utf-8")[:200]
        assert "<svg" in head, f"Asset {img} does not start with <svg"
    tc_root = (REPO / "lean-toolchain").read_text(encoding="utf-8").strip()
    tc_lean = (REPO / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc_root == tc_lean, f"lean-toolchain mismatch: {tc_root!r} vs {tc_lean!r}"
    print(f"[OK 2] README.md counts, lean-toolchain ({tc_root}), & {len(imgs)} SVG assets verified.")


def check_no_hardcoded_paths():
    targets = [
        REPO / "verify.py",
        REPO / "check_repo_consistency.py",
        REPO / "lean" / "p4_p5_p6_kernel" / "build.sh",
    ]
    for sub in ("p7_and_m68", "m67_exact", "m610_exact", "f3_m57_exact", "f3_cneg6_exact", "f3_f729_exact", "f3_f81_exact", "f3_s3_exact", "f3_p6_and_p7_lean", "general_lp", "f2_group_algebras", "f2_c10_exact", "f2_matmul_234", "f3_matmul_233", "f3_matmul_333"):
        for ext in ("*.py", "*.c", "*.cc", "*.json"):
            targets += sorted((REPO / "lower_bounds" / sub).glob(ext))
    for ext in ("*.c", "*.py"):
        targets += sorted((REPO / "upper_bounds").glob(ext))
    for ext in ("*.py", "*.json"):
        targets += sorted((REPO / "benchmarks").glob(ext))
    targets += sorted((REPO / "schemes" / "lifted_Z").glob("*.json"))
    for ext in ("*.py", "*.md", "*.tex"):
        targets += sorted((REPO / "paper").glob(ext))
    targets += sorted((REPO / "assets").glob("*.svg"))
    for root_doc in ("README.md", "REPRODUCE.md", "TABLE.md", "formalization.yaml", "MATH_PROTOCOL.md", "CITATION.cff", "reproduce.ipynb"):
        p_doc = REPO / root_doc
        if p_doc.is_file():
            targets.append(p_doc)
    bad = []
    for p in targets:
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for i, ln in enumerate(txt.splitlines(), 1):
            if "/home/" in ln or "/Users/" in ln:
                # Ignore docstring description line in this checker itself
                if p.name == "check_repo_consistency.py" and ("/home/..." in ln or '"/home/"' in ln):
                    continue
                bad.append((p.relative_to(REPO), i, ln.strip()[:100]))
    assert not bad, f"Hardcoded user paths found: {bad}"
    print(f"[OK 3] Zero hardcoded user paths across {len(targets)} verified source/script files.")


def _verify_manifest_file(manifest_path: Path, base_dir: Path, min_count: int) -> int:
    mtxt = manifest_path.read_text(encoding="utf-8")
    checked = 0
    for ln in mtxt.splitlines():
        m = re.match(r"^\|\s*`([^`]+)`(.*?)\|\s*`([0-9a-f]{64})`\s*\|$", ln.strip())
        if not m:
            continue
        fname, note, expected = m.group(1), m.group(2), m.group(3)
        if "not stored" in note:
            continue
        fpath = (base_dir / fname).resolve()
        assert fpath.is_file(), f"MANIFEST entry missing ({manifest_path.name}): {fname}"
        actual = sha256(fpath)
        assert actual == expected, f"SHA-256 mismatch in {manifest_path.name} for {fname}: expected {expected}, got {actual}"
        checked += 1
    assert checked >= min_count, f"Too few entries checked in {manifest_path.name}: {checked} < {min_count}"
    return checked


def check_manifest():
    c1 = _verify_manifest_file(REPO / "lower_bounds" / "p7_and_m68" / "MANIFEST.md", REPO / "lower_bounds" / "p7_and_m68", 16)
    c2 = _verify_manifest_file(REPO / "lower_bounds" / "MANIFEST_2026_11_28.md", REPO / "lower_bounds", 95)
    c3 = _verify_manifest_file(REPO / "lower_bounds" / "MANIFEST_2026_11_29.md", REPO / "lower_bounds", 50)
    c4 = _verify_manifest_file(REPO / "lower_bounds" / "MANIFEST_2026_11_30.md", REPO / "lower_bounds", 14)
    print(f"[OK 4] SHA-256 manifests verified: MANIFEST.md ({c1}) + MANIFEST_2026_11_28.md ({c2}) + MANIFEST_2026_11_29.md ({c3}) + MANIFEST_2026_11_30.md ({c4}) = {c1 + c2 + c3 + c4} artifacts.")


def check_schemes_and_p7():
    main_schemes = sorted(glob.glob(str(REPO / "schemes/F2/*.json")) + glob.glob(str(REPO / "schemes/F3/*.json")))
    extra_schemes = sorted(glob.glob(str(REPO / "schemes/F2_extra/*.json")))
    tensor_schemes = sorted(glob.glob(str(REPO / "schemes/tensors/*.json")))
    assert len(tensor_schemes) >= 31, f"Expected >= 31 tensor schemes, found {len(tensor_schemes)}"
    p1 = subprocess.run([sys.executable, "-I", str(REPO / "verify.py")] + main_schemes, capture_output=True, text=True, check=True)
    assert "105 files, 0 invalid" in p1.stdout, p1.stdout[-300:]
    p2 = subprocess.run([sys.executable, "-I", str(REPO / "verify.py")] + extra_schemes, capture_output=True, text=True, check=True)
    assert "3 files, 0 invalid" in p2.stdout, p2.stdout[-300:]
    pt = subprocess.run([sys.executable, "-I", str(REPO / "verify.py")] + tensor_schemes, capture_output=True, text=True, check=True)
    assert f"{len(tensor_schemes)} files, 0 invalid" in pt.stdout, pt.stdout[-300:]
    pts = subprocess.run([sys.executable, "-I", str(REPO / "verify.py"), "--selftest"] + tensor_schemes, capture_output=True, text=True, check=True)
    assert "schoolbook checks failed: 0" in pts.stdout, pts.stdout[-300:]
    m_rej = re.search(r"mutants rejected:\s*(\d+)\s*of\s*(\d+)", pts.stdout)
    assert m_rej and int(m_rej.group(1)) == int(m_rej.group(2)) and int(m_rej.group(2)) >= 558, pts.stdout[-300:]
    lifted_schemes = sorted(glob.glob(str(REPO / "schemes/lifted_Z/*.json")))
    pl = subprocess.run([sys.executable, "-I", str(REPO / "upper_bounds/verify_lifted_Z.py"), "--selftest"] + lifted_schemes, capture_output=True, text=True, check=True)
    assert "13 files, 0 invalid" in pl.stdout and "mutants rejected: 234 of 234" in pl.stdout, pl.stdout[-300:]
    print(f"[OK 5] verify.py passed on 105 main + 3 extra F2 + {len(tensor_schemes)} tensor schemes (selftest {m_rej.group(1)}/{m_rej.group(2)} mutants) + 13 lifted char-0 schemes (234/234 mutants).")

    p3 = subprocess.run([sys.executable, "-I", str(REPO / "lower_bounds/p7_and_m68/verify_p7_ge20_python.py")], capture_output=True, text=True, check=True)
    for tag in ("[OK 1]", "[OK 2]", "[OK 3]", "[OK 4]", "[OK 5]", "[OK 6]"):
        assert tag in p3.stdout, f"Missing {tag} in verify_p7_ge20_python.py output"
    print("[OK 6] verify_p7_ge20_python.py passed all 6 algebraic, tensor & rank-20 barrier checks.")

    p4 = subprocess.run([sys.executable, "-I", str(REPO / "paper/check_paper_integrity.py")], capture_output=True, text=True, check=True)
    assert "100% PASS" in p4.stdout, p4.stdout[-300:]
    print("[OK 7] paper/check_paper_integrity.py passed 100% (BibTeX, LaTeX, PDFs, ground truth, hygiene).")


def _split_gfm_cells(line: str):
    """Split a GFM pipe-table line into cells (GFM splits on unescaped | even inside backticks/math)."""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith("\\|"):
        s = s[:-1]
    return re.split(r"(?<!\\)\|", s)


def check_markdown_tables():
    doc_relpaths = [
        "README.md",
        "TABLE.md",
        "REPRODUCE.md",
        "paper/README.md",
        "lower_bounds/p7_and_m68/MANIFEST.md",
        "lower_bounds/MANIFEST_2026_11_28.md",
        "lower_bounds/MANIFEST_2026_11_29.md",
        "lower_bounds/MANIFEST_2026_11_30.md",
    ]
    sep_cell_re = re.compile(r"^\s*:?-{1,}:?\s*$")
    bad = []
    tables_checked = 0
    for rel in doc_relpaths:
        p = REPO / rel
        if not p.is_file():
            continue
        lines = p.read_text(encoding="utf-8").splitlines()
        in_fence = False
        i = 0
        while i < len(lines):
            ln = lines[i].strip()
            if ln.startswith("```"):
                in_fence = not in_fence
                i += 1
                continue
            if not in_fence and ln.startswith("|") and i + 1 < len(lines):
                nxt = lines[i + 1].strip()
                if nxt.startswith("|"):
                    sep_cells = _split_gfm_cells(nxt)
                    if sep_cells and all(sep_cell_re.match(c) for c in sep_cells):
                        hdr_cells = _split_gfm_cells(ln)
                        expected_cols = len(sep_cells)
                        tables_checked += 1
                        if len(hdr_cells) != expected_cols:
                            bad.append((rel, i + 1, f"header has {len(hdr_cells)} cols, separator has {expected_cols}"))
                        j = i + 2
                        while j < len(lines) and lines[j].strip().startswith("|"):
                            row_cells = _split_gfm_cells(lines[j])
                            if len(row_cells) != expected_cols:
                                bad.append((rel, j + 1, f"row has {len(row_cells)} cols, expected {expected_cols}: {lines[j].strip()[:80]}"))
                            j += 1
                        i = j
                        continue
            i += 1
    assert not bad, f"Broken GFM Markdown tables detected: {bad}"
    print(f"[OK 8] GFM Markdown table linter passed ({tables_checked} tables across {len(doc_relpaths)} documents, 0 column mismatches).")


def main():
    n_exact, max_gap, n_unver = check_tables()
    check_readme(n_exact, max_gap, n_unver)
    check_no_hardcoded_paths()
    check_manifest()
    check_schemes_and_p7()
    check_markdown_tables()
    print("\nALL CONSISTENCY CHECKS PASSED.")


if __name__ == "__main__":
    main()
