#!/usr/bin/env python3
"""
Adversarial soundness audit for F3: M(6,7)=14:
Check ALL 204 3D orbits of TH(5,6;7) at R=8 and R=9 to verify whether capu[u] <= 1 holds everywhere
(including the 24 S_4 orbits!) or if y_u >= 2 can occur on S_4!
"""
import json, os, subprocess, sys, time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0, "/tmp")
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from analyze_m57 import pg_vectors, canon_pg
from test_3d_f3cs import enum_3d_codes
from run_f3_m67_3dsat_proof import build_aut6_th, basis_3d_of_line, tensor_from_basis5, P4, idx4, F3_CS

WORK = "/tmp/f3_m67_3dsat"
auts = build_aut6_th()
lines = set()
for i in range(len(P4)):
    if P4[i][4] == 0: continue
    for j in range(len(P4)):
        if i == j: continue
        v3 = idx4[canon_pg([(P4[i][t] + P4[j][t]) % 3 for t in range(5)])]
        v4 = idx4[canon_pg([(P4[i][t] + 2 * P4[j][t]) % 3 for t in range(5)])]
        lines.add(tuple(sorted((i, j, v3, v4))))
assert len(lines) == 1080
vis = set()
rep_lines = []
for ln in sorted(lines):
    if ln in vis: continue
    rep_lines.append(ln)
    for _, _, _, dperm in auts:
        vis.add(tuple(sorted(dperm[p] for p in ln)))
assert len(rep_lines) == 204

c8_dist = Counter()
c9_dist = Counter()
c10_dist = Counter()
r9_jobs = []
for oid, ln in enumerate(rep_lines):
    T3 = tensor_from_basis5(basis_3d_of_line(ln))
    c8, _, _, _ = enum_3d_codes(T3, 8)
    c9, _, _, _ = enum_3d_codes(T3, 9)
    c10, _, _, _ = enum_3d_codes(T3, 10)
    c8_dist[len(c8)] += 1
    c9_dist[len(c9)] += 1
    c10_dist[len(c10)] += 1
    if len(c9) > 0:
        r9_jobs.append((oid, ln, c9, len(c10)))

print("ALL 204 3D orbits of TH(5,6;7):", flush=True)
print("  c8 dist :", sorted(c8_dist.items()), flush=True)
print("  c9 dist :", sorted(c9_dist.items()), flush=True)
print("  c10 dist:", sorted(c10_dist.items()), flush=True)
print(f"Solving {len(r9_jobs)} orbits with c9 > 0 at R=9...", flush=True)

def solve_r9(args):
    oid, ln, codes, n10 = args
    T3 = tensor_from_basis5(basis_3d_of_line(ln))
    tp = f"{WORK}/audit_r9_{oid}.tens"
    cp = f"{WORK}/audit_r9_{oid}.codes"
    with open(tp, "w") as f:
        f.write("3 6 7\n")
        for a in range(3):
            for b in range(6):
                f.write(" ".join(str(T3[a][b][c]) for c in range(7)) + "\n")
    with open(cp, "w") as f:
        for c in codes:
            f.write(" ".join(map(str, c)) + "\n")
    p = subprocess.run([F3_CS, tp, cp, "9", "30.0", "0", "1", "--dims", "1 2 3"], capture_output=True, text=True, check=True)
    os.remove(tp); os.remove(cp)
    sat = unsat = unk = 0
    for l in p.stdout.splitlines():
        if l.strip().startswith("{"):
            o = json.loads(l)
            if o["a"] == "SAT": sat += 1
            elif o["a"] == "UNSAT": unsat += 1
            else: unk += 1
    return oid, len(codes), n10, sat, unsat, unk

sat_orbs = []
with ProcessPoolExecutor(max_workers=20) as ex:
    for oid, n9, n10, sat, unsat, unk in ex.map(solve_r9, r9_jobs):
        if sat > 0 or unk > 0:
            sat_orbs.append((oid, n9, n10, sat, unsat, unk))
print(f"R=9 audit complete: {len(r9_jobs)} non-empty orbits checked, SAT/UNK orbits = {len(sat_orbs)}", flush=True)
for row in sat_orbs[:30]:
    print("  SAT/UNK@9:", row, flush=True)
