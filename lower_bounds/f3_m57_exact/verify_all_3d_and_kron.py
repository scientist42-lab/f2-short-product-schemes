#!/usr/bin/env python3
"""
Independently verify across ALL 18 orbits of F3: M(5,7):
1. Every 2D_kron == 8 plane is genuinely UNSAT at R=7 via direct f3_cs check over ALL valid PG(1,3) u-multisets!
2. All 40 3D slices (3x5x7) at R=8 via f3_cs -> produce certified tensors/m57_orb{oi:02d}_capu3d.txt for all 18 orbits!
Parallelized over 18 orbits using ProcessPoolExecutor.
"""
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, str(Path(__file__).resolve().parent))
from analyze_m57 import build_m57, restrict_tensor, pg_vectors, canon_pg, dot_f3, rank_f3, slice_A
from check_structure_extra import write_tensor_file
from test_3d_f3cs import restrict_3d, enum_3d_codes

OUT_DIR = str(Path(__file__).resolve().parent)
CERT_PATH = str(Path(__file__).resolve().parent / "cert_f3_m57_base.json")
_BIN_DIR = "/tmp/f2_schemata_f3m57_bins"
os.makedirs(_BIN_DIR, exist_ok=True)
F3_CS_BIN = os.path.join(_BIN_DIR, "f3_cs")
if not os.path.isfile(F3_CS_BIN):
    subprocess.run(["gcc", "-O3", "-march=native", "-o", F3_CS_BIN, os.path.join(OUT_DIR, "f3_cs.c")], check=True)

def gen_all_pg1_codes(T2, R):
    P1 = pg_vectors(2)
    rks = [rank_f3(slice_A(T2, a)) for a in P1]
    res = []
    def rec(idx, left, cur):
        if idx == 4:
            if left == 0:
                for ai, a in enumerate(P1):
                    if sum(cur[u] for u in range(4) if dot_f3(a, P1[u]) != 0) < rks[ai]:
                        return
                c = []
                for u in range(4): c.extend([u] * cur[u])
                res.append(c)
            return
        for k in range(left + 1):
            cur.append(k); rec(idx + 1, left - k, cur); cur.pop()
    rec(0, R, [])
    return res

def verify_orbit(args):
    oi, u0 = args
    t0 = time.time()
    M57 = build_m57()
    T = restrict_tensor(M57, u0)
    P3 = pg_vectors(4)

    # 1. Independently verify all 2D_kron == 8 planes at R=7 using f3_cs!
    kron_path = f"{OUT_DIR}/tensors/m57_orb{oi:02d}_kron2d.txt"
    n_kron8 = 0
    for line in open(kron_path):
        i1, i2, lb = map(int, line.split())
        if lb >= 8:
            n_kron8 += 1
            T2 = [slice_A(T, P3[i1]), slice_A(T, P3[i2])]
            codes = gen_all_pg1_codes(T2, 7)
            if codes:
                tp = f"{_BIN_DIR}/tmp_k8_o{oi}_{i1}_{i2}.tens"
                cp = f"{_BIN_DIR}/tmp_k8_o{oi}_{i1}_{i2}.codes"
                write_tensor_file(tp, T2)
                with open(cp, "w") as f:
                    for c in codes: f.write(" ".join(map(str, c)) + "\n")
                p = subprocess.run([F3_CS_BIN, tp, cp, "7", "5.0", "0", "1", "--dims", "1 2"],
                                   capture_output=True, text=True, check=True)
                os.remove(tp); os.remove(cp)
                rows = [json.loads(l) for l in p.stdout.splitlines() if l.strip().startswith("{")]
                assert len(rows) == len(codes), f"Kron8 row count mismatch on orb {oi} ({i1},{i2}): {len(rows)} != {len(codes)}"
                assert all(r["a"] == "UNSAT" for r in rows), f"Kron8 failed on orb {oi} ({i1},{i2})!"

    # 2. Solve all 40 3D slices (3x5x7) at R=8 using f3_cs!
    capu = []
    tot_3d_codes = 0
    tot_3d_nodes = 0
    n_unsat = 0
    for u_idx, u in enumerate(P3):
        T3 = restrict_3d(T, u)
        codes, _, _, _ = enum_3d_codes(T3, 8)
        if not codes:
            capu.append(1)
            n_unsat += 1
            continue
        tot_3d_codes += len(codes)
        tp = f"{_BIN_DIR}/tmp_3d_o{oi}_u{u_idx}.tens"
        cp = f"{_BIN_DIR}/tmp_3d_o{oi}_u{u_idx}.codes"
        write_tensor_file(tp, T3)
        with open(cp, "w") as f:
            for c in codes: f.write(" ".join(map(str, c)) + "\n")
        p = subprocess.run([F3_CS_BIN, tp, cp, "8", "5.0", "0", "1", "--dims", "1 2 3"],
                           capture_output=True, text=True, check=True)
        os.remove(tp); os.remove(cp)
        rows = [json.loads(l) for l in p.stdout.splitlines() if l.strip().startswith("{")]
        assert len(rows) == len(codes), f"3D row count mismatch on orb {oi} u={u_idx}: {len(rows)} != {len(codes)}"
        tot_3d_nodes += sum(r["n"] for r in rows)
        if all(r["a"] == "UNSAT" for r in rows):
            capu.append(1)
            n_unsat += 1
        else:
            capu.append(2)

    cap_path = f"{OUT_DIR}/tensors/m57_orb{oi:02d}_capu3d.txt"
    expected_cap = " ".join(map(str, capu)) + "\n"
    if os.path.isfile(cap_path):
        actual_cap = open(cap_path).read()
        assert actual_cap == expected_cap, f"capu3d mismatch on orb {oi}!"
    else:
        with open(cap_path, "w") as f:
            f.write(expected_cap)
    return oi, n_kron8, n_unsat, tot_3d_codes, tot_3d_nodes, time.time() - t0

def main():
    t0 = time.time()
    cert = json.load(open(CERT_PATH))
    jobs = [(o["orbit_id"], o["rep"]) for o in cert["orbits"]]
    with ProcessPoolExecutor(max_workers=18) as ex:
        results = list(ex.map(verify_orbit, jobs))
    for oi, nk8, nu, nc, nn, dt in results:
        print(f"Orbit {oi:2d}: 2D_kron8={nk8} VERIFIED UNSAT@7 | 3D UNSAT@8={nu}/40 (codes={nc:4d}, nodes={nn:6d}) in {dt:.2f}s")
    print(f"ALL 18 ORBITS verified in {time.time() - t0:.2f}s! Total 3D UNSAT@8 = {sum(r[2] for r in results)}/{18*40}")

if __name__ == "__main__":
    main()
