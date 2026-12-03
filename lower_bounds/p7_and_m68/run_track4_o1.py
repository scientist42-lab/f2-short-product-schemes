#!/usr/bin/env python3
"""
Track 4 (O1): Commutative-Preconditioned GL_2(F_2) Flip-Graph + Non-Commutative Breakout.
Runs:
  1. Head-to-head ablation (comm vs nc vs hybrid) from schoolbook start on T4..T8.
  2. Full attack (cold-start comm, cold-start hybrid, warm-start nc) on P7, T8, T9, T10, T11, T12, T13, T14.
  3. Independent Python verifier (all n^2 basis products) + 1-bit bug injection on every saved scheme.
"""
import json, os, subprocess, time, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
WORK = Path(os.environ.get("F2_WORK_DIR", "/tmp/f2_track4_work"))
BIN = str(WORK / "flip_comm")
HELD_DIR = str(REPO / "schemes" / "F2")
SCHEME_DIR = str(WORK / "schemes")
INIT_DIR = str(WORK / "inits")
os.makedirs(SCHEME_DIR, exist_ok=True)
os.makedirs(INIT_DIR, exist_ok=True)
if not os.path.exists(BIN):
    subprocess.run(["gcc", "-O3", "-march=native", "-pthread", str(HERE / "flip_comm.c"), "-o", BIN], check=True)

def verify_scheme_py(path, family, n):
    """Independent Python verifier checking all n^2 basis products over F2."""
    d = json.load(open(path))
    r = d["rank"]
    u, v, w = d["u"], d["v"], d["w"]
    m = (2 * n - 1) if family == "P" else n
    assert len(u) == r and len(v) == r and len(w) == r
    errs = 0
    for i in range(n):
        for j in range(n):
            for k in range(m):
                s = 0
                for t in range(r):
                    s ^= (u[t][i] & v[t][j] & w[t][k])
                if family == "T":
                    exp = 1 if (i + j == k and i + j < n) else 0
                elif family == "P":
                    exp = 1 if (i + j == k) else 0
                elif family == "C":
                    exp = 1 if ((i + j) % n == k) else 0
                else:
                    raise ValueError(family)
                if s != exp:
                    errs += 1
    return errs, r

def verify_bug_injection_py(path, family, n):
    """1-bit bug injection: flip 1 bit of w[0] where u[0],v[0] are nonzero; must fail!"""
    d = json.load(open(path))
    u, v, w = d["u"], d["v"], [row[:] for row in d["w"]]
    r = d["rank"]
    m = (2 * n - 1) if family == "P" else n
    # Pick first term with nonzero u and v
    t0 = next(t for t in range(r) if any(u[t]) and any(v[t]))
    w[t0][0] ^= 1
    errs = 0
    for i in range(n):
        for j in range(n):
            s = 0
            for t in range(r):
                s ^= (u[t][i] & v[t][j] & w[t][0])
            exp = 1 if (i + j == 0) else 0
            if s != exp:
                errs += 1
    return errs > 0

def json_to_init(json_path, init_path, lift_from_n=None, lift_to_n=None):
    """Convert scheme JSON to flip_comm --init format (r then u v w masks).
       Optionally lift T_{n-1} to T_n by adding the n degree-(n-1) terms."""
    d = json.load(open(json_path))
    u, v, w = d["u"], d["v"], d["w"]
    rows = []
    for ur, vr, wr in zip(u, v, w):
        um = sum(b << i for i, b in enumerate(ur))
        vm = sum(b << i for i, b in enumerate(vr))
        wm = sum(b << i for i, b in enumerate(wr))
        if um and vm and wm:
            rows.append((um, vm, wm))
    if lift_from_n is not None and lift_to_n is not None:
        for deg in range(lift_from_n, lift_to_n):
            for i in range(deg + 1):
                j = deg - i
                rows.append((1 << i, 1 << j, 1 << deg))
    with open(init_path, "w") as f:
        f.write(f"{len(rows)}\n")
        for um, vm, wm in rows:
            f.write(f"{um} {vm} {wm}\n")
    return len(rows)

def run_flip(family, n, mode, sec, threads=28, steps=5000000, init_path=None, out_path=None, seed=20261127):
    cmd = [BIN, family, str(n), "--mode", mode, "--sec", str(sec),
           "--threads", str(threads), "--steps", str(steps), "--seed", str(seed)]
    if init_path: cmd += ["--init", init_path]
    if out_path: cmd += ["--out", out_path]
    p = subprocess.run(cmd, capture_output=True, text=True, check=True)
    line = p.stdout.strip().splitlines()[-1]
    res = json.loads(line)
    if out_path and os.path.exists(out_path):
        errs, rk = verify_scheme_py(out_path, family, n)
        inj = verify_bug_injection_py(out_path, family, n)
        assert errs == 0 and rk == res["min_r"] and inj, f"Verification failed on {out_path}: errs={errs} rk={rk} inj={inj}"
        res["py_verified"] = True
        res["bug_inj_caught"] = inj
    return res

def main():
    results = {"ablation": [], "targets": []}
    print("=== PART 1: Head-to-Head Ablation (comm vs nc vs hybrid, cold schoolbook start, 28 threads) ===")
    for fam, n, sec in [("T", 4, 1.0), ("T", 5, 1.5), ("T", 6, 2.0), ("T", 7, 3.0), ("T", 8, 4.0), ("P", 6, 3.0)]:
        row = {"target": f"{fam}{n}", "sec": sec}
        for mode in ["comm", "nc", "hybrid"]:
            outp = f"{SCHEME_DIR}/abl_{fam}{n}_{mode}.json"
            r = run_flip(fam, n, mode, sec=sec, threads=28, out_path=outp)
            row[mode] = {"min_r": r["min_r"], "avg_r": r["avg_r"], "steps": r["steps"]}
        results["ablation"].append(row)
        print(f"  {fam}{n} ({sec}s): comm={row['comm']['min_r']} (avg {row['comm']['avg_r']:.2f}) | "
              f"nc={row['nc']['min_r']} (avg {row['nc']['avg_r']:.2f}) | "
              f"hybrid={row['hybrid']['min_r']} (avg {row['hybrid']['avg_r']:.2f})", flush=True)

    print("\n=== PART 2: Main Attack Targets (P7, T8..T14) ===", flush=True)
    # Prepare warm-start inits from verified held schemes
    warm_map = {}
    for name, fname in [("P7", "P7_r22.json"), ("T8", "T8_r22.json"), ("T9", "T9_r25.json"),
                        ("T10", "T10_r30.json"), ("T11", "T11_r34.json")]:
        src = f"{HELD_DIR}/{fname}"
        if os.path.exists(src):
            ip = f"{INIT_DIR}/{name}_held.txt"
            json_to_init(src, ip)
            warm_map[name] = ip

    # Attack P7, T8, T9, T10, T11 first (both cold hybrid and warm nc!)
    attack_plan = [
        ("P", 7, 22, 15.0, 20.0),
        ("T", 8, 22, 10.0, 15.0),
        ("T", 9, 25, 15.0, 25.0),
        ("T", 10, 30, 20.0, 25.0),
        ("T", 11, 34, 20.0, 25.0),
    ]
    best_json_for = {}
    for fam, n, held_r, sec_cold, sec_warm in attack_plan:
        tname = f"{fam}{n}"
        rec = {"target": tname, "held_r": held_r, "runs": []}
        # Cold comm
        out_c = f"{SCHEME_DIR}/{tname}_comm.json"
        rc = run_flip(fam, n, "comm", sec=sec_cold * 0.5, threads=28, out_path=out_c, seed=101 + n)
        rec["runs"].append({"tag": "cold_comm", **rc})
        # Cold hybrid
        out_h = f"{SCHEME_DIR}/{tname}_hybrid.json"
        rh = run_flip(fam, n, "hybrid", sec=sec_cold, threads=28, out_path=out_h, seed=202 + n)
        rec["runs"].append({"tag": "cold_hybrid", **rh})
        best_r = min(rc["min_r"], rh["min_r"])
        best_p = out_c if rc["min_r"] <= rh["min_r"] else out_h
        # Warm nc from held (if available)
        if tname in warm_map:
            out_w = f"{SCHEME_DIR}/{tname}_warm_nc.json"
            rw = run_flip(fam, n, "nc", sec=sec_warm, threads=28, init_path=warm_map[tname], out_path=out_w, seed=303 + n)
            rec["runs"].append({"tag": "warm_nc", **rw})
            if rw["min_r"] < best_r:
                best_r = rw["min_r"]; best_p = out_w
            # Second seed warm nc!
            out_w2 = f"{SCHEME_DIR}/{tname}_warm_nc2.json"
            rw2 = run_flip(fam, n, "nc", sec=sec_warm, threads=28, init_path=warm_map[tname], out_path=out_w2, seed=404 + n)
            rec["runs"].append({"tag": "warm_nc2", **rw2})
            if rw2["min_r"] < best_r:
                best_r = rw2["min_r"]; best_p = out_w2
        # Copy best to canonical path
        final_p = f"{SCHEME_DIR}/{tname}_r{best_r}.json"
        if best_p != final_p:
            with open(best_p) as fi, open(final_p, "w") as fo: fo.write(fi.read())
        errs, rk = verify_scheme_py(final_p, fam, n)
        assert errs == 0 and rk == best_r
        rec["best_r"] = best_r
        rec["best_file"] = final_p
        best_json_for[tname] = final_p
        results["targets"].append(rec)
        print(f"  {tname} (held={held_r}): cold_comm={rc['min_r']} cold_hybrid={rh['min_r']} "
              f"best={best_r} {'<-- IMPROVED!' if best_r < held_r else ''}", flush=True)

    # Now T12, T13, T14: cold comm + cold hybrid + iteratively lifted warm-start from T_{n-1}!
    prev_json = best_json_for.get("T11", f"{HELD_DIR}/T11_r34.json")
    for n, sec_cold, sec_warm in [(12, 20.0, 25.0), (13, 25.0, 25.0), (14, 25.0, 25.0)]:
        tname = f"T{n}"
        rec = {"target": tname, "held_r": None, "runs": []}
        out_c = f"{SCHEME_DIR}/{tname}_comm.json"
        rc = run_flip("T", n, "comm", sec=sec_cold * 0.6, threads=28, out_path=out_c, seed=505 + n)
        rec["runs"].append({"tag": "cold_comm", **rc})
        out_h = f"{SCHEME_DIR}/{tname}_hybrid.json"
        rh = run_flip("T", n, "hybrid", sec=sec_cold, threads=28, out_path=out_h, seed=606 + n)
        rec["runs"].append({"tag": "cold_hybrid", **rh})
        # Lift T_{n-1} -> T_n and run nc!
        ip = f"{INIT_DIR}/{tname}_lifted.txt"
        lift_r = json_to_init(prev_json, ip, lift_from_n=n - 1, lift_to_n=n)
        out_w = f"{SCHEME_DIR}/{tname}_lifted_nc.json"
        rw = run_flip("T", n, "nc", sec=sec_warm, threads=28, init_path=ip, out_path=out_w, seed=707 + n)
        rec["runs"].append({"tag": f"lifted_nc(start={lift_r})", **rw})
        best_r, best_p = min([(rc["min_r"], out_c), (rh["min_r"], out_h), (rw["min_r"], out_w)], key=lambda x: x[0])
        final_p = f"{SCHEME_DIR}/{tname}_r{best_r}.json"
        with open(best_p) as fi, open(final_p, "w") as fo: fo.write(fi.read())
        errs, rk = verify_scheme_py(final_p, "T", n)
        assert errs == 0 and rk == best_r
        rec["best_r"] = best_r
        rec["best_file"] = final_p
        prev_json = final_p
        results["targets"].append(rec)
        print(f"  {tname}: cold_comm={rc['min_r']} cold_hybrid={rh['min_r']} lifted_nc={rw['min_r']} -> BEST={best_r} (py verified!)", flush=True)

    out_json = WORK / "track4_o1_results.json"
    with open(out_json, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved all results to {out_json}!")

if __name__ == "__main__":
    main()
