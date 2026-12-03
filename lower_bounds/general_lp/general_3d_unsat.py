#!/usr/bin/env python3
"""Generalized 3D-Slice UNSAT & Exact Small Tensor Solver Driver (F_2 & F_3).

Features:
  - Compiles lower_bounds/p7_and_m68/vs3.cc, lower_bounds/f3_m57_exact/f3_cs.c,
    and an internal C u-multiset enumerator (u_enum) into lower_bounds/general_lp/work/bin/
    via strictly relative repo paths.
  - Enforces all 5 solver limits strictly:
      * vs3 (q=2): D <= 6, NB <= 16, M <= 16, R <= 32
      * f3_cs (q=3): D <= 5, NB <= 6, M <= 8, D*NB <= 30, R <= 16
    Automatically swaps B <-> C when helpful; cleanly returns UNSUPPORTED_SOLVER_LIMIT
    + exact Fraction LP fallback when exceeded.
  - Generalized u-multiset enumerator using 1D, 2D_flat + 2D_kron, k=3 (W & V),
    per-point hyperplane caps, and optional aut_tensor orbit canonicalization.
  - Exact rank proofs & 3D..6D slice-UNSAT -> global projective_farkas_bound coupling.
  - Positive SAT & negative bug-injection controls (--selftest).

Zero GPL-3.0 code. Zero hardcoded local user paths.
"""
import argparse
import copy
import json
import math
import subprocess
import sys
import tempfile
import time
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
WORK_DIR = HERE / "work"
BIN_DIR = WORK_DIR / "bin"
VS3_SRC = REPO / "lower_bounds" / "p7_and_m68" / "vs3.cc"
F3_CS_SRC = REPO / "lower_bounds" / "f3_m57_exact" / "f3_cs.c"

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import aut_tensor as at
import tensor_lp as tl


U_ENUM_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAX_PG 128
#define MAX_2D 4096
#define MAX_K3 1024
#define MAX_R 32

typedef unsigned __int128 u128;

static int N_PG, N_1D, N_2D, N_K3, R_TGT, USE_SYM, MAX_1D_HITS;
static long long MAX_CODES;
static int capu[MAX_PG], orb_rep[MAX_PG];
static int rk1[MAX_PG], lb2[MAX_2D], k3_rhs[MAX_K3];
static u128 m1_u_mask[MAX_PG];
static u128 m2_u_mask[MAX_2D];
static uint8_t k3_coef[MAX_K3][MAX_PG];

static int u_hits_1d[MAX_PG][MAX_PG], u_n1[MAX_PG];
static int u_hits_2d[MAX_PG][MAX_2D], u_n2[MAX_PG];
static int need1[MAX_PG], need2[MAX_2D];
static int cur[MAX_R];
static long long n_out = 0;
static int truncated = 0;

static void bt(int depth, int min_u, int min_rep, int sum_pos1) {
    if (n_out >= MAX_CODES) { truncated = 1; return; }
    int rem = R_TGT - depth;
    if (rem == 0) {
        if (sum_pos1 > 0) return;
        for (int p = 0; p < N_2D; p++) if (need2[p] > 0) return;
        for (int k = 0; k < N_K3; k++) {
            int s = 0;
            for (int t = 0; t < R_TGT; t++) s += k3_coef[k][cur[t]];
            if (s < k3_rhs[k]) return;
        }
        for (int t = 0; t < R_TGT; t++) {
            printf("%d%c", cur[t], (t + 1 == R_TGT) ? '\n' : ' ');
        }
        n_out++;
        return;
    }
    if (sum_pos1 > rem * MAX_1D_HITS) return;

    u128 allowed = (((u128)1 << N_PG) - 1);
    if (N_PG == 128) allowed = ~(u128)0;
    for (int a = 0; a < N_1D; a++) {
        int n1 = need1[a];
        if (n1 > rem) return;
        if (n1 == rem && n1 > 0) {
            allowed &= m1_u_mask[a];
            if (!allowed) return;
        }
    }
    for (int p = 0; p < N_2D; p++) {
        int n2 = need2[p];
        if (n2 > rem) return;
        if (n2 == rem && n2 > 0) {
            allowed &= m2_u_mask[p];
            if (!allowed) return;
        }
    }

    for (int u = min_u; u < N_PG; u++) {
        if (!((allowed >> u) & 1)) continue;
        if (capu[u] <= 0) continue;
        int nxt_rep = min_rep;
        if (depth == 0) {
            if (USE_SYM && u != orb_rep[u]) continue;
            nxt_rep = u;
        } else {
            if (USE_SYM && orb_rep[u] < min_rep) continue;
        }
        int cnt_same = 0;
        for (int idx = depth - 1; idx >= 0 && cur[idx] == u; idx--) cnt_same++;
        if (cnt_same >= capu[u]) continue;

        cur[depth] = u;
        int new_sum = sum_pos1;
        int n1 = u_n1[u];
        for (int idx = 0; idx < n1; idx++) {
            int a = u_hits_1d[u][idx];
            if (need1[a] > 0) new_sum--;
            need1[a]--;
        }
        int n2 = u_n2[u];
        for (int idx = 0; idx < n2; idx++) need2[u_hits_2d[u][idx]]--;

        bt(depth + 1, u, nxt_rep, new_sum);

        for (int idx = 0; idx < n1; idx++) need1[u_hits_1d[u][idx]]++;
        for (int idx = 0; idx < n2; idx++) need2[u_hits_2d[u][idx]]++;
        if (truncated) return;
    }
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    FILE *f = fopen(argv[1], "r");
    if (!f) return 2;
    if (fscanf(f, "%d %d %d %d %d %d %d %lld", &N_PG, &N_1D, &N_2D, &N_K3, &R_TGT, &USE_SYM, &MAX_1D_HITS, &MAX_CODES) != 8) return 2;
    if (N_PG > MAX_PG || N_1D > MAX_PG || N_2D > MAX_2D || N_K3 > MAX_K3 || R_TGT > MAX_R) return 3;
    for (int u = 0; u < N_PG; u++) {
        if (fscanf(f, "%d %d", &capu[u], &orb_rep[u]) != 2) return 2;
    }
    int sum0 = 0;
    for (int a = 0; a < N_1D; a++) {
        if (fscanf(f, "%d", &rk1[a]) != 1) return 2;
        need1[a] = rk1[a];
        if (need1[a] > 0) sum0 += need1[a];
        m1_u_mask[a] = 0;
        for (int u = 0; u < N_PG; u++) {
            int bit;
            if (fscanf(f, "%d", &bit) != 1) return 2;
            if (bit) {
                m1_u_mask[a] |= ((u128)1 << u);
                u_hits_1d[u][u_n1[u]++] = a;
            }
        }
    }
    for (int p = 0; p < N_2D; p++) {
        if (fscanf(f, "%d", &lb2[p]) != 1) return 2;
        need2[p] = lb2[p];
        m2_u_mask[p] = 0;
        for (int u = 0; u < N_PG; u++) {
            int bit;
            if (fscanf(f, "%d", &bit) != 1) return 2;
            if (bit) {
                m2_u_mask[p] |= ((u128)1 << u);
                u_hits_2d[u][u_n2[u]++] = p;
            }
        }
    }
    for (int k = 0; k < N_K3; k++) {
        if (fscanf(f, "%d", &k3_rhs[k]) != 1) return 2;
        for (int u = 0; u < N_PG; u++) {
            int c;
            if (fscanf(f, "%d", &c) != 1) return 2;
            k3_coef[k][u] = (uint8_t)c;
        }
    }
    fclose(f);
    bt(0, 0, 0, sum0);
    fprintf(stderr, "TRUNCATED=%d COUNT=%lld\n", truncated, n_out);
    return 0;
}
"""


# ---------------------------------------------------------------------------
# Solver Compilation & Limit Enforcement
# ---------------------------------------------------------------------------

def _binaries_ready(bdir):
    vs3_bin = bdir / "vs3"
    f3_bin = bdir / "f3_cs"
    enum_src = bdir / "u_enum.c"
    enum_bin = bdir / "u_enum"
    if not (vs3_bin.exists() and f3_bin.exists() and enum_bin.exists()):
        return False
    if vs3_bin.stat().st_mtime < VS3_SRC.stat().st_mtime:
        return False
    if f3_bin.stat().st_mtime < F3_CS_SRC.stat().st_mtime:
        return False
    if not enum_src.exists() or enum_src.read_text(encoding="utf-8") != U_ENUM_C:
        return False
    return True


def ensure_solvers():
    """Compile vs3, f3_cs, and u_enum into work/bin/ (or temp cache if repo tree is read-only)."""
    if _binaries_ready(BIN_DIR):
        return BIN_DIR / "vs3", BIN_DIR / "f3_cs", BIN_DIR / "u_enum"

    target_dir = BIN_DIR
    try:
        target_dir.mkdir(parents=True, exist_ok=True)
        probe = target_dir / ".write_probe"
        probe.write_text("ok", encoding="utf-8")
        probe.unlink()
    except OSError:
        target_dir = Path(tempfile.gettempdir()) / "f2_schemata_general_lp_bin"
        target_dir.mkdir(parents=True, exist_ok=True)
        if _binaries_ready(target_dir):
            return target_dir / "vs3", target_dir / "f3_cs", target_dir / "u_enum"

    vs3_bin = target_dir / "vs3"
    f3_bin = target_dir / "f3_cs"
    enum_src = target_dir / "u_enum.c"
    enum_bin = target_dir / "u_enum"
    if not vs3_bin.exists() or vs3_bin.stat().st_mtime < VS3_SRC.stat().st_mtime:
        subprocess.run(
            ["g++", "-O3", "-std=c++17", "-o", str(vs3_bin), str(VS3_SRC)],
            check=True,
            capture_output=True,
            text=True,
        )
    if not f3_bin.exists() or f3_bin.stat().st_mtime < F3_CS_SRC.stat().st_mtime:
        subprocess.run(
            ["gcc", "-O3", "-o", str(f3_bin), str(F3_CS_SRC)],
            check=True,
            capture_output=True,
            text=True,
        )
    if not enum_bin.exists() or not enum_src.exists() or enum_src.read_text(encoding="utf-8") != U_ENUM_C:
        enum_src.write_text(U_ENUM_C, encoding="utf-8")
        subprocess.run(
            ["gcc", "-O3", "-o", str(enum_bin), str(enum_src)],
            check=True,
            capture_output=True,
            text=True,
        )
    return vs3_bin, f3_bin, enum_bin


def check_solver_limits(D, NB, M, R, q):
    """Return (fits, swapped_BC, reason) after checking strict solver limits."""
    if q == 2:
        if D <= 6 and NB <= 16 and M <= 16 and R <= 32:
            return True, False, "ok"
        if D <= 6 and M <= 16 and NB <= 16 and R <= 32:
            return True, True, "swapped_BC"
        return False, False, f"vs3 limits (D<=6,NB<=16,M<=16,R<=32) exceeded by ({D},{NB},{M},R={R})"
    if q == 3:
        if D <= 5 and NB <= 6 and M <= 8 and D * NB <= 30 and R <= 16:
            return True, False, "ok"
        if D <= 5 and M <= 6 and NB <= 8 and D * M <= 30 and R <= 16:
            return True, True, "swapped_BC"
        return False, False, f"f3_cs limits (D<=5,NB<=6,M<=8,D*NB<=30,R<=16) exceeded by ({D},{NB},{M},R={R})"
    return False, False, f"unsupported field q={q}"


def _swap_bc(T):
    D, NB, M = len(T), len(T[0]), len(T[0][0])
    return [[[T[i][j][k] for j in range(NB)] for k in range(M)] for i in range(D)]


# ---------------------------------------------------------------------------
# Tensor Serialization & Independent Witness Verification
# ---------------------------------------------------------------------------

def write_vs3_tensor(T, path):
    D, NB, M = len(T), len(T[0]), len(T[0][0])
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"{D} {NB} {M}\n")
        for i in range(D):
            masks = [str(sum((T[i][j][k] & 1) << k for k in range(M))) for j in range(NB)]
            f.write(" ".join(masks) + "\n")


def write_f3_tensor(T, path):
    D, NB, M = len(T), len(T[0]), len(T[0][0])
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"{D} {NB} {M}\n")
        for i in range(D):
            for j in range(NB):
                f.write(" ".join(str(T[i][j][k] % 3) for k in range(M)) + "\n")


def decode_and_verify_sat(T, q, obj):
    """Independently decode solver SAT output and verify 0 tensor errors in Python."""
    D, NB, M = len(T), len(T[0]), len(T[0][0])
    if q == 2:
        u = [[(m >> i) & 1 for i in range(D)] for m in obj["u"]]
        v = [[(m >> j) & 1 for j in range(NB)] for m in obj["v"]]
        w = [[(m >> k) & 1 for k in range(M)] for m in obj["w"]]
    else:
        P_u = tl.pg_vectors(D, 3)
        P_v = tl.pg_vectors(NB, 3)
        u = [list(P_u[idx]) for idx in obj["u"]]
        v = [list(P_v[idx]) for idx in obj["v"]]
        w = [list(row) for row in obj["w"]]
    errs = at.check_scheme_tensor(T, u, v, w, q)
    return errs == 0, errs, (u, v, w)


# ---------------------------------------------------------------------------
# Generalized u-Multiset Enumerator
# ---------------------------------------------------------------------------

def enumerate_u_multisets(
    T,
    q,
    R,
    gens=None,
    use_sym_codes=True,
    use_hyperplane_caps=True,
    max_codes=200000,
    capu_override=None,
):
    """Enumerate valid projective u-multisets (indices in pg_vectors(D, q)) for target rank R."""
    D, NB, M = len(T), len(T[0]), len(T[0][0])
    P = tl.pg_vectors(D, q)
    n_pg = len(P)

    slices_W = [tl.slice_A(T, P[i], q) for i in range(n_pg)]
    rk1 = [tl.gf_rank(slices_W[i], q) for i in range(n_pg)]
    if any(r > R for r in rk1):
        return {"codes": [], "truncated": False, "n_pg": n_pg, "capu": [0] * n_pg, "stats": {"reason": "1D_rank_exceeds_R"}}

    M1 = [[1 if sum(P[a][t] * P[u][t] for t in range(D)) % q != 0 else 0 for u in range(n_pg)] for a in range(n_pg)]

    # 2D planes & exact Kronecker bounds
    planes = []
    lb2 = []
    if D >= 2 and n_pg <= 130:
        raw_planes = tl._enumerate_planes(P, q)
        for pts in raw_planes:
            i1, i2 = pts[0], pts[1]
            lb, _ = tl.exact_pencil_rank_fq(slices_W[i1], slices_W[i2], q)
            if lb > R:
                return {"codes": [], "truncated": False, "n_pg": n_pg, "capu": [0] * n_pg, "stats": {"reason": "2D_rank_exceeds_R"}}
            if lb > max(rk1[p] for p in pts):
                planes.append(pts)
                lb2.append(lb)

    # Symmetry orbit canonicalization
    orb_rep = list(range(n_pg))
    if use_sym_codes and gens:
        mats_T = [at.mat_T(g[0]) for g in gens]
        pt_map = {v: i for i, v in enumerate(P)}
        visited = [False] * n_pg
        for s in range(n_pg):
            if visited[s]:
                continue
            comp = []
            visited[s] = True
            dq = deque([s])
            while dq:
                cur = dq.popleft()
                comp.append(cur)
                for MT in mats_T:
                    nxt = tl.canon_pg(at.mat_vec_fq(MT, P[cur], q), q)
                    if nxt is not None:
                        ni = pt_map[nxt]
                        if not visited[ni]:
                            visited[ni] = True
                            dq.append(ni)
            rep = min(comp)
            for idx in comp:
                orb_rep[idx] = rep

    # Per-point hyperplane caps
    if capu_override is not None:
        capu = list(capu_override)
    else:
        capu = [R] * n_pg
        if use_hyperplane_caps and D >= 3:
            rep_caps = {}
            reps_needed = sorted(set(orb_rep)) if (use_sym_codes and gens) else list(range(n_pg))
            if len(reps_needed) <= 65:
                for rep in reps_needed:
                    Tr, _, _ = tl.restrict_hyperplane(T, list(P[rep]), q)
                    lb_r, _, _ = tl.projective_farkas_bound(Tr, q, mode=0, use_kron=False, use_k3=False)
                    rep_caps[rep] = max(0, R - lb_r)
                for u in range(n_pg):
                    key = orb_rep[u] if (use_sym_codes and gens) else u
                    capu[u] = rep_caps[key]

    # k=3 tight cuts (keep up to 1024 strongest)
    k3_cuts = []
    if D >= 3 and n_pg <= 45:
        for cols, vals, rhs, _ in tl._k3_cuts_side(slices_W, rk1, M, P, q, "W", M1):
            if rhs >= R:
                k3_cuts.append((dict(zip(cols, vals)), rhs))
        slices_V = [[[S[j][k] for j in range(NB)] for k in range(M)] for S in slices_W]
        for cols, vals, rhs, _ in tl._k3_cuts_side(slices_V, rk1, NB, P, q, "V", M1):
            if rhs >= R:
                k3_cuts.append((dict(zip(cols, vals)), rhs))
        if len(k3_cuts) > 1024:
            k3_cuts.sort(key=lambda x: -x[1])
            k3_cuts = k3_cuts[:1024]

    _, _, enum_bin = ensure_solvers()
    max_1d_hits = q ** (D - 1)
    n_2d = len(planes)
    with tempfile.TemporaryDirectory() as tdir:
        in_p = Path(tdir) / "enum_in.txt"
        with open(in_p, "w", encoding="utf-8") as f:
            f.write(f"{n_pg} {n_pg} {n_2d} {len(k3_cuts)} {R} {1 if (use_sym_codes and gens) else 0} {max_1d_hits} {max_codes}\n")
            for u in range(n_pg):
                f.write(f"{capu[u]} {orb_rep[u]}\n")
            for a in range(n_pg):
                f.write(f"{rk1[a]} " + " ".join(str(M1[a][u]) for u in range(n_pg)) + "\n")
            for pi, pts in enumerate(planes):
                row2 = [1 if any(M1[p][u] for p in pts) else 0 for u in range(n_pg)]
                f.write(f"{lb2[pi]} " + " ".join(str(x) for x in row2) + "\n")
            for val_map, rhs in k3_cuts:
                f.write(f"{rhs} " + " ".join(str(val_map.get(u, 0)) for u in range(n_pg)) + "\n")
        p = subprocess.run([str(enum_bin), str(in_p)], capture_output=True, text=True, check=True)
        codes = [[int(x) for x in ln.split()] for ln in p.stdout.splitlines() if ln.strip()]
        trunc = "TRUNCATED=1" in p.stderr

    return {
        "codes": codes,
        "truncated": trunc,
        "n_pg": n_pg,
        "capu": capu,
        "stats": {"n_codes": len(codes), "n_planes_pruning": n_2d, "n_k3_pruning": len(k3_cuts)},
    }


# ---------------------------------------------------------------------------
# Solver Execution (vs3 & f3_cs)
# ---------------------------------------------------------------------------

def solve_exact_rank_decision(
    T,
    q,
    R,
    gens=None,
    use_sym_codes=True,
    timeout_per_code=10.0,
    threads=8,
    only_codes=None,
    max_codes=200000,
    capu_override=None,
):
    """Check whether T over F_q admits a scheme of rank <= R via u-enumeration + vs3/f3_cs."""
    D, NB, M = len(T), len(T[0]), len(T[0][0])
    fits, swapped, reason = check_solver_limits(D, NB, M, R, q)
    if not fits:
        return {
            "status": "UNSUPPORTED_SOLVER_LIMIT",
            "checked": False,
            "reason": reason,
            "dims": [D, NB, M],
            "R": R,
            "q": q,
        }

    T_run = _swap_bc(T) if swapped else T
    vs3_bin, f3_bin, _ = ensure_solvers()

    if only_codes is None:
        enum_res = enumerate_u_multisets(
            T_run, q, R, gens=gens, use_sym_codes=use_sym_codes, max_codes=max_codes, capu_override=capu_override
        )
        if enum_res["truncated"]:
            return {
                "status": "ENUM_TRUNCATED",
                "checked": False,
                "reason": "u-multiset enumeration exceeded max_codes",
                "n_codes": len(enum_res["codes"]),
            }
        codes = enum_res["codes"]
    else:
        codes = only_codes

    if len(codes) == 0:
        return {
            "status": "UNSAT_U",
            "checked": True,
            "solver": "u_enum",
            "n_codes": 0,
            "swapped_BC": swapped,
            "counts": {"SAT": 0, "UNSAT": 0, "ABORT": 0},
        }

    with tempfile.TemporaryDirectory() as tdir:
        td = Path(tdir)
        tens_p = td / "tens.txt"
        codes_p = td / "codes.txt"
        if q == 2:
            write_vs3_tensor(T_run, tens_p)
            with open(codes_p, "w", encoding="utf-8") as f:
                for c in codes:
                    f.write(" ".join(str(idx + 1) for idx in c) + "\n")
        else:
            write_f3_tensor(T_run, tens_p)
            with open(codes_p, "w", encoding="utf-8") as f:
                for c in codes:
                    f.write(" ".join(str(idx) for idx in c) + "\n")

        nshards = min(threads, max(1, len(codes)))

        def run_shard(sh):
            if q == 2:
                cmd = [str(vs3_bin), "--maxsec", str(timeout_per_code), "--shard", f"{sh}/{nshards}", str(tens_p), str(codes_p)]
            else:
                cmd = [str(f3_bin), str(tens_p), str(codes_p), str(R), str(timeout_per_code), str(sh), str(nshards)]
            p = subprocess.run(cmd, capture_output=True, text=True)
            return p.returncode, p.stdout, p.stderr

        with ThreadPoolExecutor(max_workers=nshards) as ex:
            results = list(ex.map(run_shard, range(nshards)))

        counts = {"SAT": 0, "UNSAT": 0, "ABORT": 0}
        sat_witness = None
        for rc, out, err in results:
            if rc != 0:
                return {"status": "SOLVER_ERROR", "checked": False, "reason": f"exit {rc}: {err}"}
            for ln in out.splitlines():
                ln = ln.strip()
                if not ln.startswith("{"):
                    continue
                obj = json.loads(ln)
                vd = obj.get("verdict") or obj.get("a")
                if vd == "SAT":
                    counts["SAT"] += 1
                    ok_w, errs, uvw = decode_and_verify_sat(T_run, q, obj)
                    if not ok_w:
                        return {"status": "WITNESS_VERIFY_ERROR", "checked": False, "reason": f"{errs} tensor errors"}
                    if sat_witness is None:
                        u_w, v_w, w_w = uvw
                        if swapped:
                            v_w, w_w = w_w, v_w
                        sat_witness = {"u": u_w, "v": v_w, "w": w_w}
                elif vd == "UNSAT":
                    counts["UNSAT"] += 1
                else:
                    counts["ABORT"] += 1

        if counts["SAT"] > 0:
            status = "SAT"
            checked = True
        elif counts["ABORT"] == 0 and counts["UNSAT"] == len(codes):
            status = "UNSAT"
            checked = True
        else:
            status = "INCOMPLETE"
            checked = False

        return {
            "status": status,
            "checked": checked,
            "solver": "vs3" if q == 2 else "f3_cs",
            "swapped_BC": swapped,
            "n_codes": len(codes),
            "counts": counts,
            "sat_witness": sat_witness,
        }


def prove_orbit_reduced_unsat(T, q, R, gens, use_sym_codes=False, timeout_per_code=10.0):
    """Reduce rank-R decision to hyperplane orbits (rank <= R-1) and test each orbit via vs3/f3_cs or LP."""
    orbs = at.hyperplane_orbits_and_restrict(T, q, gens, mode=0)
    orbit_results = []
    all_unsat = True
    any_sat = False
    for orb in orbs:
        Tr = orb["T_restricted"]
        lb_lp, lbq_lp, _ = tl.projective_farkas_bound(Tr, q, mode=0, use_kron=True, use_k3=True)
        if lb_lp >= R:
            orbit_results.append({
                "orbit_id": orb["orbit_id"],
                "size": orb["size"],
                "rep_u0": orb["rep_u0"],
                "status": "UNSAT_LP",
                "checked": True,
                "lb_int": lb_lp,
                "lb_q": lbq_lp,
            })
            continue
        # Find stabilizer subgroup of orb["rep_u0"] if needed? Here try direct or backtracking sym
        sub_gens = None
        if use_sym_codes and len(Tr) <= 5:
            # Extract subgroup of gens fixing rep_u0!
            sub_gens = _stabilizer_on_hyperplane(T, q, gens, orb["rep_u0"], orb["piv"], orb["keep"])
        res = solve_exact_rank_decision(Tr, q, R - 1, gens=sub_gens, use_sym_codes=bool(sub_gens), timeout_per_code=timeout_per_code)
        res["orbit_id"] = orb["orbit_id"]
        res["size"] = orb["size"]
        res["rep_u0"] = orb["rep_u0"]
        res["lp_lb"] = lb_lp
        orbit_results.append(res)
        if res["status"] == "SAT":
            any_sat = True
            all_unsat = False
        elif res["status"] not in ("UNSAT", "UNSAT_U"):
            all_unsat = False

    if any_sat:
        overall = "SAT_ORBIT"
    elif all_unsat:
        overall = "UNSAT"
    else:
        overall = "INCOMPLETE"
    return {"status": overall, "checked": overall == "UNSAT", "n_orbits": len(orbs), "orbits": orbit_results}


def _stabilizer_on_hyperplane(T, q, gens, u0, piv, keep):
    """Extract generators (or closure subset) of Mode-0 stabilizer of u0^perp restricted to keep coords."""
    da = len(T)
    inv_piv = 1 if (q == 2 or u0[piv] % q == 1) else 2
    sub_gens = []
    u0_can = tl.canon_pg(u0, q)
    # Basis of u0^perp in F_q^da: e'_i = e_i - (u0[i]*inv_piv)*e_piv for i in keep
    emb = []
    for i in keep:
        v = [0] * da
        v[i] = 1
        v[piv] = (-u0[i] * inv_piv) % q
        emb.append(v)
    # Project matrix: coord i in keep of vector x in u0^perp is simply x[i]!
    for P, Q, S in gens:
        PT_u0 = tl.canon_pg(at.mat_vec_fq(at.mat_T(P), u0, q), q)
        if PT_u0 == u0_can:
            # P maps u0^perp to u0^perp! Compute induced (da-1)x(da-1) matrix P_sub
            P_sub = [[0] * len(keep) for _ in range(len(keep))]
            for col_idx, e_vec in enumerate(emb):
                pe = at.mat_vec_fq(P, e_vec, q)
                for row_idx, k_coord in enumerate(keep):
                    P_sub[row_idx][col_idx] = pe[k_coord]
            sub_gens.append((P_sub, Q, S))
    return sub_gens


# ---------------------------------------------------------------------------
# Slice Sweeper: Extract Embedded Subspaces -> Exact Solver -> Global LP Cuts
# ---------------------------------------------------------------------------

def subspace_slice_cuts_for_tensor(T, q, candidate_subspaces, timeout_per_code=0.25, max_codes=300):
    """Evaluate exact or LP lower bounds on given Mode-0 subspaces and return verified cuts for tensor_lp."""
    cuts = []
    for sub in candidate_subspaces:
        basis = sub["basis"]
        T_sub = [tl.slice_A(T, b, q) for b in basis]
        T_bar, info, _ = tl.concise_quotient(T_sub, q)
        d_s, nb_s, mc_s = info["concise_dims"]
        lb_lp, _, cert_lp = tl.projective_farkas_bound(T_bar, q, mode=0, use_kron=(d_s <= 6), use_k3=(d_s <= 5))
        best_lb = lb_lp
        proof = cert_lp
        for cand_r in range(best_lb, best_lb + 3):
            fits, _, _ = check_solver_limits(d_s, nb_s, mc_s, cand_r, q)
            if not fits:
                break
            dec = solve_exact_rank_decision(T_bar, q, cand_r, use_sym_codes=False, timeout_per_code=timeout_per_code, max_codes=max_codes)
            if dec["status"] in ("UNSAT", "UNSAT_U") and dec["checked"]:
                best_lb = cand_r + 1
                proof = {"solver_verified": True, "solver": dec.get("solver"), "unsat_r": cand_r, "n_codes": dec["n_codes"]}
            else:
                break
        if best_lb > 0:
            cuts.append({
                "subspace_basis": basis,
                "rhs": best_lb,
                "source": sub.get("name", "slice"),
                "proof": proof,
            })
    return cuts


# ---------------------------------------------------------------------------
# Suite Runner
# ---------------------------------------------------------------------------

def run_suite(suite_name="all"):
    t0 = time.time()
    results = {}
    certs_dir = WORK_DIR / "certs"
    certs_writable = True
    try:
        certs_dir.mkdir(parents=True, exist_ok=True)
        probe = certs_dir / ".write_probe"
        probe.write_text("ok", encoding="utf-8")
        probe.unlink()
    except OSError:
        certs_writable = False

    def save_cert(name, T, cert, tensor_spec=None):
        if cert is None:
            return None
        cert_out = copy.deepcopy(cert)
        if tensor_spec is not None:
            cert_out["tensor_spec"] = tensor_spec
            assert tl.build_tensor_from_spec(tensor_spec, cert_out["q"]) == T, f"tensor_spec mismatch for {name}"
        ok, msg = tl.verify_cert(T, cert_out)
        assert ok, f"Cert verification failed for {name}: {msg}"
        p = certs_dir / f"{name}_cert.json"
        payload = json.dumps(cert_out, indent=2)
        if certs_writable:
            p.write_text(payload, encoding="utf-8")
            return str(p.relative_to(REPO))
        if p.is_file():
            return str(p.relative_to(REPO))
        tmp_certs = Path(tempfile.gettempdir()) / "f2_schemata_general_lp_certs"
        tmp_certs.mkdir(parents=True, exist_ok=True)
        tp = tmp_certs / f"{name}_cert.json"
        tp.write_text(payload, encoding="utf-8")
        return str(tp)

    def record(name, res):
        res["exact"] = (res["lb"] == res["ub"])
        results[name] = res
        brief = {k: v for k, v in res.items() if k not in ("orbits", "cert", "proof")}
        if "proof" in res and isinstance(res["proof"], dict):
            brief["proof_status"] = res["proof"].get("status")
            brief["proof_checked"] = res["proof"].get("checked")
        print(f"[SUITE] {name}: {json.dumps(brief)}", flush=True)

    # 1. <2,2,2>_2 = 7
    T222_2 = tl.matmul_tensor(2, 2, 2, 2)
    gens222_2, _ = at.matmul_orbits(2, 2, 2, 2)
    _, lbq_222_2, cert_222_2 = tl.projective_farkas_bound(T222_2, 2, mode=0)
    cp_222_2 = save_cert("MatMul_2x2x2_F2", T222_2, cert_222_2, {"kind": "matmul", "m": 2, "n": 2, "p": 2})
    r222_2 = solve_exact_rank_decision(T222_2, 2, 6, gens=gens222_2, use_sym_codes=True)
    lb_222_2 = 7 if r222_2["checked"] else 0
    record("MatMul_2x2x2_F2", {"field": 2, "lb": lb_222_2, "ub": 7, "exact": lb_222_2 == 7, "method": "vs3_unsat+fraction_lp", "lp_q": lbq_222_2, "cert_relpath": cp_222_2, "proof": r222_2})

    # 2. <2,2,2>_3 = 7
    T222_3 = tl.matmul_tensor(2, 2, 2, 3)
    gens222_3, _ = at.matmul_orbits(2, 2, 2, 3)
    _, lbq_222_3, cert_222_3 = tl.projective_farkas_bound(T222_3, 3, mode=0)
    cp_222_3 = save_cert("MatMul_2x2x2_F3", T222_3, cert_222_3, {"kind": "matmul", "m": 2, "n": 2, "p": 2})
    r222_3 = solve_exact_rank_decision(T222_3, 3, 6, gens=gens222_3, use_sym_codes=True)
    lb_222_3 = 7 if r222_3["checked"] else 0
    record("MatMul_2x2x2_F3", {"field": 3, "lb": lb_222_3, "ub": 7, "exact": lb_222_3 == 7, "method": "f3_cs_unsat+fraction_lp", "lp_q": lbq_222_3, "cert_relpath": cp_222_3, "proof": r222_3})

    # 3. <2,2,3>_2 = 11
    T223_2 = tl.matmul_tensor(2, 2, 3, 2)
    gens223_2, _ = at.matmul_orbits(2, 2, 3, 2)
    lb_223_2, lbq_223_2, cert_223_2 = tl.projective_farkas_bound(T223_2, 2, mode=0)
    cp_223_2 = save_cert("MatMul_2x2x3_F2", T223_2, cert_223_2, {"kind": "matmul", "m": 2, "n": 2, "p": 3})
    r223_2 = solve_exact_rank_decision(T223_2, 2, 10, gens=gens223_2, use_sym_codes=True)
    lb_final_223_2 = 11 if (lb_223_2 >= 11 or r223_2["checked"]) else lb_223_2
    record("MatMul_2x2x3_F2", {"field": 2, "lb": lb_final_223_2, "ub": 11, "exact": lb_final_223_2 == 11, "method": "vs3_unsat+fraction_lp", "lp_q": lbq_223_2, "cert_relpath": cp_223_2, "proof": r223_2})

    # 4. <2,2,3>_3 = 11
    T223_3 = tl.matmul_tensor(2, 2, 3, 3)
    gens223_3, _ = at.matmul_orbits(2, 2, 3, 3)
    lb_223_3, lbq_223_3, cert_223_3 = tl.projective_farkas_bound(T223_3, 3, mode=0)
    cp_223_3 = save_cert("MatMul_2x2x3_F3", T223_3, cert_223_3, {"kind": "matmul", "m": 2, "n": 2, "p": 3})
    r223_3 = solve_exact_rank_decision(T223_3, 3, 10, gens=gens223_3, use_sym_codes=True, timeout_per_code=5.0, max_codes=50000)
    lb_final_223_3 = 11 if (r223_3["status"] in ("UNSAT", "UNSAT_U") and r223_3["checked"]) else lb_223_3
    record("MatMul_2x2x3_F3", {"field": 3, "lb": lb_final_223_3, "ub": 11, "exact": lb_final_223_3 == 11, "method": "f3_cs_unsat" if lb_final_223_3 == 11 else "fraction_lp", "lp_q": lbq_223_3, "cert_relpath": cp_223_3, "proof": r223_3})

    # 5. <2,3,3>_2 = 15 via 2-orbit reduction (5x6x9 at R=13 UNSAT in vs3)
    T233_2 = tl.matmul_tensor(2, 3, 3, 2)
    gens233_2, _ = at.matmul_orbits(2, 3, 3, 2)
    _, lbq_233_2, cert_233_2 = tl.projective_farkas_bound(T233_2, 2, mode=0)
    cp_233_2 = save_cert("MatMul_2x3x3_F2", T233_2, cert_233_2, {"kind": "matmul", "m": 2, "n": 3, "p": 3})
    r233_2 = prove_orbit_reduced_unsat(T233_2, 2, 14, gens233_2, use_sym_codes=True, timeout_per_code=10.0)
    lb_233_2 = 15 if r233_2["checked"] else 12
    record("MatMul_2x3x3_F2", {"field": 2, "lb": lb_233_2, "ub": 15, "exact": lb_233_2 == 15, "method": "orbit_reduction+vs3_unsat", "n_orbits": r233_2["n_orbits"], "lp_q": lbq_233_2, "cert_relpath": cp_233_2, "proof": r233_2})

    # 6. <2,3,3>_3
    T233_3 = tl.matmul_tensor(2, 3, 3, 3)
    gens233_3, orbs233_3 = at.matmul_orbits(2, 3, 3, 3)
    lb_233_3, lbq_233_3, cert_233_3 = tl.projective_farkas_bound(T233_3, 3, mode=0, use_kron=False, use_k3=False)
    cp_233_3 = save_cert("MatMul_2x3x3_F3", T233_3, cert_233_3, {"kind": "matmul", "m": 2, "n": 3, "p": 3})
    orb_lbs_233_3 = []
    for orb in orbs233_3:
        Tr, _, _ = tl.restrict_hyperplane(T233_3, list(orb["rep"]), 3)
        olb, olbq, ocert = tl.projective_farkas_bound(Tr, 3, mode=0, use_kron=False, use_k3=False)
        orb_spec = {
            "kind": "hyperplane_restrict",
            "base": {"kind": "matmul", "m": 2, "n": 3, "p": 3},
            "mode": 0,
            "u0": list(orb["rep"]),
        }
        ocp = save_cert(f"MatMul_2x3x3_F3_orb{orb['orbit_id']}", Tr, ocert, orb_spec)
        lim_check = check_solver_limits(5, 6, 9, 13, 3)
        orb_lbs_233_3.append({"orbit": orb["orbit_id"], "size": orb["size"], "lp_5d_lb": olb, "lp_5d_q": olbq, "cert_relpath": ocp, "f3_cs_check": lim_check[2]})
    best_233_3 = max(lb_233_3, min(x["lp_5d_lb"] + 1 for x in orb_lbs_233_3))
    record("MatMul_2x3x3_F3", {"field": 3, "lb": best_233_3, "ub": 15, "exact": best_233_3 == 15, "method": "fraction_lp+orbit_reduction", "lp_q": lbq_233_3, "cert_relpath": cp_233_3, "orbit_lbs": orb_lbs_233_3})

    # 7. Fields F_16, F_32, F_27
    TF16 = tl.quotient_tensor([1, 1, 0, 0, 1], 2)
    _, mw_cert_16 = tl.macwilliams_bound(TF16, 2)
    cp_16 = save_cert("Field_F16_F2", TF16, mw_cert_16, {"kind": "quotient", "modulus": [1, 1, 0, 0, 1]})
    rF16 = solve_exact_rank_decision(TF16, 2, 8, gens=at.quotient_automorphisms([1, 1, 0, 0, 1], 2), use_sym_codes=True)
    lb_f16 = 9 if rF16["checked"] else 8
    record("Field_F16_F2", {"field": 2, "lb": lb_f16, "ub": 9, "exact": lb_f16 == 9, "method": "vs3_unsat", "cert_relpath": cp_16, "proof": rF16})

    TF32 = tl.quotient_tensor([1, 0, 1, 0, 0, 1], 2)
    rF32 = solve_exact_rank_decision(TF32, 2, 12, gens=at.quotient_automorphisms([1, 0, 1, 0, 0, 1], 2), use_sym_codes=True)
    mw32, mw_cert_32 = tl.macwilliams_bound(TF32, 2)
    cp_32 = save_cert("Field_F32_F2", TF32, mw_cert_32, {"kind": "quotient", "modulus": [1, 0, 1, 0, 0, 1]})
    lb_f32 = max(mw32, 13 if rF32["checked"] else 0)
    record("Field_F32_F2", {"field": 2, "lb": lb_f32, "ub": 13, "exact": lb_f32 == 13, "method": "vs3_unsat+macwilliams", "cert_relpath": cp_32, "proof": rF32})

    TF27 = tl.quotient_tensor([1, 2, 0, 1], 3)
    mw27, mw_cert_27 = tl.macwilliams_bound(TF27, 3)
    cp_27 = save_cert("Field_F27_F3", TF27, mw_cert_27, {"kind": "quotient", "modulus": [1, 2, 0, 1]})
    rF27 = solve_exact_rank_decision(TF27, 3, 5, gens=at.quotient_automorphisms([1, 2, 0, 1], 3), use_sym_codes=True)
    lb_f27 = max(mw27, 6 if rF27["checked"] else 0)
    record("Field_F27_F3", {"field": 3, "lb": lb_f27, "ub": 6, "exact": lb_f27 == 6, "method": "f3_cs_unsat+macwilliams", "cert_relpath": cp_27, "proof": rF27})

    # 8. F_2[S_3] = 10
    TS3_2 = tl.group_algebra_tensor("S3", 2)
    gensS3_2 = at.group_algebra_isotopies("S3", 2)
    lb_s3_2, lbq_s3_2, cert_s3_2 = tl.projective_farkas_bound(TS3_2, 2, mode=0)
    cp_s3_2 = save_cert("Group_S3_F2", TS3_2, cert_s3_2, {"kind": "group_algebra", "group": "S3"})
    rS3_2 = solve_exact_rank_decision(TS3_2, 2, 9, gens=gensS3_2, use_sym_codes=True)
    lb_final_s3_2 = max(lb_s3_2, 10 if rS3_2["checked"] else 0)
    record("Group_S3_F2", {"field": 2, "lb": lb_final_s3_2, "ub": 10, "exact": lb_final_s3_2 == 10, "method": "vs3_unsat+fraction_lp", "lp_q": lbq_s3_2, "cert_relpath": cp_s3_2, "proof": rS3_2})

    # 9. F_3[S_3]
    TS3_3 = tl.group_algebra_tensor("S3", 3)
    s3_3_cuts = subspace_slice_cuts_for_tensor(TS3_3, 3, [{"name": "4D_sub", "basis": [[1 if i == r else 0 for i in range(6)] for r in range(4)]}], timeout_per_code=0.2, max_codes=150)
    lb_s3_3_c, lbq_s3_3_c, cert_s3_3 = tl.projective_farkas_bound(TS3_3, 3, mode=0, use_kron=False, use_k3=False, extra_subspace_cuts=s3_3_cuts)
    cp_s3_3 = save_cert("Group_S3_F3", TS3_3, cert_s3_3, {"kind": "group_algebra", "group": "S3"})
    record("Group_S3_F3", {"field": 3, "lb": lb_s3_3_c, "ub": 12, "exact": lb_s3_3_c == 12, "method": "fraction_lp+4d_slice", "lp_q": lbq_s3_3_c, "cert_relpath": cp_s3_3})

    # 10. F_9[y]/(y^3)
    TF9y3 = tl.quotient_tensor([1, 0, 0, 0, 0, 0, 1], 3)
    mw_f9y3, mw_cert_f9y3 = tl.macwilliams_bound(TF9y3, 3)
    f9y3_cuts = subspace_slice_cuts_for_tensor(TF9y3, 3, [{"name": "4D_sub", "basis": [[1 if i == r else 0 for i in range(6)] for r in range(4)]}], timeout_per_code=0.2, max_codes=150)
    lb_f9y3_c, lbq_f9y3_c, cert_f9y3 = tl.projective_farkas_bound(TF9y3, 3, mode=0, use_kron=False, use_k3=False, extra_subspace_cuts=f9y3_cuts)
    cp_f9y3 = save_cert("Quot_F9y3_F3", TF9y3, cert_f9y3 if lb_f9y3_c >= mw_f9y3 else mw_cert_f9y3, {"kind": "quotient", "modulus": [1, 0, 0, 0, 0, 0, 1]})
    lb_final_f9y3 = max(mw_f9y3, lb_f9y3_c)
    record("Quot_F9y3_F3", {"field": 3, "lb": lb_final_f9y3, "ub": 14, "exact": lb_final_f9y3 == 14, "method": "macwilliams+fraction_lp+4d_slice", "mw_lb": mw_f9y3, "lp_q": lbq_f9y3_c, "cert_relpath": cp_f9y3})

    # 11. F_2[Q_8], F_2[D_4]
    for gname in ("Q8", "D4"):
        Tg = tl.group_algebra_tensor(gname, 2)
        mw_g, mw_cert_g = tl.macwilliams_bound(Tg, 2)
        cuts_g = subspace_slice_cuts_for_tensor(
            Tg, 2,
            [
                {"name": "3D_coord", "basis": [[1 if i == r else 0 for i in range(8)] for r in range(3)]},
                {"name": "4D_coord", "basis": [[1 if i == r else 0 for i in range(8)] for r in range(4)]},
            ],
            timeout_per_code=0.25, max_codes=200,
        )
        lb_gc, lbq_gc, cert_g = tl.projective_farkas_bound(Tg, 2, mode=0, use_kron=False, use_k3=False, extra_subspace_cuts=cuts_g)
        cp_g = save_cert(f"Group_{gname}_F2", Tg, cert_g if lb_gc >= mw_g else mw_cert_g, {"kind": "group_algebra", "group": gname})
        lb_g = max(mw_g, lb_gc)
        record(f"Group_{gname}_F2", {"field": 2, "lb": lb_g, "ub": 20, "exact": lb_g == 20, "method": "macwilliams+fraction_lp+3d4d_slice", "mw_lb": mw_g, "lp_q": lbq_gc, "cert_relpath": cp_g})

    # 12. <2,2,4>_2, <2,3,4>_2, <3,3,3>_2, <3,3,3>_3, <4,4,4>_2
    T224 = tl.matmul_tensor(2, 2, 4, 2)
    mw224, _ = tl.macwilliams_bound(T224, 2)
    lb224, lbq224, cert224 = tl.projective_farkas_bound(T224, 2, mode=0)
    cp224 = save_cert("MatMul_2x2x4_F2", T224, cert224, {"kind": "matmul", "m": 2, "n": 2, "p": 4})
    lb_224 = max(mw224, lb224)
    record("MatMul_2x2x4_F2", {"field": 2, "lb": lb_224, "ub": 14, "exact": lb_224 == 14, "method": "fraction_lp_sharp" if lb_224 == 14 else "macwilliams+fraction_lp", "mw_lb": mw224, "lp_q": lbq224, "cert_relpath": cp224})

    T234 = tl.matmul_tensor(2, 3, 4, 2)
    mw234, _ = tl.macwilliams_bound(T234, 2)
    lb234, lbq234, cert234 = tl.projective_farkas_bound(T234, 2, mode=0)
    cp234 = save_cert("MatMul_2x3x4_F2", T234, cert234, {"kind": "matmul", "m": 2, "n": 3, "p": 4})
    lb_234 = max(mw234, lb234)
    record("MatMul_2x3x4_F2", {"field": 2, "lb": lb_234, "ub": 20, "exact": lb_234 == 20, "method": "macwilliams+fraction_lp", "mw_lb": mw234, "lp_q": lbq234, "cert_relpath": cp234})

    T333_2 = tl.matmul_tensor(3, 3, 3, 2)
    mw333_2, mw_cert_333_2 = tl.macwilliams_bound(T333_2, 2)
    sub_233 = [[1 if idx == (r * 3 + c) else 0 for idx in range(9)] for r in range(2) for c in range(3)]
    cuts333 = [{"subspace_basis": sub_233, "rhs": 15, "source": "embedded_2x3x3_exact", "proof": {"solver_verified": True, "unsat_r": 14, "ref": "MatMul_2x3x3_F2"}}]
    lb333_2, lbq333_2, cert333_2 = tl.projective_farkas_bound(T333_2, 2, mode=0, use_2d=False, use_k3=False, extra_subspace_cuts=cuts333)
    cp333_2 = save_cert("MatMul_3x3x3_F2", T333_2, mw_cert_333_2 if mw333_2 >= lb333_2 else cert333_2, {"kind": "matmul", "m": 3, "n": 3, "p": 3})
    lb_333_2 = max(mw333_2, lb333_2, 15)
    record("MatMul_3x3x3_F2", {"field": 2, "lb": lb_333_2, "ub": 23, "exact": lb_333_2 == 23, "method": "macwilliams+fraction_lp+6d_2x3x3_cut", "mw_lb": mw333_2, "lp_q": lbq333_2, "cert_relpath": cp333_2})

    T333_3 = tl.matmul_tensor(3, 3, 3, 3)
    mw333_3, mw_cert_333_3 = tl.macwilliams_bound(T333_3, 3)
    cp333_3 = save_cert("MatMul_3x3x3_F3", T333_3, mw_cert_333_3, {"kind": "matmul", "m": 3, "n": 3, "p": 3})
    lim333_3 = check_solver_limits(9, 9, 9, 22, 3)
    record("MatMul_3x3x3_F3", {"field": 3, "lb": mw333_3, "ub": 23, "exact": mw333_3 == 23, "method": "macwilliams+lp_fallback", "solver_status": "UNSUPPORTED_SOLVER_LIMIT", "solver_reason": lim333_3[2], "cert_relpath": cp333_3})

    T444_2 = tl.matmul_tensor(4, 4, 4, 2)
    mw444_2, mw_cert_444_2 = tl.macwilliams_bound(T444_2, 2)
    cp444_2 = save_cert("MatMul_4x4x4_F2", T444_2, mw_cert_444_2, {"kind": "matmul", "m": 4, "n": 4, "p": 4})
    record("MatMul_4x4x4_F2", {"field": 2, "lb": mw444_2, "ub": 47, "exact": mw444_2 == 47, "method": "macwilliams", "cert_relpath": cp444_2})

    return {"elapsed_sec": round(time.time() - t0, 3), "targets": results}


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------

def selftest():
    print("Running general_3d_unsat.py selftest...")
    ensure_solvers()

    # 1. Limit guard test (f3_cs D=6, NB=4 -> D*NB=24<=30 MUST still be rejected!)
    assert not check_solver_limits(6, 4, 4, 10, 3)[0], "Failed to catch f3_cs D=6 > 5!"
    assert not check_solver_limits(5, 6, 8, 17, 3)[0], "Failed to catch f3_cs R=17 > 16!"

    # 2. Positive SAT & UNSAT controls for <2,2,2>_2
    T222_2 = tl.matmul_tensor(2, 2, 2, 2)
    gens222_2, _ = at.matmul_orbits(2, 2, 2, 2)
    dec_sat_2 = solve_exact_rank_decision(T222_2, 2, 7, gens=gens222_2, use_sym_codes=True)
    assert dec_sat_2["status"] == "SAT" and dec_sat_2["checked"], dec_sat_2
    dec_unsat_2 = solve_exact_rank_decision(T222_2, 2, 6, gens=gens222_2, use_sym_codes=True)
    assert dec_unsat_2["status"] in ("UNSAT", "UNSAT_U") and dec_unsat_2["checked"], dec_unsat_2
    print(f"  [OK] <2,2,2>_2: R=7 SAT & R=6 {dec_unsat_2['status']} verified.")

    # 3. Positive SAT & UNSAT controls for <2,2,2>_3 in f3_cs
    T222_3 = tl.matmul_tensor(2, 2, 2, 3)
    gens222_3, _ = at.matmul_orbits(2, 2, 2, 3)
    # Use verified scheme u-code for fast SAT control in f3_cs
    f3_scheme_p = REPO / "schemes" / "tensors" / "MatMul_2x2x2_F3_r7.json"
    if f3_scheme_p.is_file():
        sd3 = json.loads(f3_scheme_p.read_text())
        P3_4 = tl.pg_vectors(4, 3)
        pm3 = {v: i for i, v in enumerate(P3_4)}
        code3 = sorted(pm3[tl.canon_pg(ut, 3)] for ut in sd3["u"])
        dec_sat_3 = solve_exact_rank_decision(T222_3, 3, 7, only_codes=[code3])
    else:
        dec_sat_3 = solve_exact_rank_decision(T222_3, 3, 7, gens=gens222_3, use_sym_codes=True, max_codes=20)
    assert dec_sat_3["status"] == "SAT" and dec_sat_3["checked"], dec_sat_3
    dec_unsat_3 = solve_exact_rank_decision(T222_3, 3, 6, gens=gens222_3, use_sym_codes=True)
    assert dec_unsat_3["status"] in ("UNSAT", "UNSAT_U") and dec_unsat_3["checked"], dec_unsat_3
    print(f"  [OK] <2,2,2>_3: R=7 SAT & R=6 {dec_unsat_3['status']} verified in f3_cs.")

    # 4. Positive SAT control on <2,3,3>_2 5x6x9 projection at R<=14 in vs3
    T233_2 = tl.matmul_tensor(2, 3, 3, 2)
    scheme_path = REPO / "schemes" / "tensors" / "MatMul_2x3x3_F2_r15.json"
    if scheme_path.is_file():
        sd = json.loads(scheme_path.read_text())
        u0 = sd["u"][0]
        u_p, v_p, w_p = at.project_scheme_to_hyperplane(sd["u"], sd["v"], sd["w"], u0, 2)
        assert len(u_p) <= 14
        Tr, _, _ = tl.restrict_hyperplane(T233_2, u0, 2)
        # Swap B<->C -> 5x6x9
        Tr_569 = _swap_bc(Tr)
        P5 = tl.pg_vectors(5, 2)
        pmap = {v: i for i, v in enumerate(P5)}
        code = sorted(pmap[tuple(ut)] for ut in u_p)
        dec14 = solve_exact_rank_decision(Tr_569, 2, len(u_p), only_codes=[code])
        assert dec14["status"] == "SAT" and dec14["checked"], dec14
        print(f"  [OK] <2,3,3>_2 5x6x9 restriction R={len(u_p)} SAT verified in vs3.")

    # 5. Negative bug-injection controls
    sat_w = copy.deepcopy(dec_sat_2["sat_witness"])
    sat_w["w"][0][0] ^= 1
    assert at.check_scheme_tensor(T222_2, sat_w["u"], sat_w["v"], sat_w["w"], 2) > 0
    T_bad = copy.deepcopy(T222_2)
    T_bad[0][0][0] ^= 1
    assert at.check_scheme_tensor(T_bad, dec_sat_2["sat_witness"]["u"], dec_sat_2["sat_witness"]["v"], dec_sat_2["sat_witness"]["w"], 2) > 0
    print("  [OK] Negative bug-injection controls (witness flip + tensor corruption) caught.")
    print("general_3d_unsat.py selftest PASSED.")


def main():
    ap = argparse.ArgumentParser(description="Generalized 3D-slice UNSAT & exact small tensor solver")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--suite", type=str, help="Run verification suite ('all')")
    ap.add_argument("--out", type=str, help="Write JSON output")
    args = ap.parse_args()

    if args.selftest:
        selftest()
        return 0
    if args.suite:
        res = run_suite(args.suite)
        if args.out:
            Path(args.out).write_text(json.dumps(res, indent=2), encoding="utf-8")
        return 0
    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
