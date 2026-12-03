#!/usr/bin/env python3
"""
4D Canonical Closure for F3: Cneg6 = 14 (and Quot_F9y3_F3 = 14).
Takes the 68,274 surviving 4D codes from prove_cneg6_fullG_exact14.py, canonicalizes each of the
4 Stage-2 orbits under its verified Full-G stabilizer Stab_G(S2_orb) (asserting exact 4x6x6 tensor
invariance for every stabilizer element), and directly solves all 2,473 canonical 4D codes at R=11
via f3_cs_fast (refuting Orbs 1, 2, 3 completely and leaving only 8 canonical SAT 4D codes on Orb 0,
which are then refuted in 5D by close_cneg6_5d_lift.py).
"""
import json, os, subprocess, sys, time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import prove_cneg6_fullG_exact14 as P

WORK = P.WORK
F3_CS = P.F3_CS
P5, P4, P3, P2 = P.P5, P.P4, P.P3, P.P2
P5_idx = {v: i for i, v in enumerate(P5)}
P3_idx = {v: i for i, v in enumerate(P3)}


def solve_4d_chunk(args):
    tag, T4, codes, R, tlim = args
    tp = f"{WORK}/c4d_{tag}.tens"; cp = f"{WORK}/c4d_{tag}.codes"
    P.write_tens(tp, T4)
    with open(cp, "w") as f:
        for c in codes: f.write(" ".join(map(str, c)) + "\n")
    p = subprocess.run([F3_CS, tp, cp, str(R), str(tlim), "0", "1", "--dims", "1 2 4"], capture_output=True, text=True, check=True)
    res = []; nodes = 0
    for ln in p.stdout.splitlines():
        if ln.strip().startswith("{"):
            o = json.loads(ln); nodes += o.get("n", 0)
            res.append((codes[o["i"]], o["a"], o.get("n", 0)))
    os.remove(tp); os.remove(cp)
    assert len(res) == len(codes)
    return tag, res, nodes


def main():
    t0 = time.time()
    n_workers = min(28, max(1, os.cpu_count() or 8))
    units = []
    for v in P5:
        if (v[0]-v[2]+v[4])%3 != 0 or (v[1]-v[3]+v[5])%3 != 0:
            La = P.left_mul_mat(v)
            LaT = [[La[j][i] for j in range(6)] for i in range(6)]
            up = [P5_idx[P.canon_pg(P.mat_vec_f3(LaT, w))] for w in P5]
            units.append((up, La))
    alg_auts = []
    for idx in range(729):
        v = [(idx // (3**k))%3 for k in range(6)]
        p2 = P.mul_cneg6(v, v); p4 = P.mul_cneg6(p2, p2); p6 = P.mul_cneg6(p4, p2)
        if p6 == [2,0,0,0,0,0]:
            cols = [[1,0,0,0,0,0]]
            for _ in range(5): cols.append(P.mul_cneg6(cols[-1], v))
            phi = [[cols[j][i] for j in range(6)] for i in range(6)]
            if P.mat_inv_f3(phi) is not None:
                phiT = [[phi[j][i] for j in range(6)] for i in range(6)]
                ap = [P5_idx[P.canon_pg(P.mat_vec_f3(phiT, w))] for w in P5]
                alg_auts.append((ap, phi))
    assert len(units) == 324 and len(alg_auts) == 144

    e5 = (0,0,0,0,0,1)
    s2_reps = [(0,0,0,0,1), (0,0,1,0,0), (0,1,1,2,0), (1,1,0,2,1)]
    s2_sizes = [72, 1, 4, 4]
    orb_data = []
    for oi, u_rep in enumerate(s2_reps):
        u6 = u_rep + (0,)
        ln = tuple(sorted(set(P5_idx[P.canon_pg([(a*e5[k]+b*u6[k])%3 for k in range(6)])] for a in range(3) for b in range(3) if a or b)))
        bas4_5 = P.ker_basis_4_of_5(u_rep)
        bas4_6 = [v + [0] for v in bas4_5]
        T4 = P.tensor_from_bas6(bas4_6)

        stab_p3 = set()
        for up, La in units:
            img1 = [up[x] for x in ln]
            for ap, phi in alg_auts:
                if tuple(sorted(ap[x] for x in img1)) == ln:
                    MA = P.mat_mul_f3(La, phi)
                    Pcols = []
                    for j in range(4):
                        img = P.mat_vec_f3(MA, bas4_6[j])
                        M = [[bas4_6[c][r] for c in range(4)] + [img[r]] for r in range(6)]
                        rk = 0
                        for c in range(4):
                            p = next(r for r in range(rk, 6) if M[r][c])
                            M[rk], M[p] = M[p], M[rk]
                            if M[rk][c] == 2: M[rk] = [(2*x)%3 for x in M[rk]]
                            for r in range(6):
                                if r != rk and M[r][c]:
                                    f = M[r][c]
                                    M[r] = [(M[r][k] - f*M[rk][k])%3 for k in range(5)]
                            rk += 1
                        Pcols.append([M[r][4] for r in range(4)])
                    Pmat = [[Pcols[j][i] for j in range(4)] for i in range(4)]
                    PT = [[Pmat[j][i] for j in range(4)] for i in range(4)]
                    PTi = P.mat_inv_f3(PT)
                    perm = tuple(P3_idx[P.canon_pg(P.mat_vec_f3(PTi, P3[p]))] for p in range(40))
                    if perm not in stab_p3:
                        for c in range(4):
                            for b in range(6):
                                for k in range(6):
                                    lhs = sum(Pmat[i][c] * phi[s][b] * T4[i][s][k] for i in range(4) for s in range(6)) % 3
                                    rhs = sum(MA[k][t] * T4[c][b][t] for t in range(6)) % 3
                                    assert lhs == rhs
                        stab_p3.add(perm)
        stab_p3 = sorted(stab_p3)
        survs = [tuple(map(int, l.split())) for l in open(f"{WORK}/fg_o{oi}_surv.codes")]
        can = sorted(set(min(tuple(sorted(pm[x] for x in s)) for pm in stab_p3) for s in survs))
        print(f"[OK] S2 Orb {oi}: {len(stab_p3)} Full-G Stab_P3 isotopies verified; {len(survs)} surv -> {len(can)} canonical 4D codes", flush=True)
        orb_data.append((oi, u_rep, s2_sizes[oi], bas4_6, T4, stab_p3, survs, can))

    orb_verdicts = {}
    for oi in (1, 3, 2, 0):
        _, u_rep, sz, bas4_6, T4, stab_p3, survs, can = orb_data[oi]
        t_o = time.time()
        bs = max(1, (len(can) + 83) // 84) if oi == 0 else max(1, (len(can) + 27) // 28)
        jobs = [(f"o{oi}_b{i}", T4, [list(c) for c in can[i:i+bs]], 11, 30.0) for i in range(0, len(can), bs)]
        cnt = Counter(); tot_n = 0; sat_list = []; unk_list = []
        with ProcessPoolExecutor(max_workers=min(n_workers, len(jobs))) as ex:
            for tag, res, nodes in ex.map(solve_4d_chunk, jobs):
                tot_n += nodes
                for c, a, nd in res:
                    cnt[a] += 1
                    if a == "SAT": sat_list.append(c)
                    elif a != "UNSAT": unk_list.append(c)
        print(f"  S2 Orb {oi} (can={len(can)}): verdicts={dict(cnt)}, nodes={tot_n:,}, elapsed={time.time()-t_o:.2f}s", flush=True)
        orb_verdicts[oi] = {"can": len(can), "verdicts": dict(cnt), "nodes": tot_n, "unk": unk_list, "sat": sat_list, "sec": round(time.time()-t_o, 2)}

    all_unsat = all(orb_verdicts[oi]["verdicts"] == {"UNSAT": orb_verdicts[oi]["can"]} for oi in range(4))
    out = {
        "problem": "F3: Cneg6 = 14 (and Quot_F9y3_F3 = 14) Stage-2 4D Canonical Closure",
        "all_4_s2_orbits_unsat_r11": all_unsat,
        "total_wall_s": round(time.time() - t0, 2),
        "orbits": {str(oi): {k: (len(v) if k in ("unk", "sat") else v) for k, v in orb_verdicts[oi].items()} for oi in range(4)},
        "unk_codes": {str(oi): orb_verdicts[oi]["unk"] for oi in range(4)},
        "sat_codes": {str(oi): orb_verdicts[oi]["sat"] for oi in range(4)},
    }
    json.dump(out, open(f"{WORK}/cert_f3_cneg6_exact14_FINAL.json", "w"), indent=2)


if __name__ == "__main__":
    main()
