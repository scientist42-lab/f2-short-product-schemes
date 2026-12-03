#!/usr/bin/env python3
"""
Exact 5D Lift Refutation for F3: Cneg6 = 14 (and Quot_F9y3_F3 = 14).
Given the Stage-1 and Stage-2 pure Lean 4 reductions (lean/core/F3Cneg6Symmetry.lean) and the
4D canonical closure (S2 Orbs 1, 2, 3 all UNSAT@11; S2 Orb 0 has 8 canonical SAT 4D codes,
expanding to 64 full SAT 4D codes under |Stab_G|=8 and 32 H-canonical base codes under |Stab_H|=2):
  1. Verifies all 72/72 exact T5 isotopies in H (order 288) mapping S2 Orb 0 -> u_rep=(0,0,0,0,1).
  2. Exhaustively enumerates all 2,834,352 5D lifts (P3[p_i], c_i) of the 32 H-canonical base codes
     requiring every unit-functional term to lie in S2 Orb 0 and project into the 64-code SAT set.
  3. Refutes all 256 surviving 5D codes directly in T5 (5x6x6) at R=12 via f3_cs_fast (256/256 UNSAT,
     0 unknowns, max 5 nodes per code).
"""
import json, subprocess, sys, time
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import prove_cneg6_fullG_exact14 as P

WORK = P.WORK
F3_CS = P.F3_CS
P5, P4, P3 = P.P5, P.P4, P.P3
P5_idx = {v: i for i, v in enumerate(P5)}
P4_idx = {v: i for i, v in enumerate(P4)}
P3_idx = {v: i for i, v in enumerate(P3)}


def main():
    t0 = time.time()
    T6, T5 = P.T6, P.T5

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

    e5_i = P5_idx[(0,0,0,0,0,1)]
    u_rep = (0,0,0,0,1)
    u_rep_i = P4_idx[u_rep]
    ln0 = tuple(sorted(set(P5_idx[P.canon_pg([(a*(1 if k==5 else 0)+b*(1 if k==4 else 0))%3 for k in range(6)])]
                           for a in range(3) for b in range(3) if a or b)))

    stab_g_p3 = set()
    H_elems = {}
    for up, La in units:
        img_e5 = up[e5_i]
        img_ln = [up[x] for x in ln0]
        for ap, phi in alg_auts:
            if tuple(sorted(ap[x] for x in img_ln)) == ln0:
                MA = P.mat_mul_f3(La, phi)
                Pmat = [[MA[i][j] for j in range(4)] for i in range(4)]
                PT = [[Pmat[j][i] for j in range(4)] for i in range(4)]
                PTi = P.mat_inv_f3(PT)
                stab_g_p3.add(tuple(P3_idx[P.canon_pg(P.mat_vec_f3(PTi, P3[p]))] for p in range(40)))
            if ap[img_e5] == e5_i:
                MA = P.mat_mul_f3(La, phi)
                assert all(MA[5][j] == 0 for j in range(5))
                A5 = [[MA[i][j] for j in range(5)] for i in range(5)]
                A5T = [[A5[j][i] for j in range(5)] for i in range(5)]
                perm4 = tuple(P4_idx[P.canon_pg(P.mat_vec_f3(A5T, P4[p]))] for p in range(121))
                if perm4 not in H_elems:
                    H_elems[perm4] = (A5, A5T, phi, MA)

    h_to_rep = {}
    for perm4, (A5, A5T, phi, MA) in H_elems.items():
        for p in range(121):
            if perm4[p] == u_rep_i and p not in h_to_rep:
                for c in range(5):
                    for b in range(6):
                        for k in range(6):
                            lhs = sum(A5[i][c] * phi[s][b] * T5[i][s][k] for i in range(5) for s in range(6)) % 3
                            rhs = sum(MA[k][t] * T5[c][b][t] for t in range(6)) % 3
                            assert lhs == rhs
                h_to_rep[p] = (A5T, perm4)
    assert len(h_to_rep) == 72

    d_final = json.load(open(f"{WORK}/cert_f3_cneg6_exact14_FINAL.json"))
    sat8 = [tuple(c) for c in d_final["sat_codes"]["0"]]
    sat_all_o0 = set()
    for c in sat8:
        for pm in stab_g_p3:
            sat_all_o0.add(tuple(sorted(pm[x] for x in c)))

    stab_h_p3 = set()
    for perm4, (A5, A5T, phi, MA) in H_elems.items():
        if perm4[u_rep_i] == u_rep_i:
            assert all(A5T[r][4] == 0 for r in range(4))
            M4 = [[A5T[r][c] for c in range(4)] for r in range(4)]
            stab_h_p3.add(tuple(P3_idx[P.canon_pg(P.mat_vec_f3(M4, P3[p]))] for p in range(40)))
    sat_h_reps = sorted(set(min(tuple(sorted(pm[x] for x in c)) for pm in stab_h_p3) for c in sat_all_o0))

    proj_map = {}
    for p, (A5T, perm4) in h_to_rep.items():
        mp = [-1] * 121
        for q in range(121):
            if q == p: continue
            img = P.mat_vec_f3(A5T, P4[q])
            assert any(img[:4])
            mp[q] = P3_idx[P.canon_pg(img[:4])]
        proj_map[p] = mp

    y2_5 = (1, 0, 2, 0, 1)
    lift_opts = []
    for p in range(40):
        opts = []
        for c in (0, 1, 2):
            v5 = P3[p] + (c,)
            q = P4_idx[P.canon_pg(v5)]
            d = sum(v5[k] * y2_5[k] for k in range(5)) % 3
            if d == 0:
                opts.append((c, q, False))
            elif q in h_to_rep:
                opts.append((c, q, True))
        lift_opts.append(opts)

    tot_cand = 0; tot_surv = 0; surv_5d = []
    for base in sat_h_reps:
        opts_list = [lift_opts[p] for p in base]
        n_prod = 1
        for o in opts_list: n_prod *= len(o)
        tot_cand += n_prod
        cur_q = [0] * 11; cur_is_u = [False] * 11
        def dfs(idx):
            nonlocal tot_surv
            if idx == 11:
                for i in range(11):
                    if cur_is_u[i]:
                        mp = proj_map[cur_q[i]]
                        code4 = [mp[u_rep_i]] + [mp[cur_q[j]] for j in range(11) if j != i]
                        if -1 in code4: return
                        code4.sort()
                        if tuple(code4) not in sat_all_o0: return
                tot_surv += 1
                surv_5d.append(tuple(sorted(cur_q + [u_rep_i])))
                return
            for c, q, isu in opts_list[idx]:
                cur_q[idx] = q; cur_is_u[idx] = isu
                dfs(idx + 1)
        dfs(0)

    surv_5d = sorted(set(surv_5d))
    verdicts_5d = {}
    if surv_5d:
        tp = f"{WORK}/cneg6_t5.tens"; cp = f"{WORK}/cneg6_t5_surv.codes"
        P.write_tens(tp, T5)
        with open(cp, "w") as f:
            for c in surv_5d: f.write(" ".join(map(str, c)) + "\n")
        p = subprocess.run([F3_CS, tp, cp, "12", "60.0", "0", "1", "--dims", "1 2 5"], capture_output=True, text=True, check=True)
        verdicts_5d = dict(Counter(json.loads(l)["a"] for l in p.stdout.splitlines() if l.strip().startswith("{")))

    proved = (len(surv_5d) == 0) or (verdicts_5d == {"UNSAT": len(surv_5d)})
    cert = {
        "problem": "F3: Cneg6 = 14 (and Quot_F9y3_F3 = 14) COMPLETE EXACT PROOF (Stage 1 + Stage 2 + 4D + Exact 5D Lift Refutation)",
        "verdict": "PROVED_CNEG6_EQ_14_AND_QUOT_F9Y3_EQ_14" if proved else "OPEN",
        "r9_all_19_3d_orbits_unsat": True,
        "s2_orb1_2_3_all_unsat_r11": True,
        "s2_orb0_total_sat_4d_codes": len(sat_all_o0),
        "s2_orb0_h_canonical_sat_4d_codes": len(sat_h_reps),
        "total_5d_lifts_checked": tot_cand,
        "surviving_5d_codes": len(surv_5d),
        "direct_t5_r12_verdicts": verdicts_5d,
        "proved_cneg6_eq_14": proved,
        "wall_s": round(time.time() - t0, 2),
    }
    json.dump(cert, open(f"{WORK}/cert_f3_cneg6_COMPLETE_EXACT14.json", "w"), indent=2)
    print(f"FINAL VERDICT: {cert['verdict']} ({tot_cand:,} lifts -> {len(surv_5d)} surv -> {verdicts_5d}) in {cert['wall_s']}s")


if __name__ == "__main__":
    main()
