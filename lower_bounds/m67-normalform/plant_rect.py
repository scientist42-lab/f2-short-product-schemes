"""Planting test for the one-step tensor (a of degree < n-1, b of degree < n, n+1 outputs): the held scheme of M(n, n+1),
brought to normal form (term 0 has u = top form), loses term 0 and the top u coordinate and must then satisfy the
formula of the reduced tensor at rank r - 1. Also: the reduced scheme is checked directly against the reduced tensor."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nf, subst
from nf import L, G, enc
n = int(sys.argv[1]); scheme = sys.argv[2]
cell, grp, mats = nf.group(n)
base = [tuple(tuple(x) for x in t) for t in L.load(scheme, f"F2:M{n}_{n + 1}").terms]
T, m = subst.restricted(n, None, False)
ok = bad = direct = 0
seen = set()
for g in grp:
    for sw in (False, True):
        img = [tuple(tuple(x) for x in t) for t in G.act_m(cell, base, g, swap=sw)]
        for K, terms in nf.normal_forms(cell, grp, mats, img)[2]:
            red = [(u[:n - 1], v, w) for u, v, w in terms[1:]]
            key = tuple(sorted(red))
            if key in seen: continue
            seen.add(key)
            acc = [[0] * n for _ in range(n - 1)]
            for u, v, w in red:
                wm = sum(b << k for k, b in enumerate(w))
                for i in range(n - 1):
                    for j in range(n):
                        if u[i] and v[j]: acc[i][j] ^= wm
            direct += acc == T
            red = sorted(red, key=lambda t: t[0] + t[1] + t[2])
            cnf, U, V, W = enc.build(T, m, len(red))
            extra = []
            for t, (u, v, w) in enumerate(red):
                extra += [[U[t][i] if u[i] else -U[t][i]] for i in range(n - 1)] + [[V[t][i] if v[i] else -V[t][i]] for i in range(n)]
                extra += [[W[t][i] if w[i] else -W[t][i]] for i in range(m)]
            path = os.path.join(nf.WORK, f"plant_rect_{os.getpid()}.cnf"); os.makedirs(nf.WORK, exist_ok=True); cnf.write(path, extra)
            st = nf.solve(path, 120)["status"]; ok += st == "SAT"; bad += st != "SAT"; os.remove(path)
print(json.dumps({"test": "plant_rect", "cell": f"M{n}_{n + 1}", "reduced_schemes": len(seen), "valid_on_reduced_tensor": direct,
                  "accepted_by_formula": ok, "not_accepted": bad, "reduced_rank": len(base) - 1}))
