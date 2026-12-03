"""Planting test for the hyperplane step. A valid scheme of rank r has terms whose u form is nonzero on the top
coordinate; restricting the scheme to the kernel of such a form gives a scheme with r - 1 terms (some may become zero)
for the reduced tensor of that hyperplane. The formula of that reduced tensor at rank r - 1 must accept it, and also
at rank r with one zero term added. Usage: plant_hyper.py F2|F3 n l scheme.json"""
from __future__ import annotations
import json, os, sys
EXP = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(EXP, "formal-sat"))
import enc as E, enc3

q, n, l, path = int(sys.argv[1][1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
d = json.load(open(path)); terms = list(zip(d["u"], d["v"], d["w"])); r = len(terms)
WORK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "work"); os.makedirs(WORK, exist_ok=True)
p = os.path.join(WORK, f"plant_hyper_{os.getpid()}.cnf")
res = {"field": q, "cell": f"M{n}_{l}", "rank": r, "forms": 0, "restricted_valid": 0, "accepted": 0, "zero_terms_seen": 0,
       "accepted_padded": 0, "mutant_rejected": 0}
seen = set()
for s, (us, vs, ws) in enumerate(terms):
    if us[n - 1] % q == 0:
        continue
    inv = pow(us[n - 1], -1, q)
    form = tuple((-inv * us[i]) % q for i in range(n - 1))          # a_(n-1) = form(a') on the kernel of u_s
    if form in seen:
        continue
    seen.add(form); res["forms"] += 1
    rest = [(tuple((u[i] + u[n - 1] * form[i]) % q for i in range(n - 1)), tuple(x % q for x in v), tuple(x % q for x in w))
            for t, (u, v, w) in enumerate(terms) if t != s]
    res["zero_terms_seen"] += sum(not any(u) for u, _, _ in rest)
    if q == 2:
        import hyper
        T, m = hyper.reduced("M", n, l, form)
        ok = all(sum(u[i] * v[j] * w[k] for u, v, w in rest) % 2 == (T[i][j] >> k & 1)
                 for i in range(n - 1) for j in range(n) for k in range(m))
        key = lambda t: list(t[0]) + list(t[1]) + list(t[2])
        def run(tt):
            tt = sorted(tt, key=key); cnf, U, V, W = E.build(T, m, len(tt))
            ex = [[X[i] if x[i] else -X[i]] for t, tr in enumerate(tt) for X, x in ((U[t], tr[0]), (V[t], tr[1]), (W[t], tr[2]))
                  for i in range(len(x))]
            cnf.write(p, ex); return E.run(p, 300)[0]
        zero = (tuple([0] * (n - 1)), tuple([0] * n), tuple([0] * m))
    else:
        import hyper3
        T, m = hyper3.reduced("M", n, l, form)
        ok = enc3.valid(T, rest)
        def run(tt):
            tt = enc3.normal(tt); cnf, U, V, W = enc3.build(T, len(tt)); cnf.write(p, enc3.units(tt, U, V, W)); return E.run(p, 300)[0]
        zero = (tuple([0] * (n - 1)), tuple([0] * n), tuple([0] * m))
    res["restricted_valid"] += bool(ok)
    res["accepted"] += run(rest) == "SAT"
    res["accepted_padded"] += run(rest + [zero]) == "SAT"
    mut = [list(map(list, t)) for t in rest]; mut[0][2][0] = (mut[0][2][0] + 1) % q
    res["mutant_rejected"] += run([tuple(map(tuple, t)) for t in mut]) == "UNSAT"
os.path.exists(p) and os.remove(p)
print(json.dumps(res))
