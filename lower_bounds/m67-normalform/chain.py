"""Schemes for M(n-1, n) from schemes for T_n (two terms fewer), constructively, over F2 and F3.

T_n: a*b mod x^n. Pick a term with u_t(x^(n-1)) = c != 0. With the unit p = sum_i (u_t[i]/c) x^(n-1-i) the scheme
(u_s(p^-1 .), v_s, p*w_s) is again a scheme for T_n and its term t has u = c * (coefficient of x^(n-1)). Setting
a_(n-1) = 0 removes it. The same on the b side removes a second term. What is left computes a*b mod x^n for a, b of
degree < n-1, which is M(n-1, n). Every result is checked exactly against the tensor."""
import json, os, re, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "muster-schemata", "M1-symmetrie"))
import m1lib as L
SCH = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "schemes")
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "derived"); os.makedirs(OUT, exist_ok=True)
def mul(a, b, n, q):
    c = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y and i + j < n: c[i + j] = (c[i + j] + x * y) % q
    return c
def inv(p, n, q):
    r = [0] * n; r[0] = pow(p[0], -1, q)
    for k in range(1, n):
        r[k] = (-r[0] * sum(p[j] * r[k - j] for j in range(1, k + 1))) % q
    return r
def kill(terms, side, n, q):
    """Normalise one term on the given side (0 = u, 1 = v) to a multiple of the top form and drop it; truncate that side."""
    t = next(i for i, x in enumerate(terms) if x[side][n - 1] % q)
    f = terms[t][side]; c = f[n - 1]; ci = pow(c, -1, q)
    p = [(f[n - 1 - i] * ci) % q for i in range(n)]; pi = inv(p, n, q)
    e = lambda i: [int(k == i) for k in range(n)]
    cols = [mul(pi, e(i), n, q) for i in range(n)]                       # p^-1 * x^i
    out = []
    for s, x in enumerate(terms):
        f2 = [sum(x[side][k] * cols[i][k] for k in range(n)) % q for i in range(n)]
        w2 = mul(p, list(x[2]), n, q)
        y = [list(x[0]), list(x[1]), w2]; y[side] = f2
        out.append(y)
    assert [v % q for v in out[t][side][:n - 1]] == [0] * (n - 1) and out[t][side][n - 1] % q
    del out[t]
    for y in out: y[side] = y[side][:n - 1]
    return out
res = []
for q in (2, 3):
    files = os.listdir(f"{SCH}/F{q}")
    for n in range(5, 12):
        tf = [f for f in files if f.startswith(f"T{n}_r")]
        mf = [f for f in files if f.startswith(f"M{n - 1}_{n}_r")]
        if not tf: continue
        s = L.load(f"{SCH}/F{q}/{tf[0]}", f"F{q}:T{n}")
        terms = [[list(map(int, x)) for x in t] for t in s.terms]
        assert L.check(L.Cell(q, "T", n), [tuple(tuple(x) for x in t) for t in terms])
        a = kill(terms, 0, n, q)
        b = kill(a, 1, n, q)
        new = [tuple(tuple(v % q for v in x) for x in t) for t in b]
        cell = L.Cell(q, "M", n - 1, n)
        ok = L.check(cell, new)
        held = min(int(re.search(r"_r(\d+)", f).group(1)) for f in mf) if mf else None
        rec = {"cell": f"F{q}:M{n - 1}_{n}", "from": tf[0], "rank": len(new), "valid": ok, "held_rank": held}
        if ok and (held is None or len(new) < held):
            path = os.path.join(OUT, f"F{q}_M{n - 1}_{n}_r{len(new)}.json")
            json.dump({"field": q, "problem": f"M{n - 1}_{n}", "family": "M", "n": n - 1, "l": n, "rank": len(new),
                       "u": [list(t[0]) for t in new], "v": [list(t[1]) for t in new], "w": [list(t[2]) for t in new]}, open(path, "w"))
            rec["written"] = os.path.basename(path)
        res.append(rec); print(json.dumps(rec), flush=True)
