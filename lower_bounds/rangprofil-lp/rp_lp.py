"""Rank-profile LP lower bounds for the table cells, with exact certificates (own implementation).

Argument: in a rank-r scheme, wt(a) := #{t : u_t.a != 0} >= rank(L_a), L_a : b -> a*b. Since rank(L_a) >= 1 for a != 0,
a -> (u_t.a)_t is injective, so its image is a linear code of length r with q^n words. With A_i = number of words of
weight i:  sum_{i<=t} A_i <= #{a != 0 : rank(L_a) <= t}  for every t, and the MacWilliams (Delsarte) inequalities
K_j(0) + sum_i A_i K_j(i) >= 0. If these force sum_i A_i < q^n - 1, no scheme of rank r exists (and none of smaller
rank, by padding with zero terms). The LP is solved in floats; the dual is rounded to rationals and CHECKED EXACTLY.
"""
import os
import json, math, sys, itertools, ast
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def kraw(j, i, r, q):
    return sum((-1) ** s * (q - 1) ** (j - s) * math.comb(i, s) * math.comb(r - i, j - s) for s in range(0, j + 1))

# ---------- rank profiles: dict rank -> number of nonzero inputs with that rank ----------
def pmul(a, b, q):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % q
    return r
def pdivmod(a, b, q):
    a = a[:]; out = [0] * max(1, len(a) - len(b) + 1); inv = pow(b[-1], -1, q)
    while len(a) >= len(b) and any(a):
        while a and a[-1] == 0: a.pop()
        if len(a) < len(b): break
        c = a[-1] * inv % q; s = len(a) - len(b); out[s] = c
        for t in range(len(b)): a[s + t] = (a[s + t] - c * b[t]) % q
    while a and a[-1] == 0: a.pop()
    return out, a
def factor(f, q):
    """Irreducible factors with multiplicity, by trial division with monic polynomials of increasing degree."""
    fac = []; f = f[:]; d = 1
    while len(f) - 1 >= 1:
        found = False
        if 2 * d > len(f) - 1:
            fac.append(tuple(f)); break
        for low in itertools.product(range(q), repeat=d):
            g = list(low) + [1]
            quo, rem = pdivmod(f, g, q)
            if not rem:
                while len(quo) > 1 and quo[-1] == 0: quo.pop()
                fac.append(tuple(g)); f = quo; found = True; break
        if not found: d += 1
    return fac
def profile_cyclic(n, q, sign):
    f = [(-sign) % q] + [0] * (n - 1) + [1]           # x^n - sign
    fac = factor(f, q); irr = {}
    for g in fac: irr[g] = irr.get(g, 0) + 1
    items = list(irr.items()); prof = {}
    for exps in itertools.product(*[range(m + 1) for _, m in items]):
        degg = sum(e * (len(g) - 1) for (g, m), e in zip(items, exps))
        if degg == n: continue
        cnt = 1                                         # units of F_q[x]/(f/g)
        for (g, m), e in zip(items, exps):
            k = m - e; dg = len(g) - 1
            if k > 0: cnt *= q ** (dg * k) - q ** (dg * (k - 1))
        prof[n - degg] = prof.get(n - degg, 0) + cnt
    return prof
def profile(fam, n, l, q):
    if fam in ("C", "Cneg"): return profile_cyclic(n, q, 1 if fam == "C" else -1)
    L = {"P": 2 * n - 1, "T": n}.get(fam) or l
    prof = {}
    for v in range(n):
        rk = min(n, L - v); prof[rk] = prof.get(rk, 0) + (q - 1) * q ** (n - 1 - v)
    return prof
def profile_brute(fam, n, l, q):
    def rank_gf(M):
        M = [r[:] for r in M]; rk = 0
        for c in range(len(M[0])):
            p = next((i for i in range(rk, len(M)) if M[i][c] % q), None)
            if p is None: continue
            M[rk], M[p] = M[p], M[rk]; inv = pow(M[rk][c], -1, q); M[rk] = [(x * inv) % q for x in M[rk]]
            for i in range(len(M)):
                if i != rk and M[i][c] % q:
                    ff = M[i][c]; M[i] = [(x - ff * y) % q for x, y in zip(M[i], M[rk])]
            rk += 1
        return rk
    L = {"P": 2 * n - 1, "T": n, "C": n, "Cneg": n}.get(fam) or l; prof = {}
    for a in itertools.product(range(q), repeat=n):
        if not any(a): continue
        M = [[0] * n for _ in range(L)]
        for i, ai in enumerate(a):
            if ai:
                for j in range(n):
                    k = i + j
                    if fam in ("C", "Cneg"):
                        s = ai if (k < n or fam == "C") else -ai; M[k % n][j] = (M[k % n][j] + s) % q
                    elif k < L: M[k][j] = (M[k][j] + ai) % q
        rk = rank_gf(M); prof[rk] = prof.get(rk, 0) + 1
    return prof

# ---------- LP with exact certificate ----------
def certificate(prof, n, r, q):
    """Return an exact upper bound (Fraction) on sum_i A_i, or None if the LP gives nothing below q^n - 1."""
    total = q ** n - 1; maxrank = max(prof)
    cum = {}; s = 0
    for t in range(1, maxrank):
        s += prof.get(t, 0); cum[t] = s                 # nonzero inputs with rank <= t
    ts = sorted(cum)
    K0 = [math.comb(r, j) * (q - 1) ** j for j in range(r + 1)]
    Kn = [[F(kraw(j, i, r, q), K0[j]) for i in range(1, r + 1)] for j in range(1, r + 1)]   # normalised
    A_ub = [[-float(x) for x in row] for row in Kn] + [[1.0 if i <= t else 0.0 for i in range(1, r + 1)] for t in ts]
    b_ub = [1.0] * r + [float(cum[t]) for t in ts]
    res = linprog(c=[-1.0] * r, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(0, None)] * r, method="highs")
    if res.status != 0 or -res.fun >= total - 1e-6: return None
    dual = [max(0.0, -m) for m in res.ineqlin.marginals]
    y = [F(d).limit_denominator(10 ** 12) for d in dual[:r]]; z = [F(d).limit_denominator(10 ** 12) for d in dual[r:]]
    lhs = []
    for i in range(1, r + 1):
        lhs.append(sum(-Kn[j][i - 1] * y[j] for j in range(r)) + sum(zt for zt, t in zip(z, ts) if t >= i))
    m = min(lhs)
    if m <= 0: return None
    bound = (sum(y) + sum(zt * cum[t] for zt, t in zip(z, ts))) / m    # exact: scaling makes every dual constraint >= 1
    return bound if bound < total else None

if __name__ == "__main__":
    # self-test of the closed-form profiles against brute force
    for fam, n, l, q in [("C", 6, None, 2), ("C", 7, None, 2), ("Cneg", 6, None, 3), ("C", 6, None, 3), ("C", 9, None, 2), ("T", 6, None, 2),
                         ("M", 5, 7, 2), ("M", 5, 6, 3), ("P", 4, None, 3), ("Cneg", 5, None, 3), ("C", 8, None, 3), ("Cneg", 8, None, 3)]:
        a, b = profile(fam, n, l, q), profile_brute(fam, n, l, q)
        assert a == b, (fam, n, l, q, a, b)
    print("profile self-test: 12 of 12 closed forms equal brute force")
    rows = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "table.json")))["rows"]
    out = []
    for x in rows:
        q = int(x["field"]) if isinstance(x["field"], int) else int(str(x["field"]).lstrip("F"))
        fam = x["family"]; n = int(x["n"]); l = int(x["l"]) if x.get("l") not in (None, "", "None") else None
        held = x.get("lower_bound")
        if held is None:
            for key in ("held", "held_unnamed"):
                h = x.get(key); h = ast.literal_eval(h) if isinstance(h, str) and h not in ("None", "") else h
                if h: held = h["rank"]; break
        prof = profile(fam, n, l, q); best = None
        for r in range(held - 1, n - 1, -1):
            c = certificate(prof, n, r, q)
            if c is not None: best = (r + 1, r, c); break
        lb = x["lb_used"]
        rec = {"cell": x["cell"], "held": held, "lb_used": lb, "lp_bound": best[0] if best else None,
               "excluded_r": best[1] if best else None, "cert_bound": str(best[2]) if best else None, "total": q ** n - 1,
               "profile": {str(k): v for k, v in sorted(prof.items())}}
        out.append(rec)
        flag = "RAISES" if best and (lb is None or best[0] > lb) else ""
        print(x["cell"], "held", held, "lb_used", lb, "LP", best[0] if best else None, flag, flush=True)
    json.dump(out, open("rp_lp_results.json", "w"), indent=1)
    print("cells", len(out), "| LP above lb_used:", sum(1 for o in out if o["lp_bound"] and (o["lb_used"] is None or o["lp_bound"] > o["lb_used"])),
          "| LP equals held (exact):", [o["cell"] for o in out if o["lp_bound"] == o["held"]],
          "| LP above held (would be a contradiction):", [o["cell"] for o in out if o["lp_bound"] and o["lp_bound"] > o["held"]])
