"""Residual symmetries of the one-step tensor R(n): a in V_(n-1), b in V_n, product mod x^(n+1), over F2.
Elements of the T_(n+1) group (s, p, q): a -> sigma(p a), b -> sigma(q b), with alpha(V_(n-1)) = V_(n-1), beta(V_n) = V_n.
Each element is checked directly on the reduced tensor. Prints orbits on the v forms and u forms with top coordinate 1."""
import itertools, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "muster-schemata", "M1-symmetrie"))
import m1lib as L, mgroup as G
import subst
n = int(sys.argv[1]); l = n + 1; q = 2
na, nb = n - 1, n
xs = [tuple([0] * k + [1] + [0] * (l - 1 - k)) for k in range(l)]
def sols(s, nn):
    sx = [G.tl_subst(xs[j], s, l, q) for j in range(l)]
    rows = [[sx[m + j][k] if m + j < l else 0 for m in range(l)] for j in range(nn) for k in range(nn, l)]
    basis = L.kernel_basis(rows, l, q)
    out = []
    for co in itertools.product(range(q), repeat=len(basis)):
        p = tuple(sum(c * b[i] for c, b in zip(co, basis)) % q for i in range(l))
        if p[0] == 1: out.append(p)
    return out
def amat(s, p, nn):
    cols = []
    for j in range(nn):
        img = G.tl_subst(G.tl_mul(p, xs[j], l, q), s, l, q)
        assert not any(img[nn:]); cols.append(img[:nn])
    return tuple(tuple(cols[c][r] for c in range(nn)) for r in range(nn))
T, m = subst.restricted(n, None, False)
els = []
for rest in itertools.product(range(q), repeat=l - 2):
    s = tuple([0, 1] + list(rest))
    for p in sols(s, na):
        for qq in sols(s, nb):
            A, B = amat(s, p, na), amat(s, qq, nb)
            img = lambda M, j, nn: sum(M[r][j] << r for r in range(nn))
            gamma = {}; good = True
            for i in range(na):
                for j in range(nb):
                    val = subst.mul_trunc(img(A, i, na), img(B, j, nb), m); k = i + j
                    if k >= m: good &= val == 0
                    elif k in gamma: good &= gamma[k] == val
                    else: gamma[k] = val
            good &= L.rank_mod([[gamma[k] >> i & 1 for k in range(m)] for i in range(m)], 2) == m if len(gamma) == m else False
            if good: els.append((A, B))
pairs = set(els)
print("elements (as pairs of matrices):", len(pairs), "| distinct A:", len({a for a, b in pairs}), "| distinct B:", len({b for a, b in pairs}))
def orbits(forms, mats):
    seen, orbs = set(), []
    for f in forms:
        if f in seen: continue
        o = {tuple(L.vecmat(f, M, q)) for M in mats}; seen |= o; orbs.append(sorted(o))
    return orbs
vf = [x for x in itertools.product(range(2), repeat=nb) if x[nb - 1]]
uf = [x for x in itertools.product(range(2), repeat=na) if x[na - 1]]
ov = orbits(vf, {b for a, b in pairs}); ou = orbits(uf, {a for a, b in pairs})
print("v forms with top 1:", len(vf), "orbits", len(ov), "sizes", sorted(len(o) for o in ov))
print("u forms with top 1:", len(uf), "orbits", len(ou), "sizes", sorted(len(o) for o in ou))
json.dump({"n": n, "v_orbit_reps": [o[0] for o in ov], "u_orbit_reps": [o[0] for o in ou], "group": len(pairs)}, open(f"rectgroup_{n}.json", "w"))
