"""Symmetry group of M(n, l) over F2 acting on the factor vectors: orbits, invariance of the top coordinate, stabilisers.
Uses the group construction of muster-schemata/M1-symmetrie/mgroup.py (checked there against brute force for small cells)."""
import itertools, json, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "muster-schemata", "M1-symmetrie"))
import m1lib as L, mgroup as G
n, l, q = int(sys.argv[1]), int(sys.argv[2]), 2
grp = G.mgroup(n, l, q)
mats = []
for g in grp:
    A = G.alpha_matrix(g["s"], g["p"], n, l, q); B = G.alpha_matrix(g["s"], g["q"], n, l, q)
    mats.append((A, B))
print("group elements", len(grp), "| distinct A", len({a for a, b in mats}), "| A == B always", all(a == b for a, b in mats))
forms = [tuple(x) for x in itertools.product(range(2), repeat=n) if any(x)]
act = lambda u, M: tuple(L.vecmat(u, M, q))
# invariance of every coordinate functional u -> u[k]
for k in range(n):
    print("coordinate", k, "invariant under the group:", all(act(u, A)[k] == u[k] for u in forms for A, _ in mats))
seen, orbs = set(), []
for u in forms:
    if u in seen: continue
    o = {act(u, A) for A, _ in mats}; seen |= o; orbs.append(sorted(o))
print("orbits on u:", len(orbs), "sizes", sorted(len(o) for o in orbs))
top = [o for o in orbs if o[0][n - 1] == 1 or any(x[n - 1] for x in o)]
print("orbits with top coordinate 1:", len(top), "sizes", sorted(len(o) for o in top))
# joint action on pairs (u, v) with u top = 1: orbits of the stabiliser of the representative on v
rep = tuple([0] * (n - 1) + [1])
print("orbit of e_top:", len({act(rep, A) for A, _ in mats}))
stab = [(A, B) for A, B in mats if act(rep, A) == rep]
print("stabiliser of e_top:", len(stab))
seen, vorbs = set(), []
for v in forms:
    if v in seen: continue
    o = {act(v, B) for _, B in stab}; seen |= o; vorbs.append(sorted(o))
print("orbits of the stabiliser on v:", len(vorbs), "sizes", sorted(len(o) for o in vorbs))
json.dump({"n": n, "l": l, "orbits_u": orbs, "stab_orbits_v": vorbs}, open(f"orbits_{n}_{l}.json", "w"))
