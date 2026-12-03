"""Planting test for enc3.py: every held F3 scheme (sign-normalised, sorted) must satisfy the formula of its cell at
its own rank; the same scheme with one changed w entry must be rejected."""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, "..", "muster-schemata", "M1-symmetrie"))
import enc as E, enc3, m1lib as L
SCH = os.path.join(HERE, "..", "..", "schemes", "F3")
out = sys.argv[1]; nmax = int(sys.argv[2]); os.makedirs(out, exist_ok=True)
ok = bad = negok = negbad = 0
for f in sorted(os.listdir(SCH)):
    name = f.split("_r")[0]
    fam, n, l = L.parse_problem(name)
    if n > nmax: continue
    s = L.load(os.path.join(SCH, f), f"F3:{name}")
    terms = [tuple(tuple(int(x) % 3 for x in v) for v in t) for t in s.terms]
    T, m = enc3.tensor3(fam, n, l)
    assert enc3.valid(T, terms), name
    nt = enc3.normal(terms); assert enc3.valid(T, nt)
    cnf, U, V, W = enc3.build(T, len(nt))
    p = os.path.join(out, f"plant3_{os.getpid()}.cnf"); cnf.write(p, enc3.units(nt, U, V, W))
    st = E.run(p, 120)[0]; ok += st == "SAT"; bad += st != "SAT"
    mt = [list(map(list, t)) for t in nt]; mt[0][2][0] = (mt[0][2][0] + 1) % 3
    mt = [tuple(tuple(v) for v in t) for t in mt]
    cnf.write(p, enc3.units(mt, U, V, W)); st2 = E.run(p, 120)[0]; negok += st2 == "UNSAT"; negbad += st2 != "UNSAT"
    print(name, len(nt), st, st2, flush=True)
    os.remove(p)
print(json.dumps({"test": "plant3", "cells": ok + bad, "accepted": ok, "not_accepted": bad, "mutants_rejected": negok, "mutants_not_rejected": negbad}))
