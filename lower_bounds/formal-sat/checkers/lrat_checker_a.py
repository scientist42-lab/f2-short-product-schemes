"""Independent LRAT checker (text format, no RAT steps). Usage: lrat_check.py file.cnf file.lrat

Own code, shares nothing with cadical. Satisfied hints are skipped (sound: no assignment comes from them) and counted. Exit 0 only if the proof derives the empty clause with
every step verified by unit propagation along its hints. Negative ids (RAT) are rejected.
"""
import sys

def main(cnf, prf):
    clauses = {}
    nid = 0
    cur = []
    for ln in open(cnf):
        s = ln.strip()
        if not s or s[0] in 'cp':
            continue
        if s[0] == 'x':
            sys.exit('xor line in cnf: not supported')
        for tok in s.split():
            v = int(tok)
            if v == 0:
                nid += 1
                clauses[nid] = tuple(cur)
                cur = []
            else:
                cur.append(v)
    n_orig = nid
    n_lem = n_del = n_sat = 0
    empty = False
    for ln in open(prf):
        t = ln.split()
        if not t:
            continue
        i = int(t[0])
        if t[1] == 'd':
            for x in t[2:-1]:
                clauses.pop(int(x), None)  # deleting twice is harmless
            n_del += 1
            continue
        z = t.index('0', 1)
        lits = tuple(int(x) for x in t[1:z])
        hints = [int(x) for x in t[z + 1:-1]]
        assert t[-1] == '0'
        if i in clauses:
            sys.exit(f'id {i} reused')
        val = {}
        for l in lits:
            if val.get(abs(l)) == (l > 0):  # lemma contains l and -l: tautology, trivially ok
                break
            val[abs(l)] = (l < 0)  # assign negation
        else:
            ok = False
            for h in hints:
                if h < 0:
                    sys.exit(f'step {i}: RAT hint {h} not supported')
                c = clauses.get(h)
                if c is None:
                    sys.exit(f'step {i}: hint {h} missing/deleted')
                un = []
                sat = False
                for l in c:
                    v = val.get(abs(l))
                    if v is None:
                        un.append(l)
                    elif v == (l > 0):
                        sat = True
                        break
                if sat:
                    n_sat += 1  # redundant hint (cadical emits them): skipping is sound, counted
                    continue
                if not un:
                    ok = True
                    break
                if len(un) > 1:
                    sys.exit(f'step {i}: hint {h} has {len(un)} unassigned literals')
                val[abs(un[0])] = un[0] > 0
            if not ok:
                sys.exit(f'step {i}: no conflict reached')
        clauses[i] = lits
        n_lem += 1
        if not lits:
            empty = True
            break
    if not empty:
        sys.exit('empty clause never derived')
    print(f'VERIFIED: {n_orig} original clauses, {n_lem} lemmas checked, {n_del} deletion lines, {n_sat} redundant satisfied hints skipped, empty clause derived')

main(sys.argv[1], sys.argv[2])
