"""Standard check (cadical with LRAT, two proof checkers, cryptominisat5) of one direct F3 formula from enc3.py."""
import json, os, sys, time
EXP = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(EXP, "untergrenzen-leiter")); sys.path.insert(0, os.path.join(EXP, "formal-sat"))
import leiter, enc3
fam, n, r, l, cap = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), (int(sys.argv[4]) if sys.argv[4] != "-" else None), int(sys.argv[5])
T, m = enc3.tensor3(fam, n, l)
cnf, U, V, W = enc3.build(T, r)
work = os.path.join(os.path.dirname(os.path.abspath(__file__)), "work"); os.makedirs(work, exist_ok=True)
path = os.path.join(work, f"F3_{fam}{n}{'_' + str(l) if l else ''}_r{r}_direct.cnf"); cnf.write(path)
chk = leiter.check_unsat(path, cap)
rec = {"cell": f"F3:{fam}{n}{'_' + str(l) if l else ''}", "r": r, "vars": cnf.n, "clauses": len(cnf.cl), "status": chk["cadical"], "check": chk, "time": time.strftime("%H:%M:%S")}
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert3.jsonl"), "a").write(json.dumps(rec) + "\n")
print(json.dumps(rec))
