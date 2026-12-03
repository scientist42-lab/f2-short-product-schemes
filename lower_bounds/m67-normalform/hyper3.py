"""F3 version of hyper.py: substitution step without any group.

  rank(cell) >= 1 + min over the 3^(n-1) hyperplanes H = {a' + l(a') x^(n-1)} of rank(cell restricted to H x V_n),

because some term has u_t(x^(n-1)) != 0 and the kernel of u_t is one of these hyperplanes."""
from __future__ import annotations
import argparse, itertools, json, os, sys, time
from concurrent.futures import ThreadPoolExecutor
EXP = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(EXP, "untergrenzen-leiter")); sys.path.insert(0, os.path.join(EXP, "formal-sat"))
import leiter, enc as E, enc3   # noqa: E402
HERE = os.path.dirname(os.path.abspath(__file__)); WORK = os.path.join(HERE, "work")


def reduced(fam, n, l, form):
    T, m = enc3.tensor3(fam, n, l)
    A = [[int(i == p) for p in range(n - 1)] + [form[i]] for i in range(n - 1)]
    B = [[int(j == q) for q in range(n)] for j in range(n)]
    return enc3.restrict(T, A, B), m


def main(a) -> None:
    os.makedirs(WORK, exist_ok=True)
    name = f"F3_{a.fam}{a.n}" + (f"_{a.l}" if a.l else "")
    forms = list(itertools.product(range(3), repeat=a.n - 1))
    if a.only is not None:
        forms = [f for f in forms if "".join(map(str, f)) in a.only.split(",")]
    def one(lf):
        T, m = reduced(a.fam, a.n, a.l, lf); tag = "".join(map(str, lf))
        cnf, U, V, W = enc3.build(T, a.r)
        path = os.path.join(WORK, f"{name}_hyp_l{tag}_r{a.r}.cnf"); cnf.write(path)
        rec = {"cell": name, "l": tag, "r": a.r, "vars": cnf.n, "clauses": len(cnf.cl), "cap": a.cap, "time": time.strftime("%H:%M:%S")}
        if a.certify:
            chk = leiter.check_unsat(path, a.cap); rec.update({"status": chk["cadical"], "wall_s": chk.get("cadical_s"), "check": chk})
        else:
            st, wall, model = E.run(path, a.cap); rec.update({"status": st, "wall_s": round(wall, 2)})
            if st == "SAT": rec["model_valid"] = enc3.valid(T, enc3.decode(model, U, V, W))
            os.remove(path)
        with open(os.path.join(HERE, a.log), "a") as fh: fh.write(json.dumps(rec) + "\n")
        print(json.dumps({k: rec.get(k) for k in ("cell", "l", "r", "status", "wall_s", "model_valid")}), flush=True)
        return rec
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        recs = list(pool.map(one, forms))
    print(json.dumps({"summary": f"{name} hyperplanes, reduced rank {a.r}", "forms": len(recs), "unsat": sum(x["status"] == "UNSAT" for x in recs),
                      "sat": [x["l"] for x in recs if x["status"] == "SAT"], "open": [x["l"] for x in recs if x["status"] == "UNKNOWN"],
                      "checked": sum(bool(x.get("check", {}).get("ok")) for x in recs) if a.certify else None}), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("fam"); ap.add_argument("n", type=int); ap.add_argument("--l", type=int); ap.add_argument("--r", type=int, required=True)
    ap.add_argument("--only"); ap.add_argument("--cap", type=int, default=600); ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--certify", action="store_true"); ap.add_argument("--log", default="hyper3.jsonl")
    main(ap.parse_args())
