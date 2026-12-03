#!/usr/bin/env python3
"""Exact checker for bilinear schemes over F2 and F3 (polynomials and general 3-tensors). Standard library only.

Polynomial problems (coefficient vectors a, b of length n, indices 0-based, x^i * x^j contributes to output k):
  P<n>       full product,                 2n-1 outputs, k = i + j
  T<n>       product mod x^n,              n outputs,    k = i + j if i + j < n
  M<n>_<l>   lowest l coefficients of the full product, l outputs, k = i + j if i + j < l
  C<n>       product mod x^n - 1,          n outputs,    k = (i + j) mod n
  Cneg<n>    product mod x^n + 1,          n outputs,    k = (i + j) mod n, sign -1 if i + j >= n

General 3-tensor schemes include an optional "tensor" object with "kind" in:
  matmul, quotient, group_algebra, poly, kronecker, direct_sum, sparse, dense
and optional "dims": [da, db, dc].

A scheme of rank r is a list of r triples (u_t, v_t, w_t). It is valid over F_q iff:
  1) no factor vector u_t, v_t, w_t is all-zero, and
  2) for all i, j, k: sum_t u_t[i] * v_t[j] * w_t[k] = T[i][j][k]   (mod q).

Usage:  python3 verify.py schemes/F2/*.json schemes/F3/*.json
        python3 verify.py --selftest schemes/F2/*.json schemes/F3/*.json
"""
import copy
import json
import re
import sys


def target(family, n, l, q):
    out = {"P": 2 * n - 1, "M": l}.get(family, n)
    T = [[[0] * out for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            k = i + j
            if family in ("P", "T", "M"):
                if k < out:
                    T[i][j][k] = 1
            elif family == "C":
                T[i][j][k % n] = 1
            elif family == "Cneg":
                T[i][j][k % n] = 1 if k < n else q - 1
            else:
                raise ValueError("unknown family " + family)
    return T, out


def parse(problem):
    m = re.fullmatch(r"(P|T|C|Cneg)(\d+)|M(\d+)_(\d+)", problem)
    if not m:
        raise ValueError("unknown problem " + problem)
    if m.group(3):
        return "M", int(m.group(3)), int(m.group(4))
    return m.group(1), int(m.group(2)), None


def _is_int(x):
    return type(x) is int


_KNOWN_GROUP_INVARIANTS = {
    # group_name: (order, is_abelian, sorted_element_orders)
    "C1": (1, True, [1]),
    "C2": (2, True, [1, 2]),
    "C3": (3, True, [1, 3, 3]),
    "C4": (4, True, [1, 2, 4, 4]),
    "V4": (4, True, [1, 2, 2, 2]),
    "C5": (5, True, [1, 5, 5, 5, 5]),
    "C6": (6, True, [1, 2, 3, 3, 6, 6]),
    "S3": (6, False, [1, 2, 2, 2, 3, 3]),
    "C7": (7, True, [1, 7, 7, 7, 7, 7, 7]),
    "C8": (8, True, [1, 2, 4, 4, 8, 8, 8, 8]),
    "C4xC2": (8, True, [1, 2, 2, 2, 4, 4, 4, 4]),
    "C2xC2xC2": (8, True, [1, 2, 2, 2, 2, 2, 2, 2]),
    "D4": (8, False, [1, 2, 2, 2, 2, 2, 4, 4]),
    "Q8": (8, False, [1, 2, 4, 4, 4, 4, 4, 4]),
}


def _validate_group_table(order, tbl, group_name=None):
    if not _is_int(order) or order < 1:
        raise ValueError("group_algebra order must be positive int")
    if not isinstance(tbl, list) or len(tbl) != order:
        raise ValueError("group_algebra mul_table must have length order")
    expected = set(range(order))
    for row in tbl:
        if not isinstance(row, list) or len(row) != order:
            raise ValueError("group_algebra mul_table row wrong length")
        if any(not _is_int(x) or not (0 <= x < order) for x in row):
            raise ValueError("group_algebra mul_table entry out of range")
        if set(row) != expected:
            raise ValueError("group_algebra mul_table fails row Latin-square property")
    for j in range(order):
        col = [tbl[i][j] for i in range(order)]
        if set(col) != expected:
            raise ValueError("group_algebra mul_table fails column Latin-square property")
    ident = [e for e in range(order) if all(tbl[e][x] == x and tbl[x][e] == x for x in range(order))]
    if len(ident) != 1:
        raise ValueError("group_algebra mul_table must have a unique two-sided identity")
    e = ident[0]
    for a in range(order):
        ta = tbl[a]
        for b in range(order):
            ab = ta[b]
            tab = tbl[ab]
            tb = tbl[b]
            for c in range(order):
                if tab[c] != ta[tb[c]]:
                    raise ValueError("group_algebra mul_table fails associativity")
    if group_name is not None and group_name in _KNOWN_GROUP_INVARIANTS:
        exp_ord, exp_ab, exp_orders = _KNOWN_GROUP_INVARIANTS[group_name]
        is_ab = all(tbl[a][b] == tbl[b][a] for a in range(order) for b in range(order))
        elem_orders = []
        for a in range(order):
            cur = a
            k = 1
            while cur != e:
                cur = tbl[cur][a]
                k += 1
            elem_orders.append(k)
        elem_orders.sort()
        if order != exp_ord or is_ab != exp_ab or elem_orders != exp_orders:
            raise ValueError(
                f"group_algebra mul_table invariants (order={order}, abelian={is_ab}, "
                f"orders={elem_orders}) do not match declared group '{group_name}'"
            )


def _kronecker_pair(t1, t2, q):
    T1, da1, db1, dc1 = t1
    T2, da2, db2, dc2 = t2
    da, db, dc = da1 * da2, db1 * db2, dc1 * dc2
    T = [[[0] * dc for _ in range(db)] for _ in range(da)]
    for i1 in range(da1):
        for i2 in range(da2):
            i = i1 * da2 + i2
            for j1 in range(db1):
                for j2 in range(db2):
                    j = j1 * db2 + j2
                    for k1 in range(dc1):
                        v1 = T1[i1][j1][k1]
                        if not v1:
                            continue
                        base_k = k1 * dc2
                        row2 = T2[i2][j2]
                        for k2 in range(dc2):
                            v2 = row2[k2]
                            if v2:
                                T[i][j][base_k + k2] = (v1 * v2) % q
    return T, da, db, dc


def build_tensor(spec, q):
    if not isinstance(spec, dict) or "kind" not in spec:
        raise ValueError("tensor spec must be a dict with 'kind'")
    kind = spec["kind"]
    if kind == "poly":
        family, n, l = parse(spec["problem"])
        T, out = target(family, n, l, q)
        return T, n, n, out

    if kind == "matmul":
        m, n, p = spec.get("m"), spec.get("n"), spec.get("p")
        if not (_is_int(m) and _is_int(n) and _is_int(p)) or m < 1 or n < 1 or p < 1:
            raise ValueError("matmul requires positive integer m, n, p")
        da, db, dc = m * n, n * p, m * p
        T = [[[0] * dc for _ in range(db)] for _ in range(da)]
        for r in range(m):
            for c in range(n):
                for s in range(p):
                    T[r * n + c][c * p + s][r * p + s] = 1
        return T, da, db, dc

    if kind == "quotient":
        mod = spec.get("modulus")
        if not isinstance(mod, list) or len(mod) < 2:
            raise ValueError("quotient requires modulus of length >= 2")
        if any(not _is_int(c) for c in mod):
            raise ValueError("quotient modulus coefficients must be ints")
        coeffs = [c % q for c in mod]
        if coeffs[-1] != 1:
            raise ValueError("quotient modulus must be monic mod q")
        n = len(coeffs) - 1
        # Compute x^d mod f for d = 0..2n-2
        pows = []
        cur = [0] * n
        cur[0] = 1
        for _ in range(2 * n - 1):
            pows.append(cur)
            nxt = [0] + cur[:-1]
            top = cur[-1]
            if top:
                for k in range(n):
                    nxt[k] = (nxt[k] - top * coeffs[k]) % q
            cur = nxt
        T = [[[0] * n for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                T[i][j] = list(pows[i + j])
        return T, n, n, n

    if kind == "group_algebra":
        order = spec.get("order")
        tbl = spec.get("mul_table")
        _validate_group_table(order, tbl, group_name=spec.get("group"))
        T = [[[0] * order for _ in range(order)] for _ in range(order)]
        for i in range(order):
            for j in range(order):
                T[i][j][tbl[i][j]] = 1
        return T, order, order, order

    if kind == "kronecker":
        if "terms" in spec:
            terms = spec["terms"]
            if not isinstance(terms, list) or len(terms) < 2:
                raise ValueError("kronecker terms must have length >= 2")
            acc = build_tensor(terms[0], q)
            for nxt in terms[1:]:
                acc = _kronecker_pair(acc, build_tensor(nxt, q), q)
            return acc
        if "left" not in spec or "right" not in spec:
            raise ValueError("kronecker requires 'left' and 'right' or 'terms'")
        return _kronecker_pair(build_tensor(spec["left"], q), build_tensor(spec["right"], q), q)

    if kind == "direct_sum":
        terms = spec.get("terms")
        if not isinstance(terms, list) or len(terms) < 1:
            raise ValueError("direct_sum requires non-empty 'terms'")
        built = [build_tensor(t, q) for t in terms]
        da = sum(x[1] for x in built)
        db = sum(x[2] for x in built)
        dc = sum(x[3] for x in built)
        T = [[[0] * dc for _ in range(db)] for _ in range(da)]
        oa = ob = oc = 0
        for Tb, a, b, c in built:
            for i in range(a):
                for j in range(b):
                    for k in range(c):
                        if Tb[i][j][k]:
                            T[oa + i][ob + j][oc + k] = Tb[i][j][k]
            oa += a
            ob += b
            oc += c
        return T, da, db, dc

    if kind == "sparse":
        dims = spec.get("dims")
        if not isinstance(dims, list) or len(dims) != 3 or any(not _is_int(x) or x < 1 for x in dims):
            raise ValueError("sparse requires positive integer dims [da, db, dc]")
        da, db, dc = dims
        entries = spec.get("entries")
        if not isinstance(entries, list):
            raise ValueError("sparse requires entries list")
        T = [[[0] * dc for _ in range(db)] for _ in range(da)]
        seen = set()
        for e in entries:
            if not isinstance(e, list) or len(e) != 4 or any(not _is_int(x) for x in e):
                raise ValueError("sparse entry must be [i, j, k, val]")
            i, j, k, val = e
            if not (0 <= i < da and 0 <= j < db and 0 <= k < dc):
                raise ValueError("sparse coordinate out of bounds")
            if not (1 <= val < q):
                raise ValueError("sparse value must be in 1..q-1")
            if (i, j, k) in seen:
                raise ValueError("duplicate sparse coordinate")
            seen.add((i, j, k))
            T[i][j][k] = val
        return T, da, db, dc

    if kind == "dense":
        dims = spec.get("dims")
        if not isinstance(dims, list) or len(dims) != 3 or any(not _is_int(x) or x < 1 for x in dims):
            raise ValueError("dense requires positive integer dims [da, db, dc]")
        da, db, dc = dims
        vals = spec.get("values")
        if not isinstance(vals, list) or len(vals) != da:
            raise ValueError("dense values outer dimension mismatch")
        T = [[[0] * dc for _ in range(db)] for _ in range(da)]
        for i in range(da):
            row_a = vals[i]
            if not isinstance(row_a, list) or len(row_a) != db:
                raise ValueError("dense values second dimension mismatch")
            for j in range(db):
                row_b = row_a[j]
                if not isinstance(row_b, list) or len(row_b) != dc:
                    raise ValueError("dense values third dimension mismatch")
                for k in range(dc):
                    v = row_b[k]
                    if not _is_int(v) or not (0 <= v < q):
                        raise ValueError("dense entry out of 0..q-1")
                    T[i][j][k] = v
        return T, da, db, dc

    raise ValueError("unknown tensor kind " + str(kind))


def check(d):
    """Return (ok, message) for a scheme dictionary."""
    if not isinstance(d, dict):
        return False, "scheme must be a dict"
    if not _is_int(d.get("field")) and not isinstance(d.get("field"), int):
        return False, "field must be 2 or 3"
    q = int(d["field"])
    if q not in (2, 3):
        return False, "field must be 2 or 3"
    if "tensor" in d:
        try:
            T, da, db, dc = build_tensor(d["tensor"], q)
        except ValueError as exc:
            return False, "invalid tensor spec: %s" % exc
        if "dims" in d:
            dims = d["dims"]
            if not isinstance(dims, list) or len(dims) != 3 or any(not _is_int(x) for x in dims):
                return False, "dims must be [da, db, dc] of ints"
            if dims != [da, db, dc]:
                return False, "dims %s does not match tensor dims %s" % (dims, [da, db, dc])
    else:
        family, n, l = parse(d["problem"])
        T, dc = target(family, n, l, q)
        da = db = n
    u, v, w = d["u"], d["v"], d["w"]
    r = len(u)
    if not _is_int(d.get("rank")) or not (len(v) == r and len(w) == r and r == d["rank"]):
        return False, "rank does not match the number of terms"
    for t in range(r):
        if len(u[t]) != da or len(v[t]) != db or len(w[t]) != dc:
            return False, "wrong vector length in term %d" % t
        if any(type(x) is not int or not 0 <= x < q for x in u[t] + v[t] + w[t]):
            return False, "entry outside 0..q-1 in term %d" % t
        if not any(u[t]) or not any(v[t]) or not any(w[t]):
            return False, "all-zero factor vector in term %d" % t
    wrong = 0
    for i in range(da):
        for j in range(db):
            row = [0] * dc
            for t in range(r):
                c = (u[t][i] * v[t][j]) % q
                if c:
                    wt = w[t]
                    for k in range(dc):
                        row[k] += c * wt[k]
            tij = T[i][j]
            for k in range(dc):
                if (row[k] - tij[k]) % q != 0:
                    wrong += 1
    return wrong == 0, "valid, rank %d" % r if wrong == 0 else "INVALID, %d wrong tensor entries" % wrong


def _schoolbook_from_tensor(T, da, db, dc, q, name, spec=None):
    terms = [(i, j, k, T[i][j][k]) for i in range(da) for j in range(db) for k in range(dc) if T[i][j][k]]
    d = {
        "field": q,
        "problem": name,
        "rank": len(terms),
        "u": [[int(a == i) for a in range(da)] for i, _, _, _ in terms],
        "v": [[int(a == j) for a in range(db)] for _, j, _, _ in terms],
        "w": [[c * int(a == k) for a in range(dc)] for _, _, k, c in terms],
    }
    if spec is not None:
        d["tensor"] = spec
        d["dims"] = [da, db, dc]
    return d


def selftest(files):
    """Every valid file must be rejected after a single changed entry; schoolbook & tensor controls must pass."""
    bad = 0
    for q in (2, 3):
        for family, n, l in (("P", 3, None), ("T", 4, None), ("C", 5, None), ("Cneg", 4, None), ("M", 4, 6)):
            T, out = target(family, n, l, q)
            name = "M%d_%d" % (n, l) if family == "M" else "%s%d" % (family, n)
            d = _schoolbook_from_tensor(T, n, n, out, q, name)
            ok, _ = check(d)
            bad += not ok
            d["w"][0][0] = (d["w"][0][0] + 1) % q
            bad += check(d)[0]

    # Built-in positive and negative controls for all tensor kinds over F2 and F3
    s3_table = [
        [0, 1, 2, 3, 4, 5],
        [1, 2, 0, 5, 3, 4],
        [2, 0, 1, 4, 5, 3],
        [3, 4, 5, 0, 1, 2],
        [4, 5, 3, 2, 0, 1],
        [5, 3, 4, 1, 2, 0],
    ]
    for q in (2, 3):
        specs = [
            ("MatMul_2x2x2", {"kind": "matmul", "m": 2, "n": 2, "p": 2}),
            ("Quot_F4", {"kind": "quotient", "modulus": [1, 1, 1]}),
            ("Group_S3", {"kind": "group_algebra", "group": "S3", "order": 6, "mul_table": s3_table}),
            ("Poly_P2", {"kind": "poly", "problem": "P2"}),
            ("Kron_P2_P2", {"kind": "kronecker", "left": {"kind": "poly", "problem": "P2"}, "right": {"kind": "poly", "problem": "P2"}}),
            ("DS_P2_T2", {"kind": "direct_sum", "terms": [{"kind": "poly", "problem": "P2"}, {"kind": "poly", "problem": "T2"}]}),
            ("Sparse_2x2x2", {"kind": "sparse", "dims": [2, 2, 2], "entries": [[0, 0, 0, 1], [1, 1, 1, q - 1]]}),
            ("Dense_2x2x2", {"kind": "dense", "dims": [2, 2, 2], "values": [[[1, 0], [0, 1]], [[0, q - 1], [1, 0]]]}),
        ]
        for name, spec in specs:
            T, da, db, dc = build_tensor(spec, q)
            d = _schoolbook_from_tensor(T, da, db, dc, q, name, spec=spec)
            ok, _ = check(d)
            bad += not ok
            # 1-entry mutation must reject
            d_mut = copy.deepcopy(d)
            d_mut["w"][0][0] = (d_mut["w"][0][0] + 1) % q
            bad += check(d_mut)[0]
            # Zero-factor vector term added (sum stays identical via duplicate+negation or zero u) must reject
            d_zero = copy.deepcopy(d)
            d_zero["rank"] += 1
            d_zero["u"].append([0] * da)
            d_zero["v"].append([1] + [0] * (db - 1))
            d_zero["w"].append([1] + [0] * (dc - 1))
            bad += check(d_zero)[0]

        # Structural negative controls
        # 1) Wrong dims
        T_mm, da, db, dc = build_tensor({"kind": "matmul", "m": 2, "n": 2, "p": 2}, q)
        d_bad_dims = _schoolbook_from_tensor(T_mm, da, db, dc, q, "BadDims", spec={"kind": "matmul", "m": 2, "n": 2, "p": 2})
        d_bad_dims["dims"] = [da, db, dc + 1]
        bad += check(d_bad_dims)[0]

        # 2) Non-monic quotient modulus
        d_nonmonic = _schoolbook_from_tensor(T_mm, da, db, dc, q, "BadQuot", spec={"kind": "quotient", "modulus": [1, 1, 0]})
        bad += check(d_nonmonic)[0]

        # 3) Non-Latin and non-associative group_algebra
        T_s3, gs, _, _ = build_tensor({"kind": "group_algebra", "order": 6, "mul_table": s3_table}, q)
        bad_latin = copy.deepcopy(s3_table)
        bad_latin[0][0] = 1
        d_bad_latin = _schoolbook_from_tensor(T_s3, gs, gs, gs, q, "BadLatin", spec={"kind": "group_algebra", "order": 6, "mul_table": bad_latin})
        bad += check(d_bad_latin)[0]

        # Latin square that is non-associative (order 4 loop or swapped rows preserving Latin square)
        non_assoc = [
            [0, 1, 2, 3],
            [1, 0, 3, 2],
            [2, 3, 1, 0],
            [3, 2, 0, 1],
        ]
        # Swap (2,2),(2,3) -> still wait: row2=[2,3,1,0], row3=[3,2,0,1] is Z4; make row1=[1,3,0,2]? Check cols:
        # 0 1 2 3
        # 1 2 3 0  -> wait: let's test explicit non-assoc Latin square with identity 0:
        non_assoc = [
            [0, 1, 2, 3, 4],
            [1, 0, 3, 4, 2],
            [2, 4, 0, 1, 3],
            [3, 2, 4, 0, 1],
            [4, 3, 1, 2, 0],
        ]
        d_nonassoc = {
            "field": q,
            "problem": "BadAssoc",
            "tensor": {"kind": "group_algebra", "order": 5, "mul_table": non_assoc},
            "rank": 1,
            "u": [[1, 0, 0, 0, 0]],
            "v": [[1, 0, 0, 0, 0]],
            "w": [[1, 0, 0, 0, 0]],
        }
        bad += check(d_nonassoc)[0]

        # 4) Duplicate coordinate in sparse & wrong shape in dense
        d_dup_sparse = {
            "field": q,
            "problem": "DupSparse",
            "tensor": {"kind": "sparse", "dims": [2, 2, 2], "entries": [[0, 0, 0, 1], [0, 0, 0, 1]]},
            "rank": 1,
            "u": [[1, 0]],
            "v": [[1, 0]],
            "w": [[1, 0]],
        }
        bad += check(d_dup_sparse)[0]
        d_bad_dense = {
            "field": q,
            "problem": "BadDense",
            "tensor": {"kind": "dense", "dims": [2, 2, 2], "values": [[[1, 0], [0, 0]]]},
            "rank": 1,
            "u": [[1, 0]],
            "v": [[1, 0]],
            "w": [[1, 0]],
        }
        bad += check(d_bad_dense)[0]

        # 5) Boolean rank must be rejected
        d_bool_rank = {
            "field": q,
            "problem": "BoolRank",
            "tensor": {"kind": "sparse", "dims": [2, 2, 2], "entries": [[0, 0, 0, 1]]},
            "dims": [2, 2, 2],
            "rank": True,
            "u": [[1, 0]],
            "v": [[1, 0]],
            "w": [[1, 0]],
        }
        bad += check(d_bool_rank)[0]

    mutants = caught = 0
    for f in files:
        d = json.load(open(f))
        if not check(d)[0]:
            print(f, "is not valid, cannot be used for the self-test")
            bad += 1
            continue
        q = int(d["field"])
        for key in ("u", "v", "w"):
            for t in (0, len(d[key]) // 2, len(d[key]) - 1):
                for pos in (0, len(d[key][t]) - 1):
                    old = d[key][t][pos]
                    d[key][t][pos] = (old + 1) % q
                    mutants += 1
                    caught += not check(d)[0]
                    d[key][t][pos] = old
    print("self-test: schoolbook checks failed: %d, mutants rejected: %d of %d" % (bad, caught, mutants))
    return bad == 0 and caught == mutants


def main(argv):
    if "--selftest" in argv:
        return 0 if selftest([a for a in argv if a != "--selftest"]) else 1
    if not argv:
        print(__doc__)
        return 2
    failed = 0
    for f in argv:
        d = json.load(open(f))
        ok, msg = check(d)
        failed += not ok
        print("F%s %s: %s  (%s)" % (d["field"], d["problem"], msg, f))
    print("%d files, %d invalid" % (len(argv), failed))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
