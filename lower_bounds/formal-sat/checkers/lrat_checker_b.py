#!/usr/bin/env python3
"""
Independent, zero-dependency ASCII LRAT proof checker in pure Python.
Verifies RUP and RAT derivations from a DIMACS CNF to the empty clause [].
"""

import sys
import time


def parse_dimacs(cnf_path: str):
    clauses = {}
    cid = 0
    with open(cnf_path, "r") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c") or s.startswith("p"):
                continue
            lits = [int(x) for x in s.split()]
            assert lits[-1] == 0
            cid += 1
            clauses[cid] = tuple(lits[:-1])
    return clauses


def verify_lrat(cnf_path: str, lrat_path: str):
    t0 = time.perf_counter()
    clauses = parse_dimacs(cnf_path)
    n_orig = len(clauses)
    n_added = 0
    n_deleted = 0
    derived_empty = False

    with open(lrat_path, "r") as f:
        for lineno, line in enumerate(f, 1):
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            toks = s.split()
            cid = int(toks[0])
            if toks[1] == "d":
                for tok in toks[2:]:
                    did = int(tok)
                    if did == 0:
                        break
                    clauses.pop(did, None)
                    n_deleted += 1
                continue

            # Clause addition: cid l1 l2 ... 0 h1 h2 ... 0
            ints = [int(x) for x in toks[1:]]
            z1 = ints.index(0)
            new_cl = tuple(ints[:z1])
            hints = ints[z1 + 1 :]
            assert hints[-1] == 0
            hints = hints[:-1]

            # Build assignment: assume negation of new_cl
            assigned = set()
            taut = False
            for lit in new_cl:
                if lit in assigned:
                    taut = True
                    break
                assigned.add(-lit)

            if not taut:
                # Split hints into initial RUP hints and optional RAT blocks (starting with negative id)
                rup_hints = []
                rat_blocks = []
                cur_rat = None
                for h in hints:
                    if h < 0:
                        if cur_rat is not None:
                            rat_blocks.append(cur_rat)
                        cur_rat = (-h, [])
                    else:
                        if cur_rat is None:
                            rup_hints.append(h)
                        else:
                            cur_rat[1].append(h)
                if cur_rat is not None:
                    rat_blocks.append(cur_rat)

                def propagate(base_assigned, hint_list):
                    asg = set(base_assigned)
                    for hid in hint_list:
                        cl = clauses[hid]
                        unassigned = []
                        sat = False
                        for l in cl:
                            if l in asg:
                                sat = True
                                break
                            if -l not in asg:
                                unassigned.append(l)
                        if sat:
                            continue
                        if len(unassigned) == 0:
                            return True, asg  # conflict!
                        elif len(unassigned) == 1:
                            asg.add(unassigned[0])
                        else:
                            raise ValueError(
                                f"Line {lineno} (cid={cid}): hint {hid} not unit ({len(unassigned)} unassigned)"
                            )
                    return False, asg

                conflict, base_asg = propagate(assigned, rup_hints)
                if not conflict:
                    if not rat_blocks:
                        raise ValueError(f"Line {lineno} (cid={cid}): RUP failed (no conflict) and no RAT hints")
                    # Check RAT on pivot new_cl[0]
                    assert len(new_cl) > 0
                    piv = new_cl[0]
                    neg_piv = -piv
                    checked_ids = set()
                    for rid, r_hints in rat_blocks:
                        checked_ids.add(rid)
                        rcl = clauses[rid]
                        assert neg_piv in rcl, f"Line {lineno}: RAT clause {rid} missing {neg_piv}"
                        asg_r = set(base_asg)
                        early_conflict = False
                        for l in rcl:
                            if l == neg_piv:
                                continue
                            if l in asg_r:
                                early_conflict = True
                                break
                            asg_r.add(-l)
                        if not early_conflict:
                            c_ok, _ = propagate(asg_r, r_hints)
                            if not c_ok:
                                raise ValueError(f"Line {lineno} (cid={cid}): RAT check failed on {rid}")
                    # Verify every active clause containing -piv was either checked or already satisfied under base_asg!
                    for active_id, acl in clauses.items():
                        if neg_piv in acl and active_id not in checked_ids:
                            # Must be blocked/tautological or already satisfied by base_asg (wait: checking -l in base_asg for some l != neg_piv means assigning ~acl hits contradiction!)
                            if not any((l != neg_piv and l in base_asg) for l in acl):
                                raise ValueError(
                                    f"Line {lineno} (cid={cid}): missing RAT witness for active clause {active_id}"
                                )

            clauses[cid] = new_cl
            n_added += 1
            if len(new_cl) == 0:
                derived_empty = True
                break

    dt = time.perf_counter() - t0
    if not derived_empty:
        raise ValueError("LRAT proof did not derive the empty clause!")
    return {
        "valid": True,
        "orig_clauses": n_orig,
        "added_clauses": n_added,
        "deleted_clauses": n_deleted,
        "verify_seconds": dt,
    }


if __name__ == "__main__":
    res = verify_lrat(sys.argv[1], sys.argv[2])
    print("LRAT VERIFIED:", res)
