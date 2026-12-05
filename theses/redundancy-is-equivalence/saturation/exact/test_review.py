"""Regression tests for four soundness faults a review found in the front
ends and the lifting of loop matches. Each test builds the reviewer's own
counterexample and checks the fault is gone.

    python3 test_review.py      # prints one PASS or FAIL line per test
"""

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import units  # noqa: E402
from units import collect_all  # noqa: E402
from units import array_state, Ctx  # noqa: E402


def tree(files):
    d = tempfile.mkdtemp(prefix="review-")
    root = os.path.join(d, "lib")
    for rel, text in files.items():
        p = os.path.join(root, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "w").write(text)
    return root


def nested_ids():
    root = tree({"n/n.id": "f = (n, m)\n    i = 0\n    s = 0\n    while i < n\n        j = 0\n"
                           "        while j < m\n            s = s + j\n            j = j + 1\n"
                           "        i = i + 1\n    s\n"})
    us, _ = collect_all(root, [], [])
    loops = [u for u in us if u.kind == "loop"]
    ids = [u.uid for u in loops]
    return len(loops) >= 2 and len(set(ids)) == len(ids), f"{len(loops)} loops, ids {ids}"


def early_stop():
    root = tree({"p.py": "def g(x, y):\n    while x < 10:\n        x += y\n        break\n    return x\n\n"
                         "def h(x, y):\n    while x < 10:\n        x += y\n    return x\n"})
    us, _ = collect_all(None, [], [root])
    g = [u for u in us if u.kind == "loop" and ":g" in u.site]
    h = [u for u in us if u.kind == "loop" and ":h" in u.site]
    return not g and bool(h), f"loop units in g: {len(g)}, in h: {len(h)}"


def restricted_lift():
    import loops
    root = tree({"a/a.id": "f = (x, y, n)\n    while n > 0\n        x = (x & 4294967295) ^ y\n"
                           "        n = n - 1\n    x\n",
                 "b/b.id": "f = (x, y, n)\n    while n > 0\n        x = x ^ y\n        n = n - 1\n    x\n"})
    us, st = collect_all(root, [], [])
    log = {}
    lm = loops.match_all(us, "loop", log)
    cls = loops.classes_of(lm)
    loops.lift_atoms(us, cls)
    fm = loops.match_all(us, "fn", log)
    bad = [m for m in fm if {m["a"].site.split(":")[0], m["b"].site.split(":")[0]} == {"lib/a/a.id", "lib/b/b.id"}
           and not m.get("precondition") and all(d == "i64" for d in m["dom"].values())]
    return not bad, f"{len(lm)} loop matches ({[m.get('dom') for m in lm]}), {len(cls)} lifted classes, " \
                    f"{len(bad)} unrestricted function matches"


def mixed_compare():
    root = tree({"c/x.c": "int f(int x) { return x < 1U; }\nint g(int x) { return x < 1; }\n"})
    us, st = collect_all(None, [root], [])
    fs = {u.site.split(":")[-1]: u for u in us if u.kind == "fn"}
    f, g = fs.get("f"), fs.get("g")
    if not f or not g:
        return False, f"parsed {list(fs)}"
    from sem import ev
    tf, tg = f.comps.get("return"), g.comps.get("return")
    vf, vg = ev(tf, {"x": -1}, [0]), ev(tg, {"x": -1}, [0])
    return vf == 0 and vg == 1, f"x = -1: (x < 1U) = {vf} (C says 0), (x < 1) = {vg} (C says 1)"


def counter_step():
    # a fill loop: A[i] = A[i - 1] + 1. Stepping by one, it is a schedule;
    # stepping by two, A[i - 1] is a slot the loop never wrote, so no
    # schedule may be read off it. Likewise if the counter moves elsewhere.
    cond = ("lt", "i", "8")
    store = ("store", "A", "i", ("+", ("idx", "A", ("-", "i", "1")), "1"))
    env = {"i": "1"}
    ok1 = array_state(cond, [store, ("assign", "i", ("+", "i", "1"))], env, Ctx("id", "", [], {}))
    by2 = array_state(cond, [store, ("assign", "i", ("+", "i", "2"))], env, Ctx("id", "", [], {}))
    twice = array_state(cond, [("assign", "i", ("+", "i", "1")), store, ("assign", "i", ("+", "i", "1"))],
                        env, Ctx("id", "", [], {}))
    return ok1 is not None and by2 is None and twice is None, \
        f"step 1: {'schedule' if ok1 else 'none'}, step 2: {'schedule' if by2 else 'none'}, " \
        f"two increments: {'schedule' if twice else 'none'}"


def pyite_truth():
    # a Python condition beyond 64 bits keeps its truth; its low 64 bits
    # may not: at x = 0 the left side is 1, the right side 0
    from bv import decide
    r, env = decide("(py (pyite (+ x 18446744073709551616) 1 0))", "(py (pyite x 1 0))")
    return r != "equal", f"decide says {r} {env or ''}"


def store_after_schedule():
    # a loop that becomes a schedule still changes its array: the function
    # that writes A[0] = 9 first is not the one that reads A[0] untouched
    import loops
    root = tree({"a/a.id": "f = (A, x)\n    i = 0\n    while i < 2\n        A[i] = 9\n        i = i + 1\n"
                           "    A[0] + x\n",
                 "b/b.id": "f = (A, x)\n    A[0] + x\n"})
    us, st = collect_all(root, [], [])
    sch = [u for u in us if u.kind == "loop" and getattr(u, "schedule", None)]
    log = {}
    fm = loops.match_all(us, "fn", log)
    bad = [m for m in fm if {m["a"].site.split(":")[0], m["b"].site.split(":")[0]} == {"lib/a/a.id", "lib/b/b.id"}
           and loops.unconditional(m)]
    return bool(sch) and not bad, f"{len(sch)} scheduled loops, {len(bad)} unconditional matches of the two"


def nested_sequence():
    # two loops over one sequence, one inside the other, need two counters
    import ast
    src = "def f(seq):\n    s = 0\n    for x in seq:\n        for y in seq:\n            s += x * y\n    return s\n"
    ir = units.pyir(ast.parse(src).body[0].body)
    ks = []

    def walk(b):
        for st in b:
            if st[0] == "loop":
                ks.append(st[1][1])
                walk(st[2])
    walk(ir)
    return len(ks) == 2 and ks[0] != ks[1], f"loop counters {ks}"


if __name__ == "__main__":
    ok = True
    for t in (nested_ids, early_stop, restricted_lift, mixed_compare, counter_step, pyite_truth, store_after_schedule,
              nested_sequence):
        try:
            p, det = t()
        except Exception as e:  # a crash is a failure, with its reason
            p, det = False, f"{type(e).__name__}: {e}"
        ok &= p
        print("PASS" if p else "FAIL", t.__name__, "|", det)
    sys.exit(0 if ok else 1)
