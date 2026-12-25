"""Focused regressions for the exact saturation review findings.

    python3 test_exact_findings.py  # one PASS or FAIL line per finding
"""

import os
import re
import sys
import types
from unittest.mock import patch

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
try:
    import z3  # noqa: F401
except ModuleNotFoundError:
    # These tests exercise cache and process-result contracts, not the solver.
    sys.modules["z3"] = types.ModuleType("z3")

import gate_exact  # noqa: E402
import idol_rules  # noqa: E402
import store  # noqa: E402
import units  # noqa: E402


def sealed_rule_fire():
    cases = (
        ({"rules": 3}, False),
        ({"rules": 3, "rewrites_using_one": 1, "rules_that_fired": 0, "steps": 1}, False),
        ({"rules": 3, "rewrites_using_one": 0, "rules_that_fired": 1, "steps": 1}, False),
        ({"rules": 3, "rewrites_using_one": 1, "rules_that_fired": 1, "steps": 1}, True),
    )
    bad = [data for data, expected in cases if gate_exact.discovered_rules_fired(data) != expected]
    return not bad, f"{len(cases) - len(bad)}/{len(cases)} discovery evidence cases"


def process_results():
    if idol_rules.observed_output("", -11) is not None:
        return False, "empty output after signal accepted"
    if idol_rules.observed_output("8\n", -11) is not None:
        return False, "printed output after signal accepted"
    expected = "8 (exit 7)"
    if idol_rules.observed_output("8\n", 7) != expected:
        return False, "positive exit status rejected"
    if idol_rules.observed_output("8\n", 8) == expected:
        return False, "different positive exit statuses conflated"

    from types import SimpleNamespace

    with patch.object(idol_rules.subprocess, "run", return_value=SimpleNamespace(returncode=7)), \
            patch.object(idol_rules.time, "perf_counter", side_effect=(1.0, 1.002)):
        timed = idol_rules.best(["bench"], n=1)
    if timed != 2.0:
        return False, f"positive result status not benchmarked ({timed} ms)"

    try:
        with patch.object(idol_rules.subprocess, "run", return_value=SimpleNamespace(returncode=-11)), \
                patch.object(idol_rules.time, "perf_counter", side_effect=(1.0, 1.002)):
            idol_rules.best(["bench"], n=1)
    except RuntimeError as e:
        if "signal 11" not in str(e):
            return False, f"unexpected signal diagnostic: {e}"
    else:
        return False, "signal-terminated benchmark accepted"
    return True, "signal results rejected; positive exit 7 preserved and timed"


def no_pickle():
    """No code here loads or writes a pickle: there is no cache or
    checkpoint a file someone else wrote could run code through."""
    here = os.path.dirname(os.path.abspath(__file__))
    hits = []
    for f in sorted(os.listdir(here)):
        if f.endswith((".py", ".sh")) and f != os.path.basename(__file__):
            for i, line in enumerate(open(os.path.join(here, f)), 1):
                if re.search(r"\bpickle\b|\bmarshal\.load|\bshelve\b", line):
                    hits.append(f"{f}:{i}")
    return not hits, f"pickle, marshal or shelve uses: {hits or 'none'}"


def library_wanted():
    """A library that keeps only the looked-up keys of its last level
    (synth.Library's wanted, Dec 25) answers every one of them as the
    library keeping every key does, and counts the same behaviours."""
    import random
    import synth
    pick = random.Random(7)
    for doms, consts in (((("x0", "u8"), ("x1", "i32")), (-1, 0, 1, 3, 7, 8)),
                         ((("x0", "i64"), ("x1", "i64"), ("x2", "u16")), (-1, 0, 1, 2, 4, 15, 16))):
        lk = (doms, consts)
        vals = synth.Synth.inputs(lk)
        whole = synth.Library(vals, list(consts))
        keys = list(whole.best)
        want = set(pick.sample(keys, 2000)) | {keys[0], keys[-1], (12345, 678)}
        part = synth.Library(vals, list(consts), wanted=want)
        bad = [k for k in want if whole.get(k) != part.get(k)]
        if bad or whole.nterms != part.nterms:
            return False, f"{len(bad)} keys differ, counts {whole.nterms} vs {part.nterms}"
        if len(part.best) * 4 > len(whole.best):
            return False, f"kept {len(part.best)} of {len(whole.best)} keys"
    return True, "every looked-up key and the behaviour count equal on two libraries"


if __name__ == "__main__":
    ok = True
    for test in (sealed_rule_fire, process_results, no_pickle, library_wanted):
        try:
            passed, detail = test()
        except Exception as e:
            passed, detail = False, f"{type(e).__name__}: {e}"
        ok &= passed
        print("PASS" if passed else "FAIL", test.__name__, "|", detail)
    sys.exit(0 if ok else 1)
