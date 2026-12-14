"""Focused regressions for the exact saturation review findings.

    python3 test_exact_findings.py  # one PASS or FAIL line per finding
"""

import os
import sys
import tempfile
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


def content_cache_invalidation():
    with tempfile.TemporaryDirectory(prefix="exact-cache-review-") as d:
        root = os.path.join(d, "corpus")
        os.mkdir(root)
        source = os.path.join(root, "sample.c")
        with open(source, "wb") as f:
            f.write(b"first\n")
        original = os.stat(source)
        os.utime(source, ns=(original.st_atime_ns, 1_700_000_000_000_000_000))
        original_mtime = os.stat(source).st_mtime_ns
        original_atime = os.stat(source).st_atime_ns
        cache = os.path.join(d, "units-cache")
        checkpoint_dir = os.path.join(d, "store")
        os.mkdir(checkpoint_dir)
        checkpoint = os.path.join(checkpoint_dir, "store.ckpt")
        collected = []

        def collect(*_args):
            collected.append(len(collected) + 1)
            return [collected[-1]], {}

        with patch.dict(os.environ, {"UNITS_CACHE": cache}), patch.object(units, "collect_all", side_effect=collect):
            first = units.collect_cached(None, [root], [])
            old_key = store._ckpt_key([root])
            store._ckpt_save(checkpoint, {"key": old_key, "store": {}})

            # Metadata-only edits retain the same identity; content edits do not.
            os.utime(source, ns=(original_atime, original_mtime + 5_000_000))
            metadata_only = units.collect_cached(None, [root], [])
            metadata_key = store._ckpt_key([root])

            with open(source, "wb") as f:
                f.write(b"other\n")
            os.utime(source, ns=(original_atime, original_mtime))
            new_key = store._ckpt_key([root])
            changed = units.collect_cached(None, [root], [])
            stale_checkpoint = store._ckpt_load(checkpoint, new_key)

        ok = (first == ([1], {}) and metadata_only == first and metadata_key == old_key
              and os.stat(source).st_size == len(b"first\n")
              and os.stat(source).st_mtime_ns == original_mtime
              and new_key != old_key and changed == ([2], {})
              and len(collected) == 2 and stale_checkpoint is None)
        return ok, (f"same-size/same-mtime source edit reparsed ({len(collected)} parses); "
                    f"checkpoint key changed and stale checkpoint rejected")


if __name__ == "__main__":
    ok = True
    for test in (sealed_rule_fire, process_results, content_cache_invalidation):
        try:
            passed, detail = test()
        except Exception as e:
            passed, detail = False, f"{type(e).__name__}: {e}"
        ok &= passed
        print("PASS" if passed else "FAIL", test.__name__, "|", detail)
    sys.exit(0 if ok else 1)
