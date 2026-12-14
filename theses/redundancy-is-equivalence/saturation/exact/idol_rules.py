"""Proved rules aimed at the Idol self-host compiler's open losses, checked
end to end through that compiler.

Each rule is proved for every 64-bit input with the same prover the store
uses (rules.prove; Idol's own operators: wrapping arithmetic, floored // and
%, ~ as exclusive or). With a clpi/idol checkout, each bench kernel the rule
touches is compiled twice by the checked-in self-host driver, as written and
with the rule applied to its source, the two printed results are compared,
and both are timed (best of 7) beside clang and gcc -O2 on the kernel's C
twin. A rule is offered to the compiler only if it is proved, the outputs
agree, and it is faster; the result says which.

    python3 idol_rules.py OUT.json [IDOL_CHECKOUT]
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from rules import prove  # noqa: E402

# (name, lhs, rhs, premises, [(kernel, source pattern, replacement)])
RULES = [
    ("xor_from_sum", ("-", ("+", "?0", "?1"), ("*", "2", ("&", "?0", "?1"))), ("^", "?0", "?1"), [],
     [("xsft", r"x = x \+ y - 2 \* \(x & y\)", "x = x ~ y")]),
    ("xor_from_or", ("-", ("|", "?0", "?1"), ("&", "?0", "?1")), ("^", "?0", "?1"), [], []),
    ("and_from_sum", ("-", ("+", "?0", "?1"), ("|", "?0", "?1")), ("&", "?0", "?1"), [], []),
    ("or_from_sum", ("-", ("+", "?0", "?1"), ("&", "?0", "?1")), ("|", "?0", "?1"), [], []),
    # the remainder from a quotient already in hand: the solver cannot close
    # 64-bit division here, and the compiler is slower with it on divd
    ("mod_from_div", ("-", "?0", ("*", ("//", "?0", "?1"), "?1")), ("%", "?0", "?1"), [],
     [("divm", r"r = i - q \* d", "r = i % d"), ("divd", r"d = x - q \* 10", "d = x % 10")]),
]


def best(cmd, n=7):
    t = []
    for _ in range(n):
        t0 = time.perf_counter()
        # a bench program's exit status is its result (mod 256), not an error
        p = subprocess.run(cmd, stdout=subprocess.DEVNULL)
        if p.returncode < 0:
            raise RuntimeError(f"{cmd[0]} terminated by signal {-p.returncode}; invalid benchmark execution")
        t.append(time.perf_counter() - t0)
    return round(min(t) * 1000, 1)


def observed_output(stdout, returncode):
    """A printed result from normal termination; positive exit values are valid."""
    value = stdout.strip()
    if returncode < 0 or not value:
        return None
    return f"{value} (exit {returncode})"


def kernel(idol, name, pat, rep, tmp):
    drv = os.path.join(idol, "bootstrap", "x86_64-linux", "idol-driver")
    src = open(os.path.join(idol, "bench", "programs", name + ".id")).read()
    new, n = re.subn(pat, rep, src)
    if not n:
        return {"kernel": name, "applied": 0}
    row = {"kernel": name, "applied": n}
    for tag, text in (("as_written", src), ("rule", new)):
        printed = re.sub(r"\n(\w+)\s*$", r"\nprint(\1)\n", text)   # the final value, printed
        exe = os.path.join(tmp, f"{name}_{tag}")
        for body, out in ((text, exe), (printed, exe + "_p")):
            p = subprocess.run([drv], input=("x86:\n" + body).encode(), capture_output=True)
            if p.returncode or not p.stdout:
                row[tag] = "refused"
                break
            with open(out, "wb") as f:
                f.write(p.stdout)
            os.chmod(out, 0o755)
        else:
            row[tag + "_ms"] = best([exe])
            q = subprocess.run([exe + "_p"], capture_output=True, text=True)
            row[tag + "_stdout"] = q.stdout.strip()
            row[tag + "_exit"] = q.returncode
            row[tag + "_out"] = observed_output(q.stdout, q.returncode)
    c = os.path.join(idol, "bench", "programs", name + ".c")
    for cc in ("clang", "gcc"):
        if shutil.which(cc) and os.path.exists(c):
            exe = os.path.join(tmp, f"{name}_{cc}")
            subprocess.run([cc, "-O2", "-o", exe, c], check=True)
            row[cc + "_O2_ms"] = best([exe])
    row["same_output"] = row.get("as_written_out") is not None and row.get("as_written_out") == row.get("rule_out")
    return row


def main(out, idol=None):
    res = []
    for name, l, r, pr, ks in RULES:
        t0 = time.time()
        v = prove(l, r, [], pr, timeout=60000)
        row = {"rule": name, "lhs": l, "rhs": r, "premises": pr, "proof": v, "seconds": round(time.time() - t0, 1)}
        if idol:
            with tempfile.TemporaryDirectory() as tmp:
                row["kernels"] = [kernel(idol, k, p, s, tmp) for k, p, s in ks]
        # offered only with evidence: proved, and on at least one kernel it
        # was applied to, the same output and faster on every such kernel
        ks_run = [k for k in row.get("kernels", []) if k.get("applied")]
        row["offer"] = v == "proved" and bool(ks_run) and all(
            k.get("same_output") and k.get("rule_ms", 1e9) < k.get("as_written_ms", 0) for k in ks_run)
        if v == "proved" and not ks_run:
            row["offer_reason"] = "unmeasured: no bench kernel uses it"
        res.append(row)
        print(json.dumps(row), flush=True)
    commit = None
    if idol:
        q = subprocess.run(["git", "-C", idol, "rev-parse", "HEAD"], capture_output=True, text=True)
        commit = q.stdout.strip() or None
    json.dump({"idol_commit": commit, "rules": res}, open(out, "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None)
