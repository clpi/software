"""The forcing rule, as a library: replace search with direct execution
where a schema already forces one answer.

This follows the contract the proof-DAG work landed in idol-lib
(metamath/contract.md, PR 48, db528a9b): a consumer supplies a schema, an
instance with its context, and a side-condition check, and gets back a
forced value, a refusal, or UNKNOWN. Never a verdict it did not check in
the current context, and never one carried over from another instance.

A schema here is a pattern tree whose leaves may be holes (`?name`).

1. Certificate (once per schema, no instance data): one linear scan finds,
   for each hole, the positions where it occurs in the pattern. A hole the
   output or the side conditions need, but that no position pins, has no
   certificate: every use answers UNKNOWN (the caller falls back to
   general search). Building the certificate never searches.
2. Extraction (per use): walk the pattern and the instance together and
   read each hole's value off its first pinning position, checking the
   value has the hole's type code (a constant, say), as Metamath checks
   the typecode of a floating hypothesis. A node whose
   operator is commutative can bind its children two ways; when both
   orientations fit with different values, the instance does not force one
   answer, and the use answers UNKNOWN rather than guessing.
3. Binding check (per use, against this instance's context): every other
   occurrence of a hole must equal the extracted value, and every side
   condition is evaluated on this instance's own context. Failure is a
   refusal for this instance only.

Uniqueness: if any binding s' makes the pattern equal the instance, then
s' equals the extracted binding on every pinned hole, because each pinned
hole's value is read off a position the instance fixes. With commutative
nodes, uniqueness holds exactly when only one orientation fits, which is
why two fits with different values give UNKNOWN.
"""

FORCED, REFUSED, UNKNOWN = "forced", "refused", "UNKNOWN"


def is_hole(x):
    return isinstance(x, str) and x.startswith("?")


class Schema:
    def __init__(self, name, pattern, needs=(), comm=(), build=None, side=None, kinds=None):
        """pattern: the tree to match. needs: holes the output or the side
        conditions read. comm: operators whose two children may be swapped.
        build(binding) -> value; side(binding, context) -> True, or a
        reason string for a refusal."""
        self.name, self.pattern, self.comm = name, pattern, set(comm)
        self.build, self.side = build, side
        # a hole's type code: what its pinning position must hold (as the
        # head symbol of a Metamath $f position); checked during extraction
        self.kinds = kinds or {}
        self.positions = {}
        self._scan(pattern, ())
        self.missing = sorted(h for h in needs if h not in self.positions)
        self.certified = not self.missing

    def _scan(self, t, path):
        if is_hole(t):
            self.positions.setdefault(t, []).append(path)
        elif isinstance(t, tuple):
            for i, x in enumerate(t[1:], 1):
                self._scan(x, path + (i,))

    def extract(self, inst):
        """The binding the instance forces, or (None, reason)."""
        res = []

        def go(p, t, b):
            if is_hole(p):
                k = self.kinds.get(p)
                if k is not None and not k(t):
                    return []
                if p in b:
                    return [b] if b[p] == t else []
                nb = dict(b)
                nb[p] = t
                return [nb]
            if not isinstance(p, tuple):
                return [b] if p == t else []
            if not isinstance(t, tuple) or t[0] != p[0] or len(t) != len(p):
                return []
            orders = [tuple(range(1, len(p)))]
            if p[0] in self.comm and len(p) == 3:
                orders.append((2, 1))
            outs = []
            for order in orders:
                bs = [b]
                for pi, ti in zip(range(1, len(p)), order):
                    bs = [nb for x in bs for nb in go(p[pi], t[ti], x)]
                    if not bs:
                        break
                outs += bs
            return outs

        res = go(self.pattern, inst, {})
        distinct = []
        for b in res:
            if b not in distinct:
                distinct.append(b)
        if not distinct:
            return None, "no match"
        if len(distinct) > 1:
            return None, "ambiguous"
        return distinct[0], None

    def use(self, inst, context=None):
        """forced value, refused, or UNKNOWN; checked in this context only."""
        if not self.certified:
            return UNKNOWN, f"no certificate: {', '.join(self.missing)} unpinned"
        b, why = self.extract(inst)
        if b is None:
            return (UNKNOWN, why) if why == "ambiguous" else (REFUSED, why)
        if self.side is not None:
            ok = self.side(b, context)
            if ok is not True:
                return REFUSED, ok if isinstance(ok, str) else "side condition"
        return FORCED, (self.build(b) if self.build else b)
