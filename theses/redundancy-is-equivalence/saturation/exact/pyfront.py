"""Python front end: the same term language, from Python source.

Every function body is executed symbolically, statement by statement:
assignments and augmented assignments to names, and if/else, whose two
branches are both executed and merged with (pyite cond then else) for
every name they assign differently. A statement outside this subset
ends the run for that function. Each final term is wrapped as (py t):
the 64-bit observer applied to a Python expression over the integers.

Usage: from pyfront import collect_py; collect_py(roots) -> {text: [sites]}
"""
import ast
import os

BIN = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "py//", ast.Mod: "py%",
       ast.BitAnd: "&", ast.BitOr: "|", ast.BitXor: "^"}
CMP = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}


class No(Exception):
    pass


def expr(e, env):
    if isinstance(e, ast.Constant) and type(e.value) is int:
        return str(e.value)
    if isinstance(e, ast.Constant) and type(e.value) is bool:
        return str(int(e.value))
    if isinstance(e, ast.Name):
        return env.get(e.id, e.id)
    if isinstance(e, ast.BinOp):
        a, b = expr(e.left, env), expr(e.right, env)
        if isinstance(e.op, ast.LShift):
            if isinstance(b, str) and b.isdigit() and int(b) < 256:
                return ("py<<", a, b)
            return ("py<<v", a, b)
        if isinstance(e.op, ast.RShift):
            return ("py>>", a, b)
        if type(e.op) in BIN:
            return (BIN[type(e.op)], a, b)
        raise No
    if isinstance(e, ast.UnaryOp):
        a = expr(e.operand, env)
        if isinstance(e.op, ast.USub):
            return ("neg", a)
        if isinstance(e.op, ast.Invert):
            return ("~", a)
        if isinstance(e.op, ast.UAdd):
            return a
        if isinstance(e.op, ast.Not):
            return ("pycmp==", a, "0")
        raise No
    if isinstance(e, ast.Compare) and len(e.ops) == 1 and type(e.ops[0]) in CMP:
        return ("pycmp" + CMP[type(e.ops[0])], expr(e.left, env), expr(e.comparators[0], env))
    if isinstance(e, ast.IfExp):
        return ("pyite", expr(e.test, env), expr(e.body, env), expr(e.orelse, env))
    if isinstance(e, ast.Subscript) and isinstance(e.value, ast.Name) and not isinstance(e.slice, ast.Slice):
        return ("pyidx", e.value.id, expr(e.slice, env))
    if isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and not e.keywords:
        return ("pycall", e.func.id, *[expr(x, env) for x in e.args])
    raise No


def run(stmts, env):
    """Execute statements; stop at the first one outside the subset."""
    for s in stmts:
        if isinstance(s, ast.Assign) and len(s.targets) == 1 and isinstance(s.targets[0], ast.Name):
            env[s.targets[0].id] = expr(s.value, env)
        elif isinstance(s, ast.AugAssign) and isinstance(s.target, ast.Name):
            fake = ast.BinOp(left=ast.Name(id=s.target.id), op=s.op, right=s.value)
            env[s.target.id] = expr(fake, env)
        elif isinstance(s, ast.If):
            c = expr(s.test, env)
            e1, e2 = dict(env), dict(env)
            ok1, ok2 = run(s.body, e1), run(s.orelse, e2)
            if not (ok1 and ok2):
                return False
            for v in set(e1) | set(e2):
                a, b = e1.get(v, v), e2.get(v, v)
                env[v] = a if a == b else ("pyite", c, a, b)
        elif isinstance(s, (ast.Expr, ast.Pass)):
            continue
        else:
            return False
    return True


def size(t):
    return 1 if isinstance(t, str) else 1 + sum(size(x) for x in t[1:])


def sexpr(t):
    if isinstance(t, str):
        return t
    h, *k = t
    if h in ("pycall", "pyidx"):
        return "(" + h + " " + k[0] + "".join(" " + sexpr(x) for x in k[1:]) + ")"
    return "(" + h + "".join(" " + sexpr(x) for x in k) + ")"


def collect_py(roots, skip=(".git", "node_modules", "target", "__pycache__")):
    terms = {}
    files = 0
    for root in roots:
        for d, ds, fs in os.walk(root):
            ds[:] = [x for x in ds if x not in skip]
            for fn in sorted(fs):
                if not fn.endswith(".py"):
                    continue
                p = os.path.join(d, fn)
                try:
                    tree = ast.parse(open(p, encoding="utf-8", errors="replace").read())
                except SyntaxError:
                    continue
                files += 1
                rel = os.path.relpath(p, os.path.dirname(root))
                # module-level integer constants are known values, not inputs
                consts = {}
                for s in tree.body:
                    if (isinstance(s, ast.Assign) and len(s.targets) == 1 and isinstance(s.targets[0], ast.Name)):
                        try:
                            v = expr(s.value, consts)
                        except No:
                            continue
                        if isinstance(v, str) and v.lstrip("-").isdigit():
                            consts[s.targets[0].id] = v
                for f in ast.walk(tree):
                    if not isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        continue
                    env = dict(consts)
                    try:
                        run(f.body, env)
                    except (No, RecursionError):
                        pass
                    for v, t in env.items():
                        if v in consts and t == consts[v]:
                            continue
                        if isinstance(t, str) or size(t) > 120:
                            continue
                        terms.setdefault("(py " + sexpr(t) + ")", []).append(f"{rel}:{f.name}:{v}")
    return terms, files
