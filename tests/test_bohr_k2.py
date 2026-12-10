import ast
import os
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "src"))

import verify_all


def test_ast_zero_float_python_audit():
    """Strict AST audit: verify_all.py has 0 floats, 0 true-divisions '/', 0 numeric imports."""
    path = os.path.join(REPO_ROOT, "src", "verify_all.py")
    with open(path, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=path)

    forbidden_imports = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath", "sympy", "torch"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Float/complex literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True-division '/' at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            raise AssertionError(f"Call to {node.func.id}() at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in forbidden_imports, f"Forbidden import {alias.name}"
        if isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in forbidden_imports, f"Forbidden import {node.module}"


def test_zero_float_c_source_audit():
    """Static audit: verify_tree_exact_int.c contains ZERO double/float/math.h tokens in code."""
    path = os.path.join(REPO_ROOT, "src", "verify_tree_exact_int.c")
    with open(path, "r", encoding="utf-8") as f:
        lines = f.readlines()
    in_comment = False
    for idx, line in enumerate(lines, 1):
        # Strip /* ... */ comments for code audit
        s = line
        while True:
            if in_comment:
                end = s.find("*/")
                if end == -1:
                    s = ""
                    break
                s = s[end + 2:]
                in_comment = False
            else:
                start = s.find("/*")
                if start == -1:
                    break
                end = s.find("*/", start + 2)
                if end == -1:
                    s = s[:start]
                    in_comment = True
                    break
                s = s[:start] + " " + s[end + 2:]
        for bad in ("double", "float", "math.h"):
            assert bad not in s, f"Forbidden token '{bad}' in C code at line {idx}: {s.strip()}"


def test_theorem1_algebraic_and_spectral():
    res = verify_all.verify_theorem1_algebraic()
    assert res["D_L"] == 77760
    assert res["ldl_pivots_positive"] == 5
    assert res["unc_s_lt_half"] is True
    assert res["unc_eta_lt_half"] is True


def test_theorem2_exact_upper_bounds():
    res = verify_all.verify_theorem2_upper_bound()
    assert len(res) == 2
    assert all(x["passed"] for x in res)


def test_theorem3_boundary_rigidity():
    res = verify_all.verify_theorem3_boundary(REPO_ROOT)
    assert res["n_boxes"] == 75
    assert res["margin_ulps"] > 0


def test_theorem1_full_exact_int_tree():
    res = verify_all.verify_theorem1_tree(REPO_ROOT)
    assert res["splits"] == 1285397
    assert res["leaves"] == 1285413
    assert "FAILURES=0" in res["c_verifier_stdout"]
