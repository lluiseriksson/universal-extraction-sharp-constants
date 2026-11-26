"""
UNIV-EXTRACT-CERT-1.0 — AST-Audited Zero-Float Exact Rational Verifier for:
  Mode 1: Sharp constant triangle (25/16, 4/3, 2) for linear, half-quadratic, and fully-quadratic
          hypothesis testing on discrete distributions & non-commuting 2x2 rational PSD matrices;
  Mode 2: Strict quantitative sharpening of Regula & Cheng's 4*-universal one-shot LHL converse
          constant C_sharp(p) > 1/3 for all finite |Z| >= 2, regime transition p* = 1/8, and max 1/2 at |Z| in {4,5};
  Mode 3: Explicit finite-field 4*-universal hash families (GF(q) degree-3 polynomials for q in {2,3,4,5})
          with exact 4-wise collision verification, exact trace distance E_f Delta_f, and exact rational
          half-quadratic water-filling optimum pi_{|Z|/4}(X);
  Mode 4: Explicit 2*-universal and 2-universal hash families verifying Theorem C's sharpened strong-converse
          achievability bounds (1/2 * err(., 1/(|Z|-1)) and |Z|/(4(|Z|-1)) * err(., 1/|Z|)).

All arithmetic is strictly integer (`int`) and exact rational (`fractions.Fraction`).
No floating-point literals, float()/complex() casts, true-division '/', '**', or float libraries are permitted.

Author: Lluis Eriksson (with Google Antigravity assistance).
License: MIT.
"""

from __future__ import annotations

import ast
import hashlib
import json
import pathlib
from fractions import Fraction
from typing import Any


# ---------------------------------------------------------------------------
# Strict Type & Zero-Float AST Guards
# ---------------------------------------------------------------------------


def _is_strict_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _req_int(obj: dict[str, Any], key: str) -> int:
    if key not in obj or not _is_strict_int(obj[key]):
        raise ValueError(f"Expected strict int for '{key}', got {obj.get(key)!r}")
    return obj[key]


def _req_bool(obj: dict[str, Any], key: str) -> bool:
    if key not in obj or not isinstance(obj[key], bool):
        raise ValueError(f"Expected strict bool for '{key}', got {obj.get(key)!r}")
    return obj[key]


def _parse_frac(spec: Any, label: str) -> Fraction:
    if not isinstance(spec, list) or len(spec) != 2:
        raise ValueError(f"{label}: expected [num, den] list")
    num, den = spec
    if not (_is_strict_int(num) and _is_strict_int(den)) or den <= 0:
        raise ValueError(f"{label}: invalid rational pair {spec!r}")
    f = Fraction(num, den)
    if f.numerator != num or f.denominator != den:
        raise ValueError(f"{label}: {num}/{den} is not in lowest terms")
    return f


def _parse_frac_list(spec: Any, label: str) -> list[Fraction]:
    if not isinstance(spec, list) or len(spec) == 0:
        raise ValueError(f"{label}: expected nonempty list of rationals")
    return [_parse_frac(x, f"{label}[{i}]") for i, x in enumerate(spec)]


def _fdiv(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("Exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def _frac_pow(x: Fraction, e: int) -> Fraction:
    if not _is_strict_int(e) or e < 0:
        raise ValueError(f"Nonnegative int exponent required, got {e!r}")
    res = Fraction(1, 1)
    base = x
    k = e
    while k > 0:
        if k & 1:
            res = res * base
        base = base * base
        k >>= 1
    return res


def audit_zero_float_ast(py_path: pathlib.Path) -> tuple[bool, list[str]]:
    """Audit a Python source file for zero float/complex literals, '/', '**', or float libs."""
    src = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(py_path))
    violations: list[str] = []
    banned_imports = {"math", "cmath", "numpy", "scipy", "decimal", "statistics", "random"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex", "eval", "exec"}:
                violations.append(f"line {node.lineno}: call to {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {
                "fromhex", "as_integer_ratio", "from_float", "from_decimal"
            }:
                violations.append(f"line {node.lineno}: float method {node.func.attr}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: true-division '/' banned")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            violations.append(f"line {node.lineno}: '**' banned")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            violations.append(f"line {node.lineno}: augmented '/=' or '**=' banned")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    violations.append(f"line {node.lineno}: banned import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_imports:
                violations.append(f"line {node.lineno}: banned import-from '{node.module}'")
    return (len(violations) == 0, violations)


# ---------------------------------------------------------------------------
# Exact 2x2 Real Symmetric Matrix & Bures Lyapunov Algebra over Q
# ---------------------------------------------------------------------------

Mat2 = tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]


def _parse_sym2(spec: Any, label: str) -> Mat2:
    if not isinstance(spec, list) or len(spec) != 3:
        raise ValueError(f"{label}: expected [a00, a01, a11] symmetric 2x2 spec")
    a00 = _parse_frac(spec[0], f"{label}[0]")
    a01 = _parse_frac(spec[1], f"{label}[1]")
    a11 = _parse_frac(spec[2], f"{label}[2]")
    return ((a00, a01), (a01, a11))


def mat2_add(A: Mat2, B: Mat2) -> Mat2:
    return (
        (A[0][0] + B[0][0], A[0][1] + B[0][1]),
        (A[1][0] + B[1][0], A[1][1] + B[1][1]),
    )


def mat2_sub(A: Mat2, B: Mat2) -> Mat2:
    return (
        (A[0][0] - B[0][0], A[0][1] - B[0][1]),
        (A[1][0] - B[1][0], A[1][1] - B[1][1]),
    )


def mat2_scale(c: Fraction, A: Mat2) -> Mat2:
    return (
        (c * A[0][0], c * A[0][1]),
        (c * A[1][0], c * A[1][1]),
    )


def mat2_mul(A: Mat2, B: Mat2) -> Mat2:
    return (
        (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
        (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
    )


def mat2_trace(A: Mat2) -> Fraction:
    return A[0][0] + A[1][1]


def mat2_det(A: Mat2) -> Fraction:
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def mat2_is_psd(A: Mat2) -> bool:
    return A[0][0] >= 0 and A[1][1] >= 0 and mat2_det(A) >= 0


def mat2_is_pd(A: Mat2) -> bool:
    return A[0][0] > 0 and mat2_det(A) > 0


def mat2_bures_inv(Y: Mat2, X: Mat2) -> Mat2:
    """Solve (Y Z + Z Y)/2 = X exactly over Q for 2x2 real symmetric Y > 0 and X."""
    # Unknowns z00, z01, z11 satisfy linear 3x3 system:
    # (1) y00 z00 + y01 z01 = x00
    # (2) y01 z00 + (y00 + y11) z01 + y01 z11 = 2 x01
    # (3) y01 z01 + y11 z11 = x11
    y00, y01, y11 = Y[0][0], Y[0][1], Y[1][1]
    x00, x01, x11 = X[0][0], X[0][1], X[1][1]
    # Exact Gaussian elimination on 3x3 system:
    M = [
        [y00, y01, Fraction(0, 1), x00],
        [y01, y00 + y11, y01, Fraction(2, 1) * x01],
        [Fraction(0, 1), y01, y11, x11],
    ]
    for col in range(3):
        piv = None
        for r in range(col, 3):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular Bures Lyapunov operator J_Y")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, 4):
            M[col][j] = _fdiv(M[col][j], pv)
        for r in range(3):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, 4):
                    M[r][j] = M[r][j] - fac * M[col][j]
    z00, z01, z11 = M[0][3], M[1][3], M[2][3]
    Z: Mat2 = ((z00, z01), (z01, z11))
    # Verify exact residual (Y Z + Z Y)/2 == X
    lhs = mat2_scale(Fraction(1, 2), mat2_add(mat2_mul(Y, Z), mat2_mul(Z, Y)))
    if lhs != X:
        raise AssertionError("Bures Lyapunov residual nonzero")
    return Z


# ---------------------------------------------------------------------------
# Exact Discrete Hypothesis-Testing Errors & Half-Quadratic Water-Filling
# ---------------------------------------------------------------------------


def discrete_errors(p: list[Fraction], q: list[Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    """Return exact (err, hq_err, sq_err) for nonnegative discrete vectors p, q."""
    if len(p) != len(q):
        raise ValueError("Vectors p, q must have equal length")
    err = Fraction(0, 1)
    hq = Fraction(0, 1)
    sq = Fraction(0, 1)
    for a, b in zip(p, q):
        if a < 0 or b < 0:
            raise ValueError("Negative entries in discrete vectors")
        err += a if a <= b else b
        if b == 0:
            hq += Fraction(0, 1)
            sq += Fraction(0, 1)
        else:
            if a <= Fraction(2, 1) * b:
                hq += a - _fdiv(a * a, Fraction(4, 1) * b)
            else:
                hq += b
            sq += _fdiv(a * b, a + b)
    return err, hq, sq


def exact_pi_half_quadratic(p: list[Fraction], budget: Fraction) -> tuple[Fraction, list[Fraction]]:
    """
    Compute exact pi_budget(p || 1) = max { sum_x m_x p_x : 0 <= m_x <= 1, sum_x m_x^2 <= budget }
    for rational p_x >= 0 and rational budget > 0.
    By KKT: optimal m_x = min(1, lam * p_x) where lam > 0 satisfies sum_x m_x^2 = budget
    (or m_x = 1 for all p_x > 0 if #{x: p_x > 0} <= budget).
    Note: when budget is achieved with an irrational sqrt(lam), we verify the exact rational
    primal-dual pair (m_lo, R_dual) or return exact rational value when sqrt is rational!
    Here we compute the exact Lagrange dual inf_{r <= p} (sum (p_x - r_x) + sqrt(budget * sum r_x^2))
    or exact rational m_x when sum_{x not sat} p_x^2 / (budget - k) is a perfect rational square.
    """
    pos = [(i, x) for i, x in enumerate(p) if x > 0]
    if Fraction(len(pos), 1) <= budget:
        m = [Fraction(1, 1) if x > 0 else Fraction(0, 1) for x in p]
        return sum(p, Fraction(0, 1)), m
    # Sort descending by p_x and find exact active set k = #{x : m_x = 1}
    order = sorted(pos, key=lambda t: t[1], reverse=True)
    for k in range(len(order)):
        rem_budget = budget - Fraction(k, 1)
        if rem_budget <= 0:
            break
        tail_sq = sum((v * v for _, v in order[k:]), Fraction(0, 1))
        if tail_sq == 0:
            continue
        # Threshold: lam^2 = rem_budget / tail_sq.
        # Need lam * v_k <= 1 (and if k > 0, lam * v_{k-1} >= 1)
        lam_sq = _fdiv(rem_budget, tail_sq)
        vk = order[k][1]
        ok_hi = lam_sq * vk * vk <= Fraction(1, 1)
        ok_lo = True if k == 0 else (lam_sq * order[k - 1][1] * order[k - 1][1] >= Fraction(1, 1))
        if ok_hi and ok_lo:
            # Check if lam_sq is exact square of a rational
            num, den = lam_sq.numerator, lam_sq.denominator
            sn = _isqrt_exact(num)
            sd = _isqrt_exact(den)
            if sn is not None and sd is not None:
                lam = Fraction(sn, sd)
                m = [Fraction(0, 1)] * len(p)
                for idx, val in order[:k]:
                    m[idx] = Fraction(1, 1)
                for idx, val in order[k:]:
                    m[idx] = lam * val
                obj = sum((m[i] * p[i] for i in range(len(p))), Fraction(0, 1))
                return obj, m
            # Otherwise return exact squared tail info via sentinel exception handled by bracket verifier
            raise ValueError("IRRATIONAL_LAM")
    raise AssertionError("Failed to locate KKT active set for pi_budget")


def _isqrt_exact(n: int) -> int | None:
    if n < 0:
        return None
    if n == 0:
        return 0
    # Integer binary search for exact sqrt
    lo, hi = 1, n
    while lo <= hi:
        mid = (lo + hi) // 2
        sq = mid * mid
        if sq == n:
            return mid
        if sq < n:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def exact_pi_kkt_active_params(p: list[Fraction], budget: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """
    For ANY rational distribution p >= 0 and budget > 0, return exact rational (S_top, rem_budget, tail_sq)
    such that pi_budget(p || 1) = S_top + sqrt(rem_budget * tail_sq) EXACTLY!
    (If #{p_x > 0} <= budget, returns (sum(p), 0, 0).)
    """
    pos = sorted([x for x in p if x > 0], reverse=True)
    if Fraction(len(pos), 1) <= budget:
        return sum(pos, Fraction(0, 1)), Fraction(0, 1), Fraction(0, 1)
    for k in range(len(pos)):
        rem_budget = budget - Fraction(k, 1)
        if rem_budget <= 0:
            break
        tail_sq = sum((v * v for v in pos[k:]), Fraction(0, 1))
        if tail_sq == 0:
            continue
        lam_sq = _fdiv(rem_budget, tail_sq)
        ok_hi = lam_sq * pos[k] * pos[k] <= Fraction(1, 1)
        ok_lo = True if k == 0 else (lam_sq * pos[k - 1] * pos[k - 1] >= Fraction(1, 1))
        if ok_hi and ok_lo:
            s_top = sum(pos[:k], Fraction(0, 1))
            return s_top, rem_budget, tail_sq
    raise AssertionError("Failed to find KKT active set")


# ---------------------------------------------------------------------------
# Explicit Finite Fields GF(q) (q in {2, 3, 4, 5}) & Universal Hash Families
# ---------------------------------------------------------------------------


def gf_ops(q: int) -> tuple[list[list[int]], list[list[int]]]:
    """Return exact (add_table, mul_table) for GF(q), q in {2, 3, 4, 5}."""
    if q in (2, 3, 5):
        add_t = [[(a + b) % q for b in range(q)] for a in range(q)]
        mul_t = [[(a * b) % q for b in range(q)] for a in range(q)]
        return add_t, mul_t
    if q == 4:
        # GF(4) = F_2[t] / (t^2 + t + 1): elements 0=0, 1=1, 2=t, 3=t+1
        add_t = [[a ^ b for b in range(4)] for a in range(4)]
        mul_t = [
            [0, 0, 0, 0],
            [0, 1, 2, 3],
            [0, 2, 3, 1],
            [0, 3, 1, 2],
        ]
        return add_t, mul_t
    raise ValueError(f"Unsupported finite field order q={q}")


def build_gf_poly_hash_family(q: int, degree: int) -> list[list[int]]:
    """
    Build all polynomials of degree <= `degree` over GF(q), mapping X = GF(q) -> Z = GF(q).
    degree = 1 => strongly 2-universal (2*-universal) family of size q^2.
    degree = 3 => strongly 4-universal (4*-universal) family of size q^4.
    """
    add_t, mul_t = gf_ops(q)
    # Enumerate coefficient tuples (c0, c1, ..., c_degree) in GF(q)^(degree+1)
    coeffs_list: list[list[int]] = [[]]
    for _ in range(degree + 1):
        coeffs_list = [c + [v] for c in coeffs_list for v in range(q)]
    family: list[list[int]] = []
    for cs in coeffs_list:
        mapping = []
        for x in range(q):
            # Horner evaluation in GF(q)
            acc = 0
            for c in reversed(cs):
                acc = add_t[mul_t[acc][x]][c]
            mapping.append(acc)
        family.append(mapping)
    return family


def verify_k_star_universal(family: list[list[int]], x_size: int, z_size: int, k: int) -> None:
    """Exhaustively verify exact j*-universality for all 2 <= j <= k on all distinct j-tuples."""
    nf = len(family)
    if k >= 2:
        for x1 in range(x_size):
            for x2 in range(x1 + 1, x_size):
                cnt = sum(1 for f in family if f[x1] == f[x2])
                if Fraction(cnt, nf) != Fraction(1, z_size):
                    raise AssertionError(f"2*-universality failed on ({x1},{x2}): {cnt}/{nf}")
    if k >= 3 and x_size >= 3:
        for x1 in range(x_size):
            for x2 in range(x1 + 1, x_size):
                for x3 in range(x2 + 1, x_size):
                    cnt = sum(1 for f in family if f[x1] == f[x2] == f[x3])
                    if Fraction(cnt, nf) != Fraction(1, z_size * z_size):
                        raise AssertionError(f"3*-universality failed on ({x1},{x2},{x3}): {cnt}/{nf}")
    if k >= 4 and x_size >= 4:
        for x1 in range(x_size):
            for x2 in range(x1 + 1, x_size):
                for x3 in range(x2 + 1, x_size):
                    for x4 in range(x3 + 1, x_size):
                        cnt = sum(1 for f in family if f[x1] == f[x2] == f[x3] == f[x4])
                        if Fraction(cnt, nf) != Fraction(1, z_size * z_size * z_size):
                            raise AssertionError(f"4*-universality failed on ({x1},{x2},{x3},{x4}): {cnt}/{nf}")


def verify_2_universal_upper(family: list[list[int]], x_size: int, z_size: int) -> None:
    """Exhaustively verify Pr[f(x1) == f(x2)] <= 1/|Z| for all x1 != x2."""
    nf = len(family)
    for x1 in range(x_size):
        for x2 in range(x1 + 1, x_size):
            cnt = sum(1 for f in family if f[x1] == f[x2])
            if Fraction(cnt, nf) > Fraction(1, z_size):
                raise AssertionError(f"2-universality failed on ({x1},{x2}): {cnt}/{nf} > 1/{z_size}")


# ---------------------------------------------------------------------------
# Certificate Mode Verifiers (Modes 1–4)
# ---------------------------------------------------------------------------


def _verify_mode1_sharp_triangle(cert: dict[str, Any]) -> dict[str, Any]:
    submode = cert.get("submode")
    if submode == "discrete":
        p = _parse_frac_list(cert.get("p"), "p")
        q = _parse_frac_list(cert.get("q"), "q")
        claimed_err = _parse_frac(cert.get("claimed_err"), "claimed_err")
        claimed_hq = _parse_frac(cert.get("claimed_hq_err"), "claimed_hq_err")
        claimed_sq = _parse_frac(cert.get("claimed_sq_err"), "claimed_sq_err")
        err, hq, sq = discrete_errors(p, q)
        if err != claimed_err or hq != claimed_hq or sq != claimed_sq:
            raise AssertionError(f"Discrete error mismatch: got ({err},{hq},{sq}), claimed ({claimed_err},{claimed_hq},{claimed_sq})")
        # Verify full sharp triangle inequalities:
        if not (sq <= hq <= err):
            raise AssertionError("Ordering sq <= hq <= err violated")
        if Fraction(3, 1) * err > Fraction(4, 1) * hq:
            raise AssertionError("4/3 bound err <= (4/3)*hq violated")
        if Fraction(16, 1) * hq > Fraction(25, 1) * sq:
            raise AssertionError("25/16 bound hq <= (25/16)*sq violated")
        if err > Fraction(2, 1) * sq:
            raise AssertionError("2-bound err <= 2*sq violated")
        if cert.get("check_sharp_25_16"):
            if Fraction(16, 1) * hq != Fraction(25, 1) * sq:
                raise AssertionError("Expected exact 25/16 sharpness attainment")
        if cert.get("check_sharp_4_3"):
            if Fraction(3, 1) * err != Fraction(4, 1) * hq:
                raise AssertionError("Expected exact 4/3 sharpness attainment")
        return {
            "mode": "hq_fq_sharp_triangle_audit",
            "submode": "discrete",
            "err": str(err),
            "hq_err": str(hq),
            "sq_err": str(sq),
            "status": "PASS",
        }

    if submode == "noncommuting_2x2":
        A = _parse_sym2(cert.get("A"), "A")
        B = _parse_sym2(cert.get("B"), "B")
        claimed_sq = _parse_frac(cert.get("claimed_sq_err"), "claimed_sq_err")
        claimed_hq_ub = _parse_frac(cert.get("claimed_hq_upper"), "claimed_hq_upper")
        if not (mat2_is_psd(A) and mat2_is_psd(B) and mat2_is_pd(mat2_add(A, B))):
            raise ValueError("Require A >= 0, B >= 0, and A + B > 0")
        # Check non-commutativity if requested
        AB = mat2_mul(A, B)
        BA = mat2_mul(B, A)
        if cert.get("require_noncommuting") and AB == BA:
            raise AssertionError("Matrices A and B commute unexpectedly")
        Y = mat2_add(A, B)
        M0 = mat2_bures_inv(Y, A)
        I2: Mat2 = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1)))
        IM0 = mat2_sub(I2, M0)
        if not (mat2_is_psd(M0) and mat2_is_psd(IM0)):
            raise AssertionError("Bures PGM M0 failed 0 <= M0 <= I")
        # Exact sq_err = Tr((I-M0)^2 A) + Tr(M0^2 B) == Tr(A J_{A+B}^{-1}(B))
        sq1 = mat2_trace(mat2_mul(mat2_mul(IM0, IM0), A)) + mat2_trace(mat2_mul(mat2_mul(M0, M0), B))
        sq2 = mat2_trace(mat2_mul(A, IM0))
        if sq1 != sq2 or sq1 != claimed_sq:
            raise AssertionError(f"Non-commuting sq_err mismatch: {sq1}, {sq2}, claimed {claimed_sq}")
        # Verify Theorem A's explicit witness M_clip = (5/4) M0 when M0 <= (4/5) I (exact rational operator!):
        # Check 0 <= (5/4) M0 <= I, then compute Tr((I - M_clip) A) + Tr(M_clip^2 B) <= (25/16) sq_err!
        M_clip = mat2_scale(Fraction(5, 4), M0)
        if not mat2_is_psd(mat2_sub(I2, M_clip)):
            raise AssertionError("Test matrix M0 exceeds (4/5)I; use explicit witness M_witness")
        # Verify operator Loewner identity (25/16)(I - M0)^2 - (I - M_clip) == (1/16)(5 M0 - 3 I)^2 >= 0!
        lhs_loewner = mat2_sub(mat2_scale(Fraction(25, 16), mat2_mul(IM0, IM0)), mat2_sub(I2, M_clip))
        fiveM_minus_3I = mat2_sub(mat2_scale(Fraction(5, 1), M0), mat2_scale(Fraction(3, 1), I2))
        rhs_loewner = mat2_scale(Fraction(1, 16), mat2_mul(fiveM_minus_3I, fiveM_minus_3I))
        if lhs_loewner != rhs_loewner or not mat2_is_psd(lhs_loewner):
            raise AssertionError("Operator perfect-square Loewner identity failed")
        hq_ub = mat2_trace(mat2_mul(mat2_sub(I2, M_clip), A)) + mat2_trace(mat2_mul(mat2_mul(M_clip, M_clip), B))
        if hq_ub != claimed_hq_ub:
            raise AssertionError(f"Non-commuting hq_upper mismatch: got {hq_ub}, claimed {claimed_hq_ub}")
        if Fraction(16, 1) * hq_ub > Fraction(25, 1) * sq1:
            raise AssertionError("25/16 non-commuting bound violated")
        return {
            "mode": "hq_fq_sharp_triangle_audit",
            "submode": "noncommuting_2x2",
            "sq_err": str(sq1),
            "hq_upper": str(hq_ub),
            "status": "PASS",
        }

    raise ValueError(f"Unknown Mode 1 submode {submode!r}")


def _verify_mode2_sharp_4star_constant(cert: dict[str, Any]) -> dict[str, Any]:
    z_size = _req_int(cert, "z_size")
    if z_size < 2:
        raise ValueError("Require |Z| >= 2")
    p = Fraction(1, z_size)
    claimed_A = _parse_frac(cert.get("claimed_A"), "claimed_A")
    claimed_B = _parse_frac(cert.get("claimed_B"), "claimed_B")
    claimed_regime = cert.get("claimed_regime")
    claimed_C_lo = _parse_frac(cert.get("claimed_C_lo"), "claimed_C_lo")
    claimed_C_hi = _parse_frac(cert.get("claimed_C_hi"), "claimed_C_hi")
    if not (Fraction(1, 3) < claimed_C_lo <= claimed_C_hi):
        raise ValueError("Require 1/3 < claimed_C_lo <= claimed_C_hi")

    A = _frac_pow(Fraction(1, 1) - Fraction(2, 1) * p, 2) + Fraction(1, 2) * (Fraction(1, 1) - p)
    B_raw = Fraction(1, 1) - Fraction(6, 1) * p * (Fraction(1, 1) - p)
    B = (B_raw if B_raw > 0 else Fraction(0, 1)) + Fraction(3, 4) * (Fraction(1, 1) - p)
    if A != claimed_A or B != claimed_B:
        raise AssertionError(f"(A, B) mismatch: got ({A}, {B}), claimed ({claimed_A}, {claimed_B})")

    # Verify strict improvement over Regula-Cheng's (3/2)(1-p) and (9/4)(1-p)^2:
    rc_lim = Fraction(3, 2) * (Fraction(1, 1) - p)
    if not (A < rc_lim and B < rc_lim * rc_lim):
        raise AssertionError("Strict improvement over Regula-Cheng 1/3 failed")

    # Determine exact bottleneck M = max(A, sqrt(B)) via squared comparison A^2 vs B:
    if A * A >= B:
        actual_regime = "A_dominant"
        M_sq = A * A
        C_exact = _fdiv(Fraction(1, 1) - p, Fraction(2, 1) * A)
        if not (claimed_C_lo <= C_exact <= claimed_C_hi):
            raise AssertionError(f"C_sharp={C_exact} outside [{claimed_C_lo}, {claimed_C_hi}]")
    else:
        actual_regime = "sqrtB_dominant"
        M_sq = B
        # Verify C_sharp^2 = (1-p)^2 / (4 B) lies in [claimed_C_lo^2, claimed_C_hi^2]
        C_sq = _fdiv((Fraction(1, 1) - p) * (Fraction(1, 1) - p), Fraction(4, 1) * B)
        if not (claimed_C_lo * claimed_C_lo <= C_sq <= claimed_C_hi * claimed_C_hi):
            raise AssertionError(
                f"C_sharp^2={C_sq} outside [{claimed_C_lo * claimed_C_lo}, {claimed_C_hi * claimed_C_hi}]"
            )

    if claimed_regime != actual_regime:
        raise AssertionError(f"Regime mismatch: got {actual_regime}, claimed {claimed_regime}")

    # Verify sign-flip status
    if "claimed_sign_flip" in cert:
        sf = _req_bool(cert, "claimed_sign_flip")
        if sf != (B_raw <= 0):
            raise AssertionError(f"Sign-flip mismatch: B_raw={B_raw}")

    return {
        "mode": "four_star_converse_sharp_constant_audit",
        "z_size": z_size,
        "A": str(A),
        "B": str(B),
        "regime": actual_regime,
        "M_sq": str(M_sq),
        "status": "PASS",
    }


def _verify_mode3_explicit_4star_hash(cert: dict[str, Any]) -> dict[str, Any]:
    q = _req_int(cert, "field_q")
    p_dist = _parse_frac_list(cert.get("source_p"), "source_p")
    if len(p_dist) != q:
        raise ValueError(f"source_p must have length q={q}")
    if sum(p_dist, Fraction(0, 1)) != Fraction(1, 1) or any(x < 0 for x in p_dist):
        raise ValueError("source_p must be a valid probability distribution")
    claimed_avg_td = _parse_frac(cert.get("claimed_expected_trace_dist"), "claimed_expected_trace_dist")
    claimed_pi_lo = _parse_frac(cert.get("claimed_pi_lo"), "claimed_pi_lo")
    claimed_pi_hi = _parse_frac(cert.get("claimed_pi_hi"), "claimed_pi_hi")
    if not (0 <= claimed_pi_lo <= claimed_pi_hi):
        raise ValueError("Require 0 <= claimed_pi_lo <= claimed_pi_hi")

    family = build_gf_poly_hash_family(q, degree=3)
    verify_k_star_universal(family, q, q, k=min(4, q))

    # Compute exact expected trace distance E_f (1/2) ||p^f - u_Z||_1 over ALL q^4 hash functions
    u_z = Fraction(1, q)
    total_td = Fraction(0, 1)
    for f in family:
        bins = [Fraction(0, 1)] * q
        for x, px in enumerate(p_dist):
            bins[f[x]] += px
        td = Fraction(1, 2) * sum((abs(b - u_z) for b in bins), Fraction(0, 1))
        total_td += td
    avg_td = _fdiv(total_td, Fraction(len(family), 1))
    if avg_td != claimed_avg_td:
        raise AssertionError(f"Expected trace distance mismatch: got {avg_td}, claimed {claimed_avg_td}")

    # Exact pi_{|Z|/4}(p || 1) = S_top + sqrt(rem_budget * tail_sq)
    budget = Fraction(q, 4)
    s_top, rem_b, tail_sq = exact_pi_kkt_active_params(p_dist, budget)
    radicand = rem_b * tail_sq
    # Verify claimed_pi_lo <= s_top + sqrt(radicand) <= claimed_pi_hi using exact squared comparisons!
    if claimed_pi_hi < s_top:
        raise AssertionError("claimed_pi_hi < s_top")
    if (claimed_pi_hi - s_top) * (claimed_pi_hi - s_top) < radicand:
        raise AssertionError("pi_exact > claimed_pi_hi")
    if claimed_pi_lo > s_top and (claimed_pi_lo - s_top) * (claimed_pi_lo - s_top) > radicand:
        raise AssertionError("pi_exact < claimed_pi_lo")

    # Verify BOTH LHL upper bound avg_td <= pi_lo <= pi_exact AND our sharpened converse C_sharp(1/q) * pi_hi <= avg_td!
    if avg_td > claimed_pi_lo:
        raise AssertionError(f"LHL upper bound violated: avg_td={avg_td} > pi_lo={claimed_pi_lo}")
    p_inv = Fraction(1, q)
    A = _frac_pow(Fraction(1, 1) - Fraction(2, 1) * p_inv, 2) + Fraction(1, 2) * (Fraction(1, 1) - p_inv)
    B_raw = Fraction(1, 1) - Fraction(6, 1) * p_inv * (Fraction(1, 1) - p_inv)
    B = (B_raw if B_raw > 0 else Fraction(0, 1)) + Fraction(3, 4) * (Fraction(1, 1) - p_inv)
    M_sq = A * A if A * A >= B else B
    C_sq = _fdiv((Fraction(1, 1) - p_inv) * (Fraction(1, 1) - p_inv), Fraction(4, 1) * M_sq)
    # Check C_sharp * pi_hi <= avg_td <=> C_sq * pi_hi^2 <= avg_td^2
    if C_sq * claimed_pi_hi * claimed_pi_hi > avg_td * avg_td:
        raise AssertionError("Theorem B sharpened converse bound failed on explicit 4*-universal family!")

    return {
        "mode": "explicit_4star_hash_family_audit",
        "field_q": q,
        "family_size": len(family),
        "avg_td": str(avg_td),
        "status": "PASS",
    }


def _verify_mode4_strong_converse(cert: dict[str, Any]) -> dict[str, Any]:
    family_kind = cert.get("family_kind")
    z_size = _req_int(cert, "z_size")
    p_dist = _parse_frac_list(cert.get("source_p"), "source_p")
    x_size = len(p_dist)
    if sum(p_dist, Fraction(0, 1)) != Fraction(1, 1) or any(x < 0 for x in p_dist):
        raise ValueError("source_p must be a valid probability distribution")
    claimed_avg_err = _parse_frac(cert.get("claimed_expected_err"), "claimed_expected_err")
    claimed_sharp_lb = _parse_frac(cert.get("claimed_thmC_lb"), "claimed_thmC_lb")
    claimed_rc_lb = _parse_frac(cert.get("claimed_rc_lb"), "claimed_rc_lb")

    if family_kind == "gf_affine_2star":
        if x_size != z_size:
            raise ValueError("gf_affine_2star requires |X| == |Z| = q")
        family = build_gf_poly_hash_family(z_size, degree=1)
        verify_k_star_universal(family, x_size, z_size, k=2)
    elif family_kind == "explicit_2univ":
        raw_fam = cert.get("hash_family")
        if not isinstance(raw_fam, list) or len(raw_fam) == 0:
            raise ValueError("explicit_2univ requires nonempty hash_family list")
        family = []
        for idx, row in enumerate(raw_fam):
            if not isinstance(row, list) or len(row) != x_size:
                raise ValueError(f"hash_family[{idx}] must have length {x_size}")
            if not all(_is_strict_int(v) and 0 <= v < z_size for v in row):
                raise ValueError(f"hash_family[{idx}] entries must be ints in [0, {z_size})")
            family.append(row)
        verify_2_universal_upper(family, x_size, z_size)
    else:
        raise ValueError(f"Unknown family_kind {family_kind!r}")

    # Compute exact expected linear hypothesis-testing error E_f err(p^f || u_Z) = E_f sum_z min(p^f(z), 1/|Z|)
    u_z = Fraction(1, z_size)
    total_err = Fraction(0, 1)
    for f in family:
        bins = [Fraction(0, 1)] * z_size
        for x, px in enumerate(p_dist):
            bins[f[x]] += px
        total_err += sum((b if b <= u_z else u_z for b in bins), Fraction(0, 1))
    avg_err = _fdiv(total_err, Fraction(len(family), 1))
    if avg_err != claimed_avg_err:
        raise AssertionError(f"Expected err mismatch: got {avg_err}, claimed {claimed_avg_err}")

    # Compute exact err(p || k * 1_X) = sum_x min(p_x, k)
    err_1_over_z = sum((px if px <= Fraction(1, z_size) else Fraction(1, z_size) for px in p_dist), Fraction(0, 1))
    if family_kind == "gf_affine_2star":
        err_sharp = sum((px if px <= Fraction(1, z_size - 1) else Fraction(1, z_size - 1) for px in p_dist), Fraction(0, 1))
        actual_thmC_lb = Fraction(1, 2) * err_sharp
        actual_rc_lb = Fraction(1, 2) * err_1_over_z
    else:
        err_sharp = sum(
            (px if px <= Fraction(1, 2 * (z_size - 1)) else Fraction(1, 2 * (z_size - 1)) for px in p_dist),
            Fraction(0, 1),
        )
        actual_thmC_lb = Fraction(1, 2) * err_sharp
        actual_rc_lb = Fraction(1, 4) * err_1_over_z
        # Also verify the weaker closed-form scaling bound |Z|/(4(|Z|-1)) * err(p || 1/|Z|) <= actual_thmC_lb
        scaled_lb = Fraction(z_size, 4 * (z_size - 1)) * err_1_over_z
        if scaled_lb > actual_thmC_lb:
            raise AssertionError("Scaled factor bound exceeded exact Theorem C bound")

    if actual_thmC_lb != claimed_sharp_lb or actual_rc_lb != claimed_rc_lb:
        raise AssertionError(f"Bounds mismatch: got ({actual_thmC_lb}, {actual_rc_lb}), claimed ({claimed_sharp_lb}, {claimed_rc_lb})")
    if avg_err < actual_thmC_lb:
        raise AssertionError(f"Theorem C bound violated: avg_err={avg_err} < lb={actual_thmC_lb}")
    if actual_thmC_lb < actual_rc_lb:
        raise AssertionError("Theorem C bound not at least as tight as Regula-Cheng bound")
    if cert.get("require_strict_improvement") and not (actual_thmC_lb > actual_rc_lb):
        raise AssertionError("Expected strict improvement over Regula-Cheng bound")

    # Also verify Lemma 21 converse upper bound: avg_err <= 4 * sq_err(p || 1/|Z|) <= 4 * err(p || 1/|Z|)
    _, _, sq_1_over_z = discrete_errors(p_dist, [Fraction(1, z_size)] * x_size)
    if avg_err > Fraction(4, 1) * sq_1_over_z:
        raise AssertionError("Lemma 21 upper bound violated")

    return {
        "mode": "strong_converse_2univ_audit",
        "family_kind": family_kind,
        "avg_err": str(avg_err),
        "thmC_lb": str(actual_thmC_lb),
        "rc_lb": str(actual_rc_lb),
        "status": "PASS",
    }


def verify_certificate(cert: dict[str, Any]) -> dict[str, Any]:
    if not isinstance(cert, dict):
        raise ValueError("Certificate must be a JSON object")
    if cert.get("schema") != "UNIV-EXTRACT-CERT-1.0":
        raise ValueError(f"Unsupported schema {cert.get('schema')!r}")
    mode = cert.get("mode")
    if mode == "hq_fq_sharp_triangle_audit":
        return _verify_mode1_sharp_triangle(cert)
    if mode == "four_star_converse_sharp_constant_audit":
        return _verify_mode2_sharp_4star_constant(cert)
    if mode == "explicit_4star_hash_family_audit":
        return _verify_mode3_explicit_4star_hash(cert)
    if mode == "strong_converse_2univ_audit":
        return _verify_mode4_strong_converse(cert)
    raise ValueError(f"Unknown certificate mode {mode!r}")


def verify_directory(cert_dir: pathlib.Path) -> list[dict[str, Any]]:
    results = []
    for path in sorted(cert_dir.glob("*.json")):
        if path.name == "MANIFEST.sha256":
            continue
        data = json.loads(path.read_text(encoding="utf-8"))
        res = verify_certificate(data)
        res["file"] = path.name
        res["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
        results.append(res)
    return results


def main(argv: list[str] | None = None) -> int:
    import sys

    args = sys.argv[1:] if argv is None else argv
    self_path = pathlib.Path(__file__).resolve()
    ok_ast, errs = audit_zero_float_ast(self_path)
    if not ok_ast:
        print("AST ZERO-FLOAT AUDIT FAILED:")
        for e in errs:
            print("  -", e)
        return 1
    if not args:
        print("AST zero-float audit: PASS (pass certificate directory to verify)")
        return 0
    target = pathlib.Path(args[0])
    if target.is_dir():
        results = verify_directory(target)
        print(f"AST zero-float audit: PASS | Verified {len(results)} certificates: ALL PASS")
        for r in results:
            print(" ", json.dumps(r))
        return 0
    data = json.loads(target.read_text(encoding="utf-8"))
    res = verify_certificate(data)
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
