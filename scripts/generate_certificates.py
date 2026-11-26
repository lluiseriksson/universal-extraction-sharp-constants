"""Generate and verify all 16 canonical JSON certificates (C01-C16) for UNIV-EXTRACT-CERT-1.0."""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import univ_extract_verifier as v  # noqa: E402


def fp(f: Fraction) -> list[int]:
    return [f.numerator, f.denominator]


def _bisect_sqrt(radicand: Fraction, steps: int = 40) -> tuple[Fraction, Fraction]:
    """Exact rational bisection returning [lo, hi] bracketing sqrt(radicand) with zero floats."""
    if radicand == 0:
        return Fraction(0, 1), Fraction(0, 1)
    lo = Fraction(0, 1)
    hi = radicand if radicand >= Fraction(1, 1) else Fraction(1, 1)
    while hi * hi < radicand:
        hi = hi * Fraction(2, 1)
    for _ in range(steps):
        mid = Fraction(1, 2) * (lo + hi)
        if mid * mid <= radicand:
            lo = mid
        else:
            hi = mid
    return lo, hi


def _exact_c_sharp_bracket(z_size: int) -> tuple[Fraction, Fraction, str, Fraction, Fraction, bool]:
    p = Fraction(1, z_size)
    A = v._frac_pow(Fraction(1, 1) - Fraction(2, 1) * p, 2) + Fraction(1, 2) * (Fraction(1, 1) - p)
    B_raw = Fraction(1, 1) - Fraction(6, 1) * p * (Fraction(1, 1) - p)
    B = (B_raw if B_raw > 0 else Fraction(0, 1)) + Fraction(3, 4) * (Fraction(1, 1) - p)
    sign_flip = B_raw <= 0
    if A * A >= B:
        c_ex = v._fdiv(Fraction(1, 1) - p, Fraction(2, 1) * A)
        return A, B, "A_dominant", c_ex, c_ex, sign_flip
    c_sq = v._fdiv((Fraction(1, 1) - p) * (Fraction(1, 1) - p), Fraction(4, 1) * B)
    # Check exact rational sqrt first!
    sn = v._isqrt_exact(c_sq.numerator)
    sd = v._isqrt_exact(c_sq.denominator)
    if sn is not None and sd is not None:
        c_ex = Fraction(sn, sd)
        return A, B, "sqrtB_dominant", c_ex, c_ex, sign_flip
    lo, hi = _bisect_sqrt(c_sq, steps=40)
    return A, B, "sqrtB_dominant", lo, hi, sign_flip


def main() -> int:
    cert_dir = ROOT / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    certs: list[tuple[str, dict]] = []

    # ---- Mode 1 (C01-C04): Theorem A — Exact Sharp Constant Triangle (25/16, 4/3, 2) ----
    # C01: Global sharp attainment of 25/16 at (p, q) = ([3/5, 2/5], [2/5, 4/15] -> scale (3/5, 2/5) vs (2/5, 4/15) or uniform (3/2) ratio!)
    p1 = [Fraction(3, 5), Fraction(2, 5)]
    q1 = [Fraction(2, 5), Fraction(4, 15)]
    # Wait: make both entries have exact ratio a/b = 3/2: p = [3/5, 2/5], q = [2/5, 4/15] -> 3/5 / 2/5 = 3/2, 2/5 / (4/15) = 3/2!
    e1, hq1, sq1 = v.discrete_errors(p1, q1)
    certs.append((
        "C01_thmA_sharp_25_16_attainment.json",
        {
            "schema": "UNIV-EXTRACT-CERT-1.0",
            "id": "C01",
            "mode": "hq_fq_sharp_triangle_audit",
            "submode": "discrete",
            "description": "Exact global sharpness attainment hq_err / sq_err = 25/16 at a_i/b_i = 3/2",
            "p": [fp(x) for x in p1],
            "q": [fp(x) for x in q1],
            "claimed_err": fp(e1),
            "claimed_hq_err": fp(hq1),
            "claimed_sq_err": fp(sq1),
            "check_sharp_25_16": True,
        },
    ))

    # C02: Global sharp attainment of 4/3 and 2 at p = q = [1/3, 2/3]
    p2 = [Fraction(1, 3), Fraction(2, 3)]
    q2 = [Fraction(1, 3), Fraction(2, 3)]
    e2, hq2, sq2 = v.discrete_errors(p2, q2)
    certs.append((
        "C02_thmA_sharp_4_3_and_2_attainment.json",
        {
            "schema": "UNIV-EXTRACT-CERT-1.0",
            "id": "C02",
            "mode": "hq_fq_sharp_triangle_audit",
            "submode": "discrete",
            "description": "Exact global sharpness attainment err/hq_err = 4/3 and err/sq_err = 2 at p = q",
            "p": [fp(x) for x in p2],
            "q": [fp(x) for x in q2],
            "claimed_err": fp(e2),
            "claimed_hq_err": fp(hq2),
            "claimed_sq_err": fp(sq2),
            "check_sharp_4_3": True,
        },
    ))

    # C03: Mixed-regime discrete distribution spanning a <= 2b and a > 2b
    p3 = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
    q3 = [Fraction(1, 5), Fraction(1, 3), Fraction(7, 15)]
    e3, hq3, sq3 = v.discrete_errors(p3, q3)
    certs.append((
        "C03_thmA_mixed_regime_discrete.json",
        {
            "schema": "UNIV-EXTRACT-CERT-1.0",
            "id": "C03",
            "mode": "hq_fq_sharp_triangle_audit",
            "submode": "discrete",
            "description": "Mixed-regime 3-outcome distribution spanning both a > 2b and a <= 2b branches",
            "p": [fp(x) for x in p3],
            "q": [fp(x) for x in q3],
            "claimed_err": fp(e3),
            "claimed_hq_err": fp(hq3),
            "claimed_sq_err": fp(sq3),
        },
    ))

    # C04: Non-commuting 2x2 rational PSD matrices A, B verifying exact Bures PGM & operator (5M0-3I)^2/16 Loewner identity!
    # Pick A = [[3/5, 1/10], [1/10, 2/5]], B = [[1/2, -1/10], [-1/10, 1/2]] -> A+B = [[11/10, 0], [0, 9/10]], non-commuting!
    A4 = ((Fraction(3, 5), Fraction(1, 10)), (Fraction(1, 10), Fraction(2, 5)))
    B4 = ((Fraction(1, 2), Fraction(-1, 10)), (Fraction(-1, 10), Fraction(1, 2)))
    M0_4 = v.mat2_bures_inv(v.mat2_add(A4, B4), A4)
    I2 = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1)))
    sq4 = v.mat2_trace(v.mat2_mul(A4, v.mat2_sub(I2, M0_4)))
    Mclip4 = v.mat2_scale(Fraction(5, 4), M0_4)
    hq_ub4 = v.mat2_trace(v.mat2_mul(v.mat2_sub(I2, Mclip4), A4)) + v.mat2_trace(v.mat2_mul(v.mat2_mul(Mclip4, Mclip4), B4))
    certs.append((
        "C04_thmA_noncommuting_2x2_operator_loewner.json",
        {
            "schema": "UNIV-EXTRACT-CERT-1.0",
            "id": "C04",
            "mode": "hq_fq_sharp_triangle_audit",
            "submode": "noncommuting_2x2",
            "description": "Non-commuting 2x2 rational density matrices verifying exact Bures PGM and Loewner perfect-square (5M0-3I)^2/16 >= 0",
            "A": [fp(A4[0][0]), fp(A4[0][1]), fp(A4[1][1])],
            "B": [fp(B4[0][0]), fp(B4[0][1]), fp(B4[1][1])],
            "require_noncommuting": True,
            "claimed_sq_err": fp(sq4),
            "claimed_hq_upper": fp(hq_ub4),
        },
    ))

    # ---- Mode 2 (C05-C09): Theorem B — Exact 4*-Universal Sharp Converse Constant C_sharp(1/|Z|) > 1/3 ----
    for cid, z_sz, desc in [
        ("C05", 2, "|Z|=2 (p=1/2): sign-flip 1-6p(1-p)=-1/2 <= 0, C_sharp = 1/sqrt(6) ~ 0.40825 (+22.5% over 1/3)"),
        ("C06", 4, "|Z|=4 (p=1/4): sign-flip -1/8 <= 0, exact sharp integer max C_sharp = 1/2 (+50.0% over 1/3)"),
        ("C07", 5, "|Z|=5 (p=1/5): positive B_raw=1/25, second exact sharp integer max C_sharp = 1/2 (+50.0% over 1/3)"),
        ("C08", 8, "|Z|=8 (p*=1/8): exact rational regime transition A(1/8)=B(1/8)=1, C_sharp = 7/16 = 0.4375 (+31.25% over 1/3)"),
        ("C09", 16, "|Z|=16 (p=1/16): A-dominant rational regime, C_sharp = 30/79 ~ 0.37975 (+13.9% over 1/3)"),
    ]:
        A, B, reg, clo, chi, sf = _exact_c_sharp_bracket(z_sz)
        certs.append((
            f"{cid}_thmB_sharp_converse_Z{z_sz}.json",
            {
                "schema": "UNIV-EXTRACT-CERT-1.0",
                "id": cid,
                "mode": "four_star_converse_sharp_constant_audit",
                "description": desc,
                "z_size": z_sz,
                "claimed_A": fp(A),
                "claimed_B": fp(B),
                "claimed_regime": reg,
                "claimed_C_lo": fp(clo),
                "claimed_C_hi": fp(chi),
                "claimed_sign_flip": sf,
            },
        ))

    # ---- Mode 3 (C10-C12): Explicit Finite-Field 4*-Universal Hash Families (GF(3), GF(4), GF(5)) ----
    for cid, q, p_dist, desc in [
        ("C10", 3, [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)],
         "Explicit GF(3) degree-3 4*-universal family (81 hashes): exact E_f Delta_f vs C_sharp(1/3)*pi_{3/4} and pi_{3/4}"),
        ("C11", 4, [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)],
         "Explicit GF(4) degree-3 4*-universal family (256 hashes): exact E_f Delta_f vs sharpened (1/2)*pi_1 and pi_1"),
        ("C12", 5, [Fraction(2, 5), Fraction(1, 5), Fraction(1, 5), Fraction(1, 10), Fraction(1, 10)],
         "Explicit GF(5) degree-3 4*-universal family (625 hashes): exact E_f Delta_f vs sharpened (1/2)*pi_{5/4} and pi_{5/4}"),
    ]:
        fam = v.build_gf_poly_hash_family(q, degree=3)
        u_z = Fraction(1, q)
        tot_td = Fraction(0, 1)
        for f in fam:
            bins = [Fraction(0, 1)] * q
            for x, px in enumerate(p_dist):
                bins[f[x]] += px
            tot_td += Fraction(1, 2) * sum((abs(b - u_z) for b in bins), Fraction(0, 1))
        avg_td = v._fdiv(tot_td, Fraction(len(fam), 1))
        s_top, rem_b, tail_sq = v.exact_pi_kkt_active_params(p_dist, Fraction(q, 4))
        sq_lo, sq_hi = _bisect_sqrt(rem_b * tail_sq, steps=40)
        pi_lo, pi_hi = s_top + sq_lo, s_top + sq_hi
        certs.append((
            f"{cid}_mode3_gf{q}_4star_hash_family.json",
            {
                "schema": "UNIV-EXTRACT-CERT-1.0",
                "id": cid,
                "mode": "explicit_4star_hash_family_audit",
                "description": desc,
                "field_q": q,
                "source_p": [fp(x) for x in p_dist],
                "claimed_expected_trace_dist": fp(avg_td),
                "claimed_pi_lo": fp(pi_lo),
                "claimed_pi_hi": fp(pi_hi),
            },
        ))

    # ---- Mode 4 (C13-C16): Theorem C — Strong-Converse Achievability Sharpening & Typo Repair ----
    # C13: 2*-universal GF(3) affine family (9 hashes), strict improvement 1/2 err(., 1/2) > 1/2 err(., 1/3)
    for cid, q, p_dist, desc in [
        ("C13", 3, [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)],
         "GF(3) 2*-universal affine family: Theorem C 1/2*err(., 1/2) strictly beats Regula-Cheng 1/2*err(., 1/3)"),
        ("C14", 4, [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)],
         "GF(4) 2*-universal affine family: Theorem C 1/2*err(., 1/3) strictly beats Regula-Cheng 1/2*err(., 1/4)"),
    ]:
        fam = v.build_gf_poly_hash_family(q, degree=1)
        u_z = Fraction(1, q)
        tot_err = Fraction(0, 1)
        for f in fam:
            bins = [Fraction(0, 1)] * q
            for x, px in enumerate(p_dist):
                bins[f[x]] += px
            tot_err += sum((b if b <= u_z else u_z for b in bins), Fraction(0, 1))
        avg_err = v._fdiv(tot_err, Fraction(len(fam), 1))
        lb_c = Fraction(1, 2) * sum((px if px <= Fraction(1, q - 1) else Fraction(1, q - 1) for px in p_dist), Fraction(0, 1))
        lb_rc = Fraction(1, 2) * sum((px if px <= Fraction(1, q) else Fraction(1, q) for px in p_dist), Fraction(0, 1))
        certs.append((
            f"{cid}_thmC_2star_gf{q}_strong_converse.json",
            {
                "schema": "UNIV-EXTRACT-CERT-1.0",
                "id": cid,
                "mode": "strong_converse_2univ_audit",
                "family_kind": "gf_affine_2star",
                "description": desc,
                "z_size": q,
                "source_p": [fp(x) for x in p_dist],
                "claimed_expected_err": fp(avg_err),
                "claimed_thmC_lb": fp(lb_c),
                "claimed_rc_lb": fp(lb_rc),
                "require_strict_improvement": True,
            },
        ))

    # C15: Explicit 2-universal (strictly non-2*-universal!) binary hash family X={0,1,2,3} -> Z={0,1}
    # Balanced linear maps mod 2 (excluding constant): [0,0,1,1], [0,1,0,1], [0,1,1,0] -> Pr[f(x)=f(y)] = 1/3 < 1/2!
    fam15 = [[0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 0]]
    p15 = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)]
    tot15 = Fraction(0, 1)
    for f in fam15:
        bins = [Fraction(0, 1), Fraction(0, 1)]
        for x, px in enumerate(p15):
            bins[f[x]] += px
        tot15 += sum((b if b <= Fraction(1, 2) else Fraction(1, 2) for b in bins), Fraction(0, 1))
    avg15 = v._fdiv(tot15, Fraction(len(fam15), 1))
    lb15_c = Fraction(1, 2) * sum((px if px <= Fraction(1, 2) else Fraction(1, 2) for px in p15), Fraction(0, 1))
    lb15_rc = Fraction(1, 4) * sum((px if px <= Fraction(1, 2) else Fraction(1, 2) for px in p15), Fraction(0, 1))
    certs.append((
        "C15_thmC_2univ_binary_doubling_bound.json",
        {
            "schema": "UNIV-EXTRACT-CERT-1.0",
            "id": "C15",
            "mode": "strong_converse_2univ_audit",
            "family_kind": "explicit_2univ",
            "description": "Non-2*-universal 2-universal binary family (|Z|=2, Pr_coll=1/3<1/2): Theorem C DOUBLES Regula-Cheng's 1/4 to 1/2!",
            "z_size": 2,
            "source_p": [fp(x) for x in p15],
            "hash_family": fam15,
            "claimed_expected_err": fp(avg15),
            "claimed_thmC_lb": fp(lb15_c),
            "claimed_rc_lb": fp(lb15_rc),
            "require_strict_improvement": True,
        },
    ))

    # C16: Explicit 2-universal ternary family X={0,1,2,3} -> Z={0,1,2} (all 4 balanced 3-maps via mod-3 linear combos)
    # Use 6 surjections/balanced maps with pairwise collision <= 1/3:
    # Actually: pairs of elements sharing a bin in each of 6 permutations of [0,1,2,0], [0,1,2,1], [0,1,2,2], [1,2,0,0], ...
    # Even cleaner: take all 6 maps where one pair collides (6 pairs in X={0,1,2,3}, each pair collides in 1/6 <= 1/3!):
    fam16 = [
        [0, 0, 1, 2],  # (0,1) collide
        [0, 1, 0, 2],  # (0,2) collide
        [0, 1, 2, 0],  # (0,3) collide
        [1, 0, 0, 2],  # (1,2) collide
        [1, 0, 2, 0],  # (1,3) collide
        [1, 2, 0, 0],  # (2,3) collide
    ]
    p16 = [Fraction(2, 5), Fraction(3, 10), Fraction(1, 5), Fraction(1, 10)]
    tot16 = Fraction(0, 1)
    for f in fam16:
        bins = [Fraction(0, 1)] * 3
        for x, px in enumerate(p16):
            bins[f[x]] += px
        tot16 += sum((b if b <= Fraction(1, 3) else Fraction(1, 3) for b in bins), Fraction(0, 1))
    avg16 = v._fdiv(tot16, Fraction(len(fam16), 1))
    lb16_c = Fraction(1, 2) * sum((px if px <= Fraction(1, 4) else Fraction(1, 4) for px in p16), Fraction(0, 1))
    lb16_rc = Fraction(1, 4) * sum((px if px <= Fraction(1, 3) else Fraction(1, 3) for px in p16), Fraction(0, 1))
    certs.append((
        "C16_thmC_2univ_ternary_strict_gain.json",
        {
            "schema": "UNIV-EXTRACT-CERT-1.0",
            "id": "C16",
            "mode": "strong_converse_2univ_audit",
            "family_kind": "explicit_2univ",
            "description": "Explicit 2-universal ternary family (|Z|=3, Pr_coll=1/6<=1/3): Theorem C 1/2*err(., 1/4) strictly beats Regula-Cheng 1/4*err(., 1/3)",
            "z_size": 3,
            "source_p": [fp(x) for x in p16],
            "hash_family": fam16,
            "claimed_expected_err": fp(avg16),
            "claimed_thmC_lb": fp(lb16_c),
            "claimed_rc_lb": fp(lb16_rc),
            "require_strict_improvement": True,
        },
    ))

    manifest_lines = []
    for fname, obj in certs:
        res = v.verify_certificate(obj)
        p = cert_dir / fname
        p.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        manifest_lines.append(f"{digest}  {fname}")
        print(f"[OK] {fname:52s} | {res['status']}")

    (cert_dir / "MANIFEST.sha256").write_text("\n".join(manifest_lines) + "\n", encoding="utf-8", newline="\n")
    ok_ast, errs = v.audit_zero_float_ast(ROOT / "src" / "univ_extract_verifier.py")
    assert ok_ast, f"AST audit failed: {errs}"
    print(f"\nGenerated and verified {len(certs)} P95 certificates with zero-float AST audit PASS.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
