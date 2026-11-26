"""Comprehensive unit and adversarial forgery-rejection tests for UNIV-EXTRACT-CERT-1.0."""

from __future__ import annotations

import copy
import hashlib
import json
import pathlib
import sys
from fractions import Fraction

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import univ_extract_verifier as v  # noqa: E402

CERT_DIR = ROOT / "certificates"


def _load_cert(prefix: str) -> dict:
    matches = sorted(CERT_DIR.glob(f"{prefix}_*.json"))
    assert len(matches) == 1, f"Expected 1 certificate for {prefix}, found {matches}"
    return json.loads(matches[0].read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. Zero-Float AST Audit Tests
# ---------------------------------------------------------------------------


def test_ast_zero_float_self_audit() -> None:
    ok, errs = v.audit_zero_float_ast(ROOT / "src" / "univ_extract_verifier.py")
    assert ok, f"AST self-audit failed: {errs}"


@pytest.mark.parametrize(
    "bad_code",
    [
        "x = 1.5\n",
        "x = 1j\n",
        "x = float(3)\n",
        "x = complex(1, 2)\n",
        "x = 3 / 2\n",
        "x = 2 ** 5\n",
        "x = 1; x /= 2\n",
        "x = 2; x **= 3\n",
        "import math\n",
        "from numpy import array\n",
        "import scipy\n",
        "from fractions import Fraction\nx = Fraction.from_float(0.5)\n",
        "x = eval('1+1')\n",
    ],
)
def test_ast_audit_rejects_forbidden_constructs(tmp_path: pathlib.Path, bad_code: str) -> None:
    p = tmp_path / "bad.py"
    p.write_text(bad_code, encoding="utf-8")
    ok, errs = v.audit_zero_float_ast(p)
    assert not ok and len(errs) >= 1


# ---------------------------------------------------------------------------
# 2. Algebraic & Finite-Field Invariant Tests
# ---------------------------------------------------------------------------


def test_gf4_field_axioms_and_4star_universality() -> None:
    add_t, mul_t = v.gf_ops(4)
    # Verify commutativity, associativity, distributivity, multiplicative inverses for GF(4)
    for a in range(4):
        for b in range(4):
            assert add_t[a][b] == add_t[b][a]
            assert mul_t[a][b] == mul_t[b][a]
            for c in range(4):
                assert mul_t[a][add_t[b][c]] == add_t[mul_t[a][b]][mul_t[a][c]]
    for a in range(1, 4):
        assert any(mul_t[a][b] == 1 for b in range(1, 4))
    fam = v.build_gf_poly_hash_family(4, degree=3)
    assert len(fam) == 256
    v.verify_k_star_universal(fam, 4, 4, k=4)


def test_sharp_25_16_sweep_over_rational_grid() -> None:
    # Exhaustive check on 50 rational ratios a/b in [1/10, 5] that hq_err <= (25/16)*sq_err
    # and equality holds strictly at a/b = 3/2
    for num in range(1, 51):
        a = Fraction(num, 10)
        b = Fraction(1, 1)
        err, hq, sq = v.discrete_errors([a], [b])
        assert sq <= hq <= err
        assert Fraction(16, 1) * hq <= Fraction(25, 1) * sq
        assert Fraction(3, 1) * err <= Fraction(4, 1) * hq
        assert err <= Fraction(2, 1) * sq
        if a == Fraction(3, 2):
            assert Fraction(16, 1) * hq == Fraction(25, 1) * sq
        else:
            assert Fraction(16, 1) * hq < Fraction(25, 1) * sq


def test_c_sharp_strictly_beats_one_third_for_all_z_2_to_64() -> None:
    for z in range(2, 65):
        p = Fraction(1, z)
        A = v._frac_pow(Fraction(1, 1) - Fraction(2, 1) * p, 2) + Fraction(1, 2) * (Fraction(1, 1) - p)
        B_raw = Fraction(1, 1) - Fraction(6, 1) * p * (Fraction(1, 1) - p)
        B = (B_raw if B_raw > 0 else Fraction(0, 1)) + Fraction(3, 4) * (Fraction(1, 1) - p)
        rc = Fraction(3, 2) * (Fraction(1, 1) - p)
        assert A < rc
        assert B < rc * rc
        if z >= 8:
            assert A * A >= B
        else:
            assert A * A < B


# ---------------------------------------------------------------------------
# 3. Canonical Certificate Suite & MANIFEST Integrity (16/16)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_canonical_certificate_passes(cid: str) -> None:
    cert = _load_cert(cid)
    res = v.verify_certificate(cert)
    assert res["status"] == "PASS"


def test_directory_and_manifest_integrity() -> None:
    results = v.verify_directory(CERT_DIR)
    assert len(results) == 16
    manifest = CERT_DIR / "MANIFEST.sha256"
    assert manifest.exists()
    lines = [l.strip() for l in manifest.read_text(encoding="utf-8").splitlines() if l.strip()]
    assert len(lines) == 16
    for line in lines:
        digest, fname = line.split("  ", 1)
        actual = hashlib.sha256((CERT_DIR / fname).read_bytes()).hexdigest()
        assert actual == digest, f"SHA-256 mismatch for {fname}"


# ---------------------------------------------------------------------------
# 4. Adversarial Forgery-Rejection Tests (25 attacks)
# ---------------------------------------------------------------------------


def test_reject_non_dict_cert() -> None:
    with pytest.raises(ValueError):
        v.verify_certificate("not a dict")  # type: ignore[arg-type]


def test_reject_wrong_schema() -> None:
    c = _load_cert("C01")
    c["schema"] = "WRONG-1.0"
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_unknown_mode() -> None:
    c = _load_cert("C01")
    c["mode"] = "bogus"
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_bool_as_int_in_fraction() -> None:
    c = _load_cert("C01")
    c["p"][0] = [True, 1]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_unreduced_fraction() -> None:
    c = _load_cert("C01")
    c["p"][0] = [6, 10]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_zero_denominator_fraction() -> None:
    c = _load_cert("C01")
    c["p"][0] = [1, 0]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_forged_hq_err_mode1() -> None:
    c = _load_cert("C01")
    c["claimed_hq_err"] = [1, 2]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_false_sharp_25_16_claim_mode1() -> None:
    c = _load_cert("C02")
    c["check_sharp_25_16"] = True
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_false_sharp_4_3_claim_mode1() -> None:
    c = _load_cert("C01")
    c["check_sharp_4_3"] = True
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_commuting_matrices_when_noncommuting_required() -> None:
    c = _load_cert("C04")
    c["A"] = [[3, 5], [0, 1], [2, 5]]
    c["B"] = [[1, 2], [0, 1], [1, 2]]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_non_psd_matrix_mode1() -> None:
    c = _load_cert("C04")
    c["A"] = [[1, 10], [1, 1], [1, 10]]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_forged_sq_err_noncommuting_mode1() -> None:
    c = _load_cert("C04")
    c["claimed_sq_err"] = [1, 3]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_z_size_lt_2_mode2() -> None:
    c = _load_cert("C05")
    c["z_size"] = 1
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_forged_A_mode2() -> None:
    c = _load_cert("C08")
    c["claimed_A"] = [2, 1]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_wrong_regime_mode2() -> None:
    c = _load_cert("C06")
    c["claimed_regime"] = "A_dominant"
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_wrong_sign_flip_mode2() -> None:
    c = _load_cert("C06")
    c["claimed_sign_flip"] = False
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_inflated_C_sharp_bracket_mode2() -> None:
    c = _load_cert("C06")
    c["claimed_C_lo"] = [3, 5]
    c["claimed_C_hi"] = [7, 10]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_C_lo_le_one_third_mode2() -> None:
    c = _load_cert("C09")
    c["claimed_C_lo"] = [1, 3]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_forged_expected_td_mode3() -> None:
    c = _load_cert("C11")
    c["claimed_expected_trace_dist"] = [1, 10]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_forged_pi_bracket_mode3() -> None:
    c = _load_cert("C11")
    c["claimed_pi_lo"] = [1, 10]
    c["claimed_pi_hi"] = [1, 5]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_invalid_prob_dist_mode3() -> None:
    c = _load_cert("C10")
    c["source_p"] = [[1, 2], [1, 2], [1, 2]]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_non_2_universal_family_mode4() -> None:
    c = copy.deepcopy(_load_cert("C15"))
    # Constant hash family fails Pr[f(x)=f(y)] <= 1/2!
    c["hash_family"] = [[0, 0, 0, 0], [1, 1, 1, 1]]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_forged_expected_err_mode4() -> None:
    c = _load_cert("C15")
    c["claimed_expected_err"] = [1, 10]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_forged_thmC_lb_mode4() -> None:
    c = _load_cert("C13")
    c["claimed_thmC_lb"] = [1, 10]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_non_bool_sign_flip_mode2() -> None:
    c = _load_cert("C05")
    c["claimed_sign_flip"] = 1
    with pytest.raises(ValueError):
        v.verify_certificate(c)
