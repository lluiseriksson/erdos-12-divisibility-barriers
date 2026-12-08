"""Adversarial exact-Q/Z pytest suite for Erdos #12 (Part iii) divisibility barriers."""

from __future__ import annotations

import ast
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT.joinpath("certificates")
LEAN_DIR = ROOT.joinpath("lean")
SCRIPTS_DIR = ROOT.joinpath("scripts")


def _load_manifest() -> dict:
    path = CERT_DIR.joinpath("MANIFEST.json")
    assert path.exists(), "MANIFEST.json missing"
    return json.loads(path.read_text(encoding="utf-8"))


def _load_cert(filename: str) -> dict:
    return json.loads(CERT_DIR.joinpath(filename).read_text(encoding="utf-8"))


def _is_good(elems: list[int]) -> bool:
    s = sorted(elems)
    for i, a in enumerate(s):
        for j in range(i + 1, len(s)):
            for k in range(j + 1, len(s)):
                if (s[j] + s[k]) % a == 0:
                    return False
    return True


def test_manifest_count_and_sha256() -> None:
    manifest = _load_manifest()
    assert manifest["certificate_count"] == 16
    assert manifest["ast_zero_float_enforced"] is True
    for fname, entry in manifest["certificates"].items():
        fpath = CERT_DIR.joinpath(fname)
        assert fpath.exists()
        assert hashlib.sha256(fpath.read_bytes()).hexdigest() == entry["sha256"]
        assert entry["verified"] is True


def test_verifier_script_ast_purity() -> None:
    src = SCRIPTS_DIR.joinpath("verify_erdos12.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned = {"math", "numpy", "scipy", "mpmath", "random"}
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        assert not isinstance(node, ast.Div)
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in banned
        if isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in banned


def test_lean_files_zero_banned_tokens() -> None:
    banned = ["sorry", "admit", "Classical.choice", "Mathlib", "grind", "native_decide", "Lean.ofReduceBool"]
    for name in ("Erdos12Divisibility.lean", "AuditAxioms.lean"):
        raw = LEAN_DIR.joinpath(name).read_text(encoding="utf-8")
        no_blk = re.sub(r"/-.*?-/", "", raw, flags=re.DOTALL)
        code = re.sub(r"--[^\n]*", "", no_blk)
        for tok in banned:
            assert tok not in code


def test_c01_cardinality_records() -> None:
    c01 = _load_cert("C01_cardinality_optima.json")
    assert len(c01["records"]) == 6
    for row in c01["records"]:
        assert _is_good(row["witness"])
        assert len(row["witness"]) == row["size"]


def test_c02_small_anchor_caps() -> None:
    c02 = _load_cert("C02_small_anchor_caps.json")
    assert c02["anchor_1_max_harmonic"] == "3/2"
    assert c02["anchor_2_max_harmonic"] == "13/12"


def test_c03_harmonic_records_ge3() -> None:
    c03 = _load_cert("C03_harmonic_records_ge3.json")
    hs = [r["harmonic_per_1e6"] for r in c03["records"]]
    assert hs == sorted(hs)
    assert hs[-1] > 1_040_000


def test_c04_intra_dyadic_reduction() -> None:
    c04 = _load_cert("C04_intra_dyadic_reduction.json")
    assert c04["triples_checked"] > 100000
    assert c04["divisibility_hits"] > 1000


def test_c05_upper_third_intervals() -> None:
    c05 = _load_cert("C05_upper_third_intervals.json")
    assert c05["dyadic_count"] == 42
    assert c05["prefix_count"] == 57


def test_c06_scale_invariance() -> None:
    c06 = _load_cert("C06_scale_invariance.json")
    for row in c06["scales_verified"]:
        assert _is_good(row["scaled_witness"])


def test_c07_crt_residue_locking() -> None:
    c07 = _load_cert("C07_crt_residue_locking.json")
    assert c07["all_tail_7_mod_12"] is True
    assert _is_good(c07["witness"])
    assert c07["harmonic_per_1e6"] > 1_083_333


def test_c08_multi_start_cascades() -> None:
    c08 = _load_cert("C08_multi_start_cascades.json")
    assert len(c08["cascades"]) == 8


def test_c09_sylvester_infinite() -> None:
    c09 = _load_cert("C09_sylvester_infinite.json")
    terms = c09["terms"]
    assert terms[:5] == [3, 4, 13, 157, 24493]
    for i in range(len(terms)):
        for j in range(i + 1, len(terms)):
            assert terms[j] % terms[i] == 1
            for k in range(j + 1, len(terms)):
                assert (terms[j] + terms[k]) % terms[i] == 2


def test_c10_factorial_plus_one() -> None:
    c10 = _load_cert("C10_factorial_plus_one.json")
    assert _is_good(c10["terms"])
    assert c10["count"] == 11


def test_c11_family_falsifications() -> None:
    c11 = _load_cert("C11_family_falsifications.json")
    for key in ("odd_primes_triple", "pow2_triple", "squares_triple", "pow2_plus_1_minimal_triple"):
        assert not _is_good(c11[key])


def test_c12_coprime_crt_decay() -> None:
    c12 = _load_cert("C12_coprime_crt_decay.json")
    vals = [s["cumulative_per_1e6"] for s in c12["steps"]]
    assert vals == sorted(vals, reverse=True)
    assert vals[-1] < 1000


def test_c13_dyadic_harm_breakdown() -> None:
    c13 = _load_cert("C13_dyadic_harm_breakdown.json")
    assert len(c13["blocks"]) == 10


def test_c14_isolated_dyadic_blocks() -> None:
    c14 = _load_cert("C14_isolated_dyadic_blocks.json")
    assert c14["blocks"][-1]["harmonic_per_1e6"] >= 400000


def test_c15_weighted_ap_bridge() -> None:
    c15 = _load_cert("C15_weighted_ap_bridge.json")
    for row in c15["comparisons"]:
        assert row["upper_third_isGood_size"] < row["sum_free_max_on_dyadic"]
        assert row["forbidden_3a_triples_count"] > 0


def test_c16_rigidity_and_self_ast() -> None:
    c16 = _load_cert("C16_rigidity_ast_purity.json")
    assert c16["ast_float_count"] == 0
    assert c16["ast_div_count"] == 0
    assert c16["ast_banned_imports"] == []
    for v in c16["rigidity"].values():
        assert v["maximal_for_inclusion"] is True


CERT_FILES = [
    "C01_cardinality_optima.json",
    "C02_small_anchor_caps.json",
    "C03_harmonic_records_ge3.json",
    "C04_intra_dyadic_reduction.json",
    "C05_upper_third_intervals.json",
    "C06_scale_invariance.json",
    "C07_crt_residue_locking.json",
    "C08_multi_start_cascades.json",
    "C09_sylvester_infinite.json",
    "C10_factorial_plus_one.json",
    "C11_family_falsifications.json",
    "C12_coprime_crt_decay.json",
    "C13_dyadic_harm_breakdown.json",
    "C14_isolated_dyadic_blocks.json",
    "C15_weighted_ap_bridge.json",
    "C16_rigidity_ast_purity.json",
]


@pytest.mark.parametrize("fname", CERT_FILES)
def test_individual_cert_verified(fname: str) -> None:
    c = _load_cert(fname)
    assert c["verified"] is True
    assert c["certificate_id"] == fname[:3]


@pytest.mark.parametrize("n_val", list(range(6, 36)))
def test_upper_third_dyadic_sound(n_val: int) -> None:
    L = (4 * n_val) // 3
    blk = list(range(L, 2 * n_val))
    assert _is_good(blk)


@pytest.mark.parametrize("d_scale", [2, 3, 5, 7, 11, 13, 17, 19])
def test_scale_invariance_parametric(d_scale: int) -> None:
    assert _is_good([d_scale * x for x in [3, 5, 6, 8, 11, 20, 23, 26]])


@pytest.mark.parametrize("bad_anchor", [(2, 4, 6), (2, 3, 5), (1, 10, 11), (1, 7, 8)])
def test_anchor_exclusion_adversarial(bad_anchor: tuple[int, int, int]) -> None:
    assert not _is_good(list(bad_anchor))
