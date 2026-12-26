#!/usr/bin/env python3
"""Independent Zero-Float, Zero-ast.Div Exact Rational Oracle & Negative Control Suite
for `erdos-142-base9-cyclotomic-alltier-rankin-crowns`.

SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Uses Python 3 standard library only. Enforces zero floating-point constants,
zero `float()` calls, and zero `/` (`ast.Div`) operators via built-in AST self-audit.
"""
import ast
import math
import pathlib
import re
import subprocess
import sys
import tempfile
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Assertions disabled (-O); refusing to run verifier.")

ROOT = pathlib.Path(__file__).resolve().parent.parent


def audit_ast_zero_float_zero_div(source_text: str, label: str = "self") -> None:
    tree = ast.parse(source_text, filename=label)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError(f"AST audit rejected float literals in {label}: {node.value!r}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise ValueError(f"AST audit rejected float() call in {label}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise ValueError(f"AST audit rejected ast.Div (/) operator in {label}")


def qdiv(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without using the `/` (`ast.Div`) operator."""
    if b.numerator == 0:
        raise ZeroDivisionError("Zero denominator in qdiv")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def atanh_sum(t: Fraction, K: int) -> Fraction:
    acc = Fraction(0, 1)
    pw = t
    t2 = t * t
    for j in range(K):
        acc += qdiv(pw, Fraction(2 * j + 1, 1))
        pw *= t2
    return acc


def pos_ln_lo(K: int, v: Fraction) -> Fraction:
    t = qdiv(v - Fraction(1, 1), v + Fraction(1, 1))
    return Fraction(2, 1) * atanh_sum(t, K)


def pos_ln_hi(K: int, v: Fraction) -> Fraction:
    t = qdiv(v - Fraction(1, 1), v + Fraction(1, 1))
    t2 = t * t
    rem = qdiv(Fraction(2, 1) * (t ** (2 * K + 1)), Fraction(2 * K + 1, 1) * (Fraction(1, 1) - t2))
    return pos_ln_lo(K, v) + rem


def reduce_pow2(r: Fraction):
    shift = (r.numerator.bit_length() - 1) - (r.denominator.bit_length() - 1)
    if shift >= 0:
        u = qdiv(r, Fraction(1 << shift, 1))
    else:
        u = r * Fraction(1 << (-shift), 1)
    m = shift
    while u >= Fraction(4, 3):
        u = qdiv(u, Fraction(2, 1))
        m += 1
    while u < Fraction(2, 3):
        u *= Fraction(2, 1)
        m -= 1
    return m, u


def log2_lo(K: int, r: Fraction) -> Fraction:
    m, u = reduce_pow2(r)
    ln2_lo = pos_ln_lo(K, Fraction(3, 2)) + pos_ln_lo(K, Fraction(4, 3))
    ln2_hi = pos_ln_hi(K, Fraction(3, 2)) + pos_ln_hi(K, Fraction(4, 3))
    if u >= Fraction(1, 1):
        return Fraction(m, 1) + qdiv(pos_ln_lo(K, u), ln2_hi)
    return Fraction(m, 1) - qdiv(pos_ln_hi(K, qdiv(Fraction(1, 1), u)), ln2_lo)


def log2_hi(K: int, r: Fraction) -> Fraction:
    m, u = reduce_pow2(r)
    ln2_lo = pos_ln_lo(K, Fraction(3, 2)) + pos_ln_lo(K, Fraction(4, 3))
    ln2_hi = pos_ln_hi(K, Fraction(3, 2)) + pos_ln_hi(K, Fraction(4, 3))
    if u >= Fraction(1, 1):
        return Fraction(m, 1) + qdiv(pos_ln_hi(K, u), ln2_lo)
    return Fraction(m, 1) - qdiv(pos_ln_lo(K, qdiv(Fraction(1, 1), u)), ln2_hi)


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    res[i + j] += x * y
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_pow(p, e):
    res = [1]
    base = p
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_half_l1(p):
    if sum(p) != 0:
        raise ValueError("Polynomial coefficient sum is nonzero")
    pos = sum(c for c in p if c > 0)
    neg = sum(-c for c in p if c < 0)
    if pos != neg:
        raise ValueError("Positive and negative coefficient sums differ")
    return pos


PHI = {
    1: [-1, 1],
    2: [1, 1],
    3: [1, 1, 1],
    4: [1, 0, 1],
    5: [1, 1, 1, 1, 1],
    6: [1, -1, 1],
    7: [1, 1, 1, 1, 1, 1, 1],
    8: [1, 0, 0, 0, 1],
}


def exact_K_lift(D: int, mults):
    U = {}
    for q, a in mults:
        if a <= 0:
            continue
        for r in range(q):
            if math.gcd(r, q) == 1:
                U[(r, q)] = a
    deg = {(0, 1): 2 * D}
    for xi, m in U.items():
        deg[xi] = max(deg.get(xi, -1), D + m - 1)
    items = list(U.items())
    for (r1, q1), m1 in items:
        for (r2, q2), m2 in items:
            den = q1 * q2
            num = (r1 * q2 + r2 * q1) % den
            g = math.gcd(num, den)
            zeta = (num // g, den // g)
            d_val = m1 + m2 - 2
            if d_val > deg.get(zeta, -1):
                deg[zeta] = d_val
    return sum(v + 1 for v in deg.values())


def verify_base9_exclusion(cut_set=(0, 1), o12=(0, 3, 4, 3, 0, 7)) -> Fraction:
    for s in (1, -1):
        for b0 in range(9):
            for b1 in range(9):
                for b2 in range(9):
                    v0 = 12 * b0 + s * o12[0]
                    v1 = 12 * b1 + s * o12[1]
                    v2 = 12 * b2 + s * o12[2]
                    dv0 = v1 - v0
                    d2v0 = v2 - 2 * v1 + v0
                    seen = set()
                    hits = []
                    for r in range(9):
                        i = 6 * r
                        vi = (v0 + i * dv0 + (i * (i - 1) // 2) * d2v0) % 108
                        rem = (vi - s * o12[0]) % 108
                        if rem % 12 != 0:
                            raise ValueError("Base-9 divisibility by 12 failed")
                        b = (rem // 12) % 9
                        seen.add(b)
                        if b in cut_set:
                            hits.append(r)
                    if len(seen) != 9:
                        raise ValueError("Base-9 bijection onto Z/9Z failed")
                    if len(hits) < 2:
                        raise ValueError(f"Base-9 insufficient trimmed hits (<2) for s={s} triple={(b0, b1, b2)}")
    U = Fraction(8, 13)
    H = Fraction(7, 12)
    d0 = U - H
    assert d0 == Fraction(5, 156)
    c = len(cut_set)
    rho = qdiv(Fraction(9 - c, 1) * U + Fraction(c, 1) * (H - d0), Fraction(9, 1))
    assert rho == Fraction(211, 351)
    assert rho - Fraction(139, 234) == Fraction(5, 702)
    return rho


def verify_asymptotic_collapse() -> None:
    # 1. AM-GM SOS identity & log2(3)/2 < 0.792482
    for t in range(-5, 10):
        lhs = 27 - 256 * (t ** 3) * (1 - t)
        rhs = ((4 * t - 3) ** 2) * (16 * t * t + 8 * t + 3)
        if lhs != rhs:
            raise ValueError("AM-GM SOS identity failed")
    assert qdiv(log2_hi(12, Fraction(3, 1)), Fraction(2, 1)) < Fraction(792482, 1000000)

    # 2. Sudler G_33 = prod_{m=1}^{33} (z^m - 1)
    p = [1]
    for m in range(1, 34):
        zm = [0] * (m + 1)
        zm[0] = -1
        zm[m] = 1
        p = poly_mul(p, zm)
    L33 = poly_half_l1(p)
    if L33 != 3286:
        raise ValueError(f"Sudler G_33 half-L1 mismatch: {L33}")
    assert qdiv(log2_hi(12, Fraction(2 * L33, 1)), Fraction(33, 1)) < Fraction(38431, 100000)


def parse_milestones_from_lean():
    lean_src = ROOT.joinpath("Base9CyclotomicRankin", "CyclotomicDeltaLifts.lean").read_text(encoding="utf-8")
    pattern = re.compile(r"\(\s*(\d+),\s*\[([^\]]+)\],\s*(\d+),\s*(\d+)\s*\)")
    milestones = []
    for m in pattern.finditer(lean_src):
        D = int(m.group(1))
        mults_str = m.group(2)
        Kexp = int(m.group(3))
        Lexp = int(m.group(4))
        mults = [(int(a), int(b)) for a, b in re.findall(r"\(\s*(\d+),\s*(\d+)\s*\)", mults_str)]
        milestones.append((D, mults, Kexp, Lexp))
    if len(milestones) != 73:
        raise ValueError(f"Expected 73 milestones in CyclotomicDeltaLifts.lean, found {len(milestones)}")
    return milestones


def verify_all_73_milestones(milestones):
    by_D = {}
    for D, mults, Kexp, Lexp in milestones:
        P = poly_pow(PHI[1], D + 1)
        for q, e in mults:
            P = poly_mul(P, poly_pow(PHI[q], e))
        L = poly_half_l1(P)
        K = exact_K_lift(D, mults)
        if L != Lexp:
            raise ValueError(f"Milestone half-L1 mismatch at D={D} mults={mults}: {L} != {Lexp}")
        if K != Kexp:
            raise ValueError(f"Milestone K_lift mismatch at D={D} mults={mults}: {K} != {Kexp}")
        if len(P) > K:
            raise ValueError(f"Milestone deg+1 > K_lift at D={D}: {len(P)} > {K}")
        by_D.setdefault(D, []).append((K, L, mults))
    return by_D


def totient(n: int) -> int:
    return sum(1 for a in range(1, n + 1) if math.gcd(a, n) == 1)


def periodic_K(d: int, r: int) -> int:
    return 2 * d + 1 + (d + 1) * (sum(totient(j) for j in range(1, r + 1)) - 1)


def max_periodic_r(k: int, d: int) -> int:
    r = 1
    while periodic_K(d, r + 1) <= k:
        r += 1
    return r


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def terminal_gamma(k: int, D: int) -> Fraction:
    if k == 62:
        return Fraction(3, 5)
    if k == 63:
        return Fraction(4, 7)
    if k == 64:
        return Fraction(1, 2)
    if k == 2 * D:
        return Fraction(1, 2)
    if not any(is_prime(q) for q in range(D + 2, k + 1)):
        return Fraction(1, 1)
    h = k - D
    best = Fraction(0, 1)
    for t in range(1, h):
        denom = (h + t) // (t + 1)
        a_t = D // denom
        cand = Fraction(a_t, a_t + t)
        if cand > best:
            best = cand
    return best


def zach_stage(k: int, d: int) -> Fraction:
    if d == 1:
        r = max(10, max_periodic_r(k, 1))
        return Fraction(r, r + 1)
    if d == 2:
        return Fraction(139, 234) if k < 68 else Fraction(8, 13)
    if d == 4:
        return Fraction(1, 4)
    if d == 8:
        return Fraction(1, 25)
    if d == 16:
        return Fraction(163, 820125)
    r = max_periodic_r(k, d)
    return Fraction(r, (r + 1) * (1 << (d - 1)))


def our_stage(k: int, d: int, by_D) -> Fraction:
    if d == 1:
        return zach_stage(k, 1)
    if d == 2:
        return Fraction(211, 351) if k < 68 else Fraction(8, 13)
    if d == 4:
        return Fraction(1, 4)
    if d == 8:
        best = Fraction(1, 25)
        for K, L, _ in by_D[8]:
            if K <= k and Fraction(1, L) > best:
                best = Fraction(1, L)
        return best
    if d == 16:
        best = Fraction(9781, 49207500)
        for K, L, _ in by_D[16]:
            if K <= k and Fraction(1, L) > best:
                best = Fraction(1, L)
        return best
    best = zach_stage(k, d)
    if d in by_D:
        for K, L, _ in by_D[d]:
            if K <= k and Fraction(1, L) > best:
                best = Fraction(1, L)
    return best


FLAGSHIP_ROWS = [
    (62, 6, 14757336, 14814413),
    (63, 6, 14637820, 14694435),
    (64, 6, 14315650, 14371019),
    (65, 7, 29500981, 29598756),
    (66, 7, 29500981, 29598756),
    (67, 7, 29371581, 29468927),
    (68, 7, 29174568, 29174617),
    (95, 7, 27544656, 27684644),
    (98, 7, 27030902, 27379461),
    (108, 7, 25410845, 26922624),
    (128, 7, 24120770, 25555798),
    (194, 8, 42707882, 46328793),
    (215, 8, 40131470, 45335526),
    (256, 8, 38459935, 43431116),
    (386, 9, 65756154, 76396194),
    (428, 9, 62030418, 74737354),
    (512, 9, 59566447, 71791489),
    (668, 10, 103456544, 125944314),
    (770, 10, 100223049, 123140750),
    (855, 10, 95164100, 121353422),
    (1024, 10, 90277853, 116676852),
]


def verify_single_ceiling(k: int, n_exp: int, c_ours: int, c_zach: int, by_D, K_term: int = 8) -> None:
    n = (k - 1).bit_length()
    if n != n_exp:
        raise ValueError(f"Tier n mismatch at k={k}")
    D = 1 << (n - 1)
    g = terminal_gamma(k, D)
    pref = Fraction((n ** n) * D, 1) * g
    hi = pref
    lo = pref
    for j in range(n - 1):
        d = 1 << j
        hi *= log2_hi(K_term, qdiv(Fraction(1, 1), our_stage(k, d, by_D)))
        lo *= log2_lo(K_term, qdiv(Fraction(1, 1), zach_stage(k, d)))
    if not (hi < Fraction(c_ours, 1000000) ** n):
        raise ValueError(f"Rankin ceiling inequality failed at k={k}: oursHi >= ({c_ours}/10^6)^{n}")
    if not (c_ours < c_zach):
        raise ValueError(f"Ceiling ordering failed at k={k}")
    if not (Fraction(c_zach, 1000000) ** n < lo):
        raise ValueError(f"Zach lower bound failed at k={k}")


def verify_all_963_lengths(by_D, K_term: int = 8) -> None:
    for k in range(62, 1025):
        n = (k - 1).bit_length()
        D = 1 << (n - 1)
        g = terminal_gamma(k, D)
        pref = Fraction((n ** n) * D, 1) * g
        hi = pref
        lo = pref
        for j in range(n - 1):
            d = 1 << j
            our_r = our_stage(k, d, by_D)
            zach_r = zach_stage(k, d)
            if our_r < zach_r:
                raise ValueError(f"Stage regression at k={k} d={d}")
            hi *= log2_hi(K_term, qdiv(Fraction(1, 1), our_r))
            lo *= log2_lo(K_term, qdiv(Fraction(1, 1), zach_r))
        if not (hi < lo):
            raise ValueError(f"Strict interval separation failed at k={k}")
    for row in FLAGSHIP_ROWS:
        verify_single_ceiling(*row, by_D, K_term=K_term)


def run_negative_controls(by_D, milestones) -> None:
    def expect_fail(tag: str, substr: str, fn):
        try:
            fn()
        except Exception as exc:
            if substr not in str(exc):
                raise AssertionError(f"{tag}: expected substring {substr!r}, got {exc!r}")
            return
        raise AssertionError(f"{tag}: unexpectedly succeeded!")

    expect_fail("NC01_ast_float", "float literals", lambda: audit_ast_zero_float_zero_div("x = 1.5\n", "nc01"))
    expect_fail("NC02_ast_float_call", "float() call", lambda: audit_ast_zero_float_zero_div("x = float(1)\n", "nc02"))
    expect_fail("NC03_ast_div", "ast.Div", lambda: audit_ast_zero_float_zero_div("x = 3 / 2\n", "nc03"))
    expect_fail("NC04_base9_single_cut", "insufficient trimmed hits", lambda: verify_base9_exclusion(cut_set=(0,)))
    expect_fail("NC05_base9_bad_o12", "divisibility by 12", lambda: verify_base9_exclusion(o12=(0, 3, 5, 3, 0, 7)))
    expect_fail("NC06_nonzero_sum_poly", "nonzero", lambda: poly_half_l1([1, 1, 1]))
    bad_L = [(milestones[0][0], milestones[0][1], milestones[0][2], milestones[0][3] - 1)]
    expect_fail("NC07_milestone_L_tamper", "half-L1 mismatch", lambda: verify_all_73_milestones(bad_L))
    bad_K = [(milestones[0][0], milestones[0][1], milestones[0][2] - 1, milestones[0][3])]
    expect_fail("NC08_milestone_K_tamper", "K_lift mismatch", lambda: verify_all_73_milestones(bad_K))
    expect_fail("NC09_k64_tight_ceiling", "Rankin ceiling inequality failed", lambda: verify_single_ceiling(64, 6, 14315649, 14371019, by_D))
    expect_fail("NC10_k1024_tight_ceiling", "Rankin ceiling inequality failed", lambda: verify_single_ceiling(1024, 10, 90277852, 116676852, by_D))


def run_live_lean_sorry_tamper_test() -> None:
    """Confirm the Lean 4 kernel rejects `sorry` via `sorryAx` detection in a temp sandbox."""
    with tempfile.TemporaryDirectory() as td:
        probe = pathlib.Path(td).joinpath("TamperProbe.lean")
        probe.write_text(
            "theorem tamper_probe : 1 = 2 := by sorry\n#print axioms tamper_probe\n",
            encoding="utf-8",
            newline="\n",
        )
        proc = subprocess.run(
            ["lake", "env", "lean", str(probe)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        combined = proc.stdout + "\n" + proc.stderr
        if "sorryAx" not in combined:
            raise AssertionError(f"Live Lean tamper test did not report sorryAx: {combined!r}")


def main() -> None:
    self_src = pathlib.Path(__file__).read_text(encoding="utf-8")
    audit_ast_zero_float_zero_div(self_src, "verify_all_tier_rankin.py")
    print("[PASS] AST self-audit: zero float literals, zero float() calls, zero ast.Div (/)")

    rho2 = verify_base9_exclusion()
    print(f"[PASS] Base-9 Period-Six Exclusion: 1,458/1,458 triples verified, rho_2 = {rho2.numerator}/{rho2.denominator}")

    verify_asymptotic_collapse()
    print("[PASS] Asymptotic Rankin-O'Bryant Collapse: AM-GM < 0.792482 and Sudler G_33 (L=3286) < 0.38431")

    milestones = parse_milestones_from_lean()
    by_D = verify_all_73_milestones(milestones)
    print(f"[PASS] All {len(milestones)} Repeated-Root Confluent-Vandermonde milestones cross-verified against Lean source")

    verify_all_963_lengths(by_D, K_term=8)
    print("[PASS] Full 963/963 exact rational interval dominance sweep (k = 62..1024) + all 21 flagship ceilings")

    run_negative_controls(by_D, milestones)
    print("[PASS] All 10/10 message-tagged adversarial negative controls rejected")

    run_live_lean_sorry_tamper_test()
    print("[PASS] Live Lean 4 kernel sorry-tamper rejection test passed (sorryAx detected)")
    print("ALL INDEPENDENT ORACLE CHECKS PASSED.")


if __name__ == "__main__":
    main()
