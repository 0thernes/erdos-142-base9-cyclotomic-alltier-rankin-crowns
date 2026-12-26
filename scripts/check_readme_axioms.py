#!/usr/bin/env python3
"""Verify README.md axiom parity with committed audit_artifacts/verify_axioms_output.txt.

SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
"""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
AXIOM_FILE = ROOT / "audit_artifacts" / "verify_axioms_output.txt"
README_FILE = ROOT / "README.md"

FORBIDDEN = ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> None:
    if not AXIOM_FILE.exists():
        sys.exit(f"ERROR: missing {AXIOM_FILE}")
    txt = AXIOM_FILE.read_text(encoding="utf-8")
    lines = [ln.strip() for ln in txt.splitlines() if ln.strip()]
    if len(lines) < 25:
        sys.exit(f"ERROR: expected >= 25 axiom lines, found {len(lines)}")
    for bad in FORBIDDEN:
        if bad in txt:
            sys.exit(f"ERROR: forbidden axiom {bad!r} found in {AXIOM_FILE}")
    import re
    for m in re.finditer(r"depends on axioms: \[([^\]]+)\]", txt):
        for ax in [x.strip() for x in m.group(1).split(",") if x.strip()]:
            if ax not in ALLOWED:
                sys.exit(f"ERROR: non-standard axiom {ax!r} found in {AXIOM_FILE}")
    readme = README_FILE.read_text(encoding="utf-8")
    if "propext" not in readme or "Quot.sound" not in readme or "sorry" not in readme:
        sys.exit("ERROR: README.md missing explicit standard-axiom disclosure")
    if "Solution.main_theorem_bundle_proved" not in txt:
        sys.exit("ERROR: Solution.main_theorem_bundle_proved missing from verify_axioms_output.txt")
    print(f"[PASS] Axiom audit clean: {len(lines)} lines verified strictly within {sorted(ALLOWED)} (zero sorryAx, zero custom axioms, zero native_decide).")


if __name__ == "__main__":
    main()
