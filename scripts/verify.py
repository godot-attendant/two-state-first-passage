"""Build the Lean library, check public theorem dependencies and run exact tests.

Python 3.10+ and the pinned Lean toolchain suffice. Use --replay for the
additional Lean kernel replay of the project modules from their imports.
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BLOCKED = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")
CHECK = re.compile(r"^#print axioms ([\w.]+)$", re.MULTILINE)
REPORT = re.compile(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*cmd, capture=False, env=None):
    print("+", *cmd, flush=True)
    result = subprocess.run(
        cmd, cwd=ROOT, env=env, text=True, encoding="utf-8", errors="replace",
        stdout=subprocess.PIPE if capture else None, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        if capture:
            print(result.stdout)
        raise SystemExit(result.returncode)
    return result.stdout


def public_theorems(files):
    """Read the project's simple namespace and theorem layout.

    This is a consistency check on Audit.lean. Only Lean checks the proofs.
    """
    result = set()
    for file in files:
        names = []
        for i, line in enumerate(file.read_text(encoding="utf-8").splitlines(), 1):
            match = BLOCKED.search(line)
            require(match is None, f"Review {file.name}:{i} before proceeding.")
            if line.startswith("namespace "):
                names.append(line.split()[1])
            elif line.startswith("end ") and names:
                require(names.pop() == line.split()[1], f"Unbalanced namespace in {file}")
            elif line.startswith("theorem "):
                result.add(".".join(names + [line.split()[1]]))
        require(not names, f"Unclosed namespace in {file}")
    return result


def audit(files):
    expected = public_theorems(files)
    source = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    targets = CHECK.findall(source)
    require(expected and len(targets) == len(set(targets)), "Empty or duplicate audit index.")
    require(set(targets) == expected, f"Audit index mismatch: {set(targets) ^ expected}")
    output = run("lake", "env", "lean", "Audit.lean", capture=True)
    found = REPORT.findall(output)
    require([name for name, _ in found] == targets, f"Unexpected audit output:\n{output}")
    require(not REPORT.sub("", output).strip(), f"Other messages in audit:\n{output}")
    record = (ROOT / "docs/axioms.txt").read_text(encoding="utf-8")
    require(output.split() == record.split(), "Axiom dependencies differ from docs/axioms.txt.")
    used = set()
    for name, body in found:
        dependencies = {item.strip() for item in body.split(",") if item.strip()}
        require(dependencies <= ALLOWED, f"{name} uses {dependencies - ALLOWED}")
        used |= dependencies
    print(f"{len(found)} public theorems audited. Axioms: {', '.join(sorted(used))}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Replay the project modules.")
    parser.add_argument("--replay-only", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    files = [ROOT / "Passage.lean", *sorted((ROOT / "Passage").glob("*.lean"))]
    if args.replay_only:
        for path in files:
            mod = ".".join(path.relative_to(ROOT).with_suffix("").parts)
            env = dict(os.environ, PASSAGE_REPLAY_MODULE=mod, LEAN_NUM_THREADS="1")
            output = run("lean", "scripts/Replay.lean", capture=True, env=env)
            require(output.strip() == f"checked {mod}", f"Unexpected replay output: {output}")
            print(output.strip(), flush=True)
        print(f"Kernel replay from imports passed for {len(files)} modules.")
        return
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    print("Toolchain:", (ROOT / "lean-toolchain").read_text().strip())
    print("Mathlib:", mathlib["rev"])
    run("lake", "build")
    audit(files)
    if args.replay:
        run("lake", "env", sys.executable, "scripts/verify.py", "--replay-only")
    result = run(sys.executable, "scripts/check_examples.py", capture=True)
    reference = (ROOT / "docs/examples.txt").read_text(encoding="utf-8")
    require(result.strip() == reference.strip(), f"Example transcript changed:\n{result}")
    print(result.rstrip())
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
