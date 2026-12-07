#!/usr/bin/env python3
"""Run one search worker at a time and checkpoint each completed modulus."""
import argparse
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time

from verify import literal_check

SOURCE = Path(__file__).with_name("search.cpp")


def check_control(worker, modulus, seconds):
    from itertools import combinations

    baseline_count = 0
    for residues in combinations(range(1, modulus), 6):
        entries = (0, *residues)
        if literal_check(modulus, entries) is None:
            raise RuntimeError(f"literal control found a witness: {entries}")
        baseline_count += 1
    # Also test subsets omitting zero, using a disjoint enumeration.
    for entries in combinations(range(1, modulus), 7):
        if literal_check(modulus, entries) is None:
            raise RuntimeError(f"literal control found a witness: {entries}")
        baseline_count += 1
    fast = json.loads(subprocess.check_output([worker, str(modulus)], timeout=seconds))
    slow = json.loads(subprocess.check_output([worker, str(modulus), "--unpruned"], timeout=seconds))
    if fast["witness"] != slow["witness"] or slow["witness"] is not None:
        raise RuntimeError(f"control mismatch at modulus {modulus}")
    return {"modulus": modulus, "literal_subsets": baseline_count, "fast": fast, "slow": slow}


def save(path, payload):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(payload, indent=2) + "\n")
    temporary.replace(path)


def run(args):
    deadline = time.monotonic() + args.seconds
    version = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    report = {"source_sha256": version, "completed": {}}
    if args.checkpoint.exists():
        report = json.loads(args.checkpoint.read_text())
        if report["source_sha256"] != version:
            raise ValueError("use a new checkpoint for this version of the C++ source")
    with tempfile.TemporaryDirectory(prefix="sun-powers-") as directory:
        worker = Path(directory) / "search"
        subprocess.run(
            [args.compiler, "-std=c++17", "-O3", "-Wall", "-Wextra", str(SOURCE), "-o", worker],
            check=True,
            timeout=min(20, args.seconds),
        )
        if args.controls:
            rejected = 0
            for modulus, residues in [(7, range(7)), (11, [1] * 7)]:
                try:
                    literal_check(modulus, tuple(residues))
                except ValueError:
                    rejected += 1
            if rejected != 2:
                raise RuntimeError("the verifier accepted a damaged input")
            report["controls"] = [
                check_control(worker, n, args.per_modulus) for n in (11, 13)
            ]
            report["rejected_controls"] = rejected
            save(args.checkpoint, report)
        pending = [
            n for n in range(args.start, args.stop + 1)
            if math.gcd(n, 210) == 1 and str(n) not in report["completed"]
        ]
        prior = next(
            (row["witness"] for row in report["completed"].values() if row["witness"] is not None),
            None,
        )
        report["stop_reason"] = "witness" if prior is not None else "range complete"
        for n in pending if prior is None else ():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                report["stop_reason"] = "wall-clock limit"
                break
            started = time.monotonic()
            try:
                result = json.loads(subprocess.check_output(
                    [worker, str(n)], timeout=min(remaining, args.per_modulus)
                ))
            except subprocess.TimeoutExpired:
                report["stop_reason"] = f"timed out at modulus {n}"
                break
            result["seconds"] = round(time.monotonic() - started, 6)
            if result["witness"] is not None:
                if literal_check(n, result["witness"]) is not None:
                    raise RuntimeError("independent verifier found a successful ordering")
                report["stop_reason"] = "witness"
            report["completed"][str(n)] = result
            save(args.checkpoint, report)
            if result["witness"] is not None:
                break
        report["requested_range"] = [args.start, args.stop]
        save(args.checkpoint, report)
    print(json.dumps({
        "summary": report["stop_reason"],
        "completed_moduli": sorted(map(int, report["completed"])),
        "witnesses": [r for r in report["completed"].values() if r["witness"] is not None],
        "checkpoint_filename": args.checkpoint.name,
    }))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=61)
    parser.add_argument("--stop", type=int, default=139)
    parser.add_argument("--seconds", type=int, default=45)
    parser.add_argument("--per-modulus", type=int, default=8)
    parser.add_argument("--compiler", default="c++")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--checkpoint", type=Path, default=Path(
        os.environ.get("RESEARCH_ARTIFACT_DIR", ".")
    ) / "sun-powers-checkpoint.json")
    args = parser.parse_args()
    if not 11 <= args.start <= args.stop <= 1000 or min(args.seconds, args.per_modulus) < 1:
        parser.error("require 11 <= start <= stop <= 1000 and positive time limits")
    args.checkpoint.parent.mkdir(parents=True, exist_ok=True)
    with args.checkpoint.with_suffix(args.checkpoint.suffix + ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        run(args)
