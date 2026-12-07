#!/usr/bin/env python3
"""Independently audit a sweep by anchoring a vertex of weighted degree at least 12."""
import argparse
from collections import defaultdict
import itertools
import json
import math
from pathlib import Path
import time

from verify import literal_check


def audit(modulus, deadline, limit, square_blocks=False):
    images = [
        {i * a % modulus: i for i in range(1, 8)}
        for a in range(modulus)
    ]
    if any(len(image) not in (1, 7) for image in images):
        raise ValueError("the order hypothesis failed")
    weights = {
        (a, b): sum(i != images[b][y] for y, i in images[a].items() if y in images[b])
        for a in range(modulus) for b in range(a + 1, modulus)
    }
    # Zero has no collisions with another residue. Each nonzero residue has
    # seven different images, so an image lookup counts each collision once.
    groups = defaultdict(list)
    for a in range(modulus):
        groups[math.gcd(a, modulus)].append(a)
    block_checks = 0
    if square_blocks:
        # For 121, Ma covers k<=6 units with coefficients 1,...,k.
        # Units and nonunits cannot collide under coefficients 1,...,7.
        if modulus != 121:
            raise ValueError("the block audit is scoped to modulus 121")
        for k in range(7):
            exponents = range(k + 1, 8)
            for entries in itertools.combinations(range(11), 7 - k):
                if time.monotonic() >= deadline:
                    return {"modulus": modulus, "complete": False, "block_checks": block_checks}
                if not any(
                    len({r * a % 11 for r, a in zip(exponents, order)}) == len(entries)
                    for order in itertools.permutations(entries)
                ):
                    return {"modulus": modulus, "complete": False, "unresolved_block": entries,
                            "unit_count": k, "block_checks": block_checks}
                block_checks += 1
        groups = {1: groups[1]}
    examined = 0
    checked = 0
    for anchor in (entries[0] for entries in groups.values()):
        candidates = sorted(
            (a for a in range(modulus) if a != anchor and (not square_blocks or a in groups[1])),
            key=lambda a: -weights[tuple(sorted((a, anchor)))],
        )
        degrees = [weights[tuple(sorted((a, anchor)))] for a in candidates]
        def select(start, prefix, degree):
            needed = 6 - len(prefix)
            if degree + sum(degrees[start:start + needed]) < 12:
                return
            if needed == 0:
                yield prefix
                return
            for j in range(start, len(candidates) - needed + 1):
                yield from select(j + 1, (*prefix, candidates[j]), degree + degrees[j])

        for entries in select(0, (), 0):
            examined += 1
            if examined > limit or (examined % 256 == 1 and time.monotonic() >= deadline):
                return {"modulus": modulus, "complete": False, "anchored_sets": examined - 1,
                        "literal_checks": checked}
            subset = tuple(sorted((*entries, anchor)))
            weight = sum(weights[pair] for pair in itertools.combinations(subset, 2))
            if weight >= 42:
                checked += 1
                if literal_check(modulus, subset) is None:
                    return {"modulus": modulus, "complete": False, "witness": subset,
                            "anchored_sets": examined, "literal_checks": checked}
    return {"modulus": modulus, "complete": True, "anchored_sets": examined,
            "literal_checks": checked, "block_checks": block_checks}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--seconds", type=int, default=15)
    parser.add_argument("--per-modulus-candidates", type=int, default=100_000)
    parser.add_argument("--square-blocks", action="store_true")
    args = parser.parse_args()
    saved = json.loads(args.checkpoint.read_text())
    deadline = time.monotonic() + args.seconds
    rows = []
    for n in sorted(map(int, saved["completed"])):
        if time.monotonic() >= deadline:
            break
        rows.append(audit(n, deadline, args.per_modulus_candidates, args.square_blocks and n == 121))
        if "witness" in rows[-1]:
            break
    print(json.dumps({"summary": f"independently completed {sum(r['complete'] for r in rows)} moduli",
                      "audit": rows}))


if __name__ == "__main__":
    main()
