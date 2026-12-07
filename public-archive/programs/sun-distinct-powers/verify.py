#!/usr/bin/env python3
"""Check a proposed counterexample independently by testing every ordering."""
import argparse
import itertools
import math


def literal_check(modulus, residues):
    if modulus < 1 or math.gcd(modulus, 210) != 1:
        raise ValueError("the cyclic group has an element of prohibited order")
    if len(residues) != 7 or len(set(residues)) != 7 or any(
        a < 0 or a >= modulus for a in residues
    ):
        raise ValueError("supply seven distinct residues in the standard range")
    for order in itertools.permutations(residues):
        if len({i * a % modulus for i, a in enumerate(order, 1)}) == 7:
            return order
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modulus", type=int)
    parser.add_argument("residues", type=int, nargs=7)
    args = parser.parse_args()
    order = literal_check(args.modulus, args.residues)
    print(f"Counterexample modulo {args.modulus}" if order is None else f"Valid ordering: {order}")
