# Verification packages, December 16, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/f2a0bd221ad3cbc535edf86e0422cd536e18cbf5). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Counting rhythms with a prescribed number of antipodal pairs

[PDF](rhythmic-antipodes.pdf) · [Verification](rhythmic-antipodes-verification.zip) · [Audit](rhythmic-antipodes-audit.txt)

Chemillier and Truchet counted the zero-pair case. This gives joint counts by onsets and antipodal pairs for rotations and reflections. Priority for the positive-p formulas remains provisional.

Lean checks the labeled counts and rotation fixed-point formulas. The reflection and bracelet counts use written proofs and a separate finite check.

## When tie breaking changes a cumulative subtraction game

[PDF](subtraction-ties.pdf) · [Verification](subtraction-ties-verification.zip) · [Audit](subtraction-ties-audit.txt)

The source conjectures which rules show a difference and predicts the first heap. This gives a proof of the predicted threshold and exact scores.

Lean checks the outcome recurrence, the agreement criterion and the first differing heap.

## A smaller sabotage bound for complete bipartite graphs

[PDF](bipartite-sabotage.pdf) · [Verification](bipartite-sabotage-verification.zip) · [Audit](bipartite-sabotage-audit.txt)

The source asks whether its upper bound is exact. The trap strategy gives a strictly smaller bound for large parts and specific counterexamples.

Lean verifies the visit bound for every reachable state of the stated strategy. The paper relates the state model to the graph game.
