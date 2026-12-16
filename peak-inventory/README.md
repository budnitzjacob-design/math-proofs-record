# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/0caeb2823b3cbc67ce0574e724a08365b6361205). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Peak inventory and the number of maximizing epochs

[PDF](peak-inventory.pdf) · [Verification](peak-inventory-verification.zip) · [Audit](peak-inventory-audit.txt)

For fixed integer shifts, deciding whether inventory reaches a threshold is strongly NP-complete. A prescribed level can be missed at every epoch. The actual maximum is always attained. Adding one guaranteed solution gives a counting hardness proof for the latter case. Priority remains unresolved.

Lean checks cyclic arithmetic, Chinese remaindering and a target-level correspondence given a valid encoding. The construction, counting correction, complexity results and real-time extension use written proofs.
