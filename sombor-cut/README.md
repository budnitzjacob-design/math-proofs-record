# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/2d55657db5da50776137c61aa275b600f53664df). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Two Sombor indices at fixed cyclomatic number

[PDF](sombor-cut.pdf) · [Verification](sombor-cut-verification.zip) · [Audit](sombor-cut-audit.txt)

Albalahi proved both extrema for cycle rank ℓ ≥ 3 and order at least 2ℓ + 1. This proof also covers orders 2ℓ − 1 and 2ℓ, including the single-leaf maximum at 2ℓ. Priority for these boundary cases remains open.

Lean checks cut parity, the single-leaf degree budget and radical intervals. The graph characterization is proved in the paper. Python enumerates the two smallest boundary orders.
