# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/325d66657699f701faf7610968a6882b4c3d6782). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Two Sombor indices at fixed cyclomatic number

[PDF](sombor-cut.pdf) · [Verification](sombor-cut-verification.zip) · [Audit](sombor-cut-audit.txt)

Albalahi proved both extrema for ℓ ≥ 3 and n ≥ 2ℓ + 1. The likely new part is the extension to 2ℓ − 1 and 2ℓ, especially the change to one leaf for the complementary maximum at 2ℓ. No firstness claim. [Comparison source](https://doi.org/10.47443/dml.2026.217).

Lean checks cut parity, the single-leaf degree budget and radical intervals. The graph characterization is proved in the paper. Python enumerates the two smallest boundary orders.
