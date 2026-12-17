# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/f6309f53e770b705e2a0ccc532aa04fd5637e91e). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Two Sombor indices at fixed cyclomatic number

[PDF](sombor-cut.pdf) · [Verification](sombor-cut-verification.zip) · [Audit](sombor-cut-audit.txt)

For cyclomatic number at least three and order at least twice that number minus one, two edges between degrees two and three normally give both extrema. At exactly twice the cyclomatic number, a single leaf instead maximizes the complementary diminished index. Priority remains unconfirmed.

Lean checks cut parity, the single-leaf degree budget and radical intervals. The graph characterization is proved in the paper. Python enumerates the two smallest boundary orders.
