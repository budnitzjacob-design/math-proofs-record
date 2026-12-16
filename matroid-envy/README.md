# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/4da9145acf39549daf4a63cd0fd9e8f59a7230ec). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Sharp envy bounds for cyclic partition matroids

[PDF](matroid-envy.pdf) · [Verification](matroid-envy-verification.zip) · [Audit](matroid-envy-audit.txt)

An earlier four-item example already showed that one deletion can fail. For a circle with m marked items and n agents, this paper gives the exact allowance. Divide m by n − 1 and round up. The answer stays the same even when each agent can imagine a different feasible assignment that preserves their bundle. Priority for this formula remains open.

Lean checks the block constraint, ordinary failure at (r+1)(n−1) blocks, the two-agent epistemic examples and the common-block construction. The sharp optimum and general epistemic argument are written proofs.
