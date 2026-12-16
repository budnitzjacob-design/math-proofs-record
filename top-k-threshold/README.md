# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/715d022f53c1894aa59b5a89b83b6fc02d4538ea). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## A linear threshold for exact metric distortion in top-k voting

[PDF](top-k-threshold.pdf) · [Verification](top-k-threshold-verification.zip) · [Audit](top-k-threshold-audit.txt)

Sun and Zhu proved exact distortion for two reported choices and asked about longer ballots. This rule reads one rank at a time. The known lower bound is exact once the candidate count reaches (2 + √2) times the ballot length. The smallest possible threshold for each length remains unsettled.

Lean checks the cyclic lower example, a quadratic threshold for a different rule and the aggregate integer inequality. The linear threshold for the first-depth rule is proved in prose.
