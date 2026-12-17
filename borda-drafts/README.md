# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/5394fbe5167612d92e510c88006499e03cd59e78). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Turn sums in universal Borda drafts

[PDF](borda-drafts.pdf) · [Verification](borda-drafts-verification.zip) · [Audit](borda-drafts-audit.txt)

For three or more agents, paired turns in these drafts have zero-based sum at most the number of goods. Matthew-Eucaristo posted both classifications and the turn-sum proof on December 1. This edition gives a Lean verification.

Lean verifies both characterizations and the count of normalized first halves. The paper counts relabellings.

[Prior proof, December 1](https://github.com/Matthew-Eucaristo/universal-efx-draft-classification/blob/36b2eeab0c863586008695284b27a53d326cb607/proof.tex)
