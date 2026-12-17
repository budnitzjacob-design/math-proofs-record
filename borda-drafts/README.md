# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/e2b73a3348bab30cf54242c8a17a25ec28369e4f). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Universal Borda drafts at the two longest lengths

[PDF](borda-drafts.pdf) · [Verification](borda-drafts-verification.zip) · [Audit](borda-drafts-audit.txt)

Which picking orders guarantee envy-freeness up to any good for every positive Borda profile? For at least three agents, the known constructions exhaust both longest lengths. A pair of turns must have zero-based sum at most the number of goods. Priority for necessity remains open.

Lean verifies both characterizations and the count of normalized first halves. The paper counts relabellings.
