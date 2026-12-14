# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/07503e92c58b26bc2fe31257ac2e2d018a0797f5). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Timed Capture in (Pₖ, C₄)-Free Graphs

[PDF](square-pursuit.pdf) · [Verification](square-pursuit-verification.zip) · [Audit](square-pursuit-audit.txt)

Masjoody’s Proposition 2.1(5) implies the cop count. Its proof with the last post vacated gives the turn bound after the initial placement. This paper makes the timing explicit and verifies the strategy in Lean. No priority claimed for the bound or method.

Square.timed checks capture within k − 2 cop turns after placement for every common start of k − 3 cops and every robber start, for k ≥ 5 on connected simple graphs excluding induced Pₖ and C₄. Square.splitWalk, Square.finish and Square.chase prove the strategy in a list-based game model. The path lower bound is in prose. Python checks finite examples separately.
