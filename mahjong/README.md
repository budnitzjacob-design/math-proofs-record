# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/518b03a78fe556a8813f4c8f4bc0f2a956dd5964). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Full-Sided Waits in Generalized Taiwanese Mahjong

[PDF](mahjong.pdf) · [Verification](mahjong-verification.zip) · [Audit](mahjong-audit.txt)

Likely priority for the general classification with m = n + 2. For n at least four there are 48n + 4 waits, 26 minimal and 3n + 2 live. The eleven live nine-rank hands and the nine-rank counts were known. The wider problems for arbitrary m remain open in this work.

TaiwaneseMahjong.Main checks contraction, expansion, family validity and distinctness, and six equalities. centralRun checks the excess-list argument. Exhaustiveness and minimality rely on the written proof and Python checks through n = 17.
