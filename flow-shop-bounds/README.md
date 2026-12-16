# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/1bdeede34d8d44d2bbb1f868b886d071c05570b3). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Approximation bounds for distributed proportionate flow shops

[PDF](flow-shop-bounds.pdf) · [Verification](flow-shop-bounds-verification.zip) · [Audit](flow-shop-bounds-audit.txt)

First fit matches the guarantee of a method that enumerates leading jobs. The paper also determines the worst-case ratio of longest-first scheduling by current makespan when machines per shop are at least as numerous as shops. Gong and colleagues already gave a fixed-stage approximation scheme. Priority for the sharper bounds remains unsettled.

Lean checks the two-job theorem and arithmetic lemmas for the ratio and rounding arguments. The improved first-fit bound, scheduling reductions, dynamic program and uniform running time have written proofs.
