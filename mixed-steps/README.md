# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/8fa761baf94e0fcae2141d6ddeed7f0ae9e466db). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Dichromatic growth for arbitrary local transitivity sequences

[PDF](mixed-steps.pdf) · [Verification](mixed-steps-verification.zip) · [Audit](mixed-steps-audit.txt)

Bonato and colleagues determined the growth rate for consecutive zero steps. The same rate holds when one steps appear anywhere. For a fixed oriented graph, the number of colors grows on the scale of two raised to half the number of zeros. The limiting constant is still open.

Lean checks the tournament embedding, a weaker exponential lower bound and the consecutive-zero upper bound. The arbitrary-word upper bound for oriented graphs is proved in prose. The stronger lower estimate uses Bonato and colleagues’ Theorem 41.
