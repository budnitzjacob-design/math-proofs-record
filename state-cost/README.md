# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/346be96ad4e76a867e39e242a47f45a89ba4d41b). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## The semi-perfect threshold in the repeated prisoner’s dilemma

[PDF](state-cost.pdf) · [Verification](state-cost-verification.zip) · [Audit](state-cost-audit.txt)

Earlier work settled part of the payoff range. This proof shows that no larger machine can survive a higher cost than the two-state alternator when players can replace their machines at every date on the path. Priority for the unrestricted result remains open.

Lean checks the exact semi-perfect threshold for integer payoffs and positive rational state costs, including both upper bounds and the alternator. The real-valued result is proved in the paper.
