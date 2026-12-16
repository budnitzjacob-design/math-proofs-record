# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/680f670f18e4ea89e41551148fa0a8f2701c8f91). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Tight examples for sequential greedy drone coverage

[PDF](greedy-coverage.pdf) · [Verification](greedy-coverage-verification.zip) · [Audit](greedy-coverage-audit.txt)

Oommen and Luo gave a tight example with two drones. The same bound is attained for every fleet size in the model allowing deliveries to share a location. Each greedy pass clears one tier. Splitting every tier across the fleet and reversing the order serves everyone. Priority for the general result remains unresolved.

Lean checks the integer identities and inequalities for tier sizes, durations and deadlines. The geometry and scheduling argument are written proofs. Numerical simulations cover fleet sizes one through four.
