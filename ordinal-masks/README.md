# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/c6e9e2a90bd7e63dd996d4cf5b8b99ca2394544e). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Convergence and cycles in ordinal opinion dynamics

[PDF](ordinal-masks.pdf) · [Verification](ordinal-masks-verification.zip) · [Audit](ordinal-masks-audit.txt)

Must every strictly two-Lipschitz rank rule admit asynchronous cycles? No. A rule that always takes the smallest or second smallest neighboring opinion admits a decreasing potential. Some such rules also reproduce the published three-agent synchronous cycle. Priority for the asynchronous result remains unresolved.

Lean checks the rank conditions, decrease of the potential on opinion changes, the move bound and the three-agent synchronous cycle. The continuum argument is in the manuscript.
