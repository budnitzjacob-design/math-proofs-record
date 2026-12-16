# Verification packages, December 16, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/41ea8c70d91c599ed993df97c074fdf73f0f01a0). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Full option sets in half-electorate voting

[PDF](half-electorate-options.pdf) · [Verification](half-electorate-options-verification.zip) · [Audit](half-electorate-options-audit.txt)

A December 6 proof already gives immunity using a default. The parity rule makes every candidate attainable after any fixed report from up to half the electorate. Priority for this stronger property remains provisional.

Lean checks anonymity, Condorcet consistency, the full option set and the immunity implication for the parity rule.
