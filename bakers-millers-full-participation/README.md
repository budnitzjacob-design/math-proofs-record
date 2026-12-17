# Verification packages, December 16, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/59aff9e279ba0d990630f47901666b747a342280). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Full participation in Bakers and Millers games

[PDF](bakers-millers-full-participation.pdf) · [Verification](bakers-millers-full-participation-verification.zip) · [Audit](bakers-millers-full-participation-audit.txt)

The source asks whether a game has a pure equilibrium with everyone at a regular location. The reduction proves strong NP-completeness. Priority for the uniform tests and the two-location example is provisional.

Lean checks both directions of the exact-cover reduction, the two uniform inequalities and the two-location separation. The running-time and encoding analysis is proved in prose.
