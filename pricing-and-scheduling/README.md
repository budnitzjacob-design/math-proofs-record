# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/c12822b532751675592baa5e16bc8b121698e071). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Static prices with a free second report

[PDF](binary-price-coverage.pdf) · [Verification](binary-price-coverage-verification.zip) · [Audit](binary-price-coverage-audit.txt)

Static prices capture two fifths of the information surplus when the second-highest-mean alternative reaches its upper value with probability at least one half. The guarantee uses a conditional reserve after free disclosure. The unrestricted question remains open.

Lean checks pointwise inequalities and conditional revenue implications. The buyer response and the restricted guarantee are proved in the paper.

## Rounding robust appointment schedules

[PDF](appointment-rounding.pdf) · [Verification](appointment-rounding-verification.zip) · [Audit](appointment-rounding-audit.txt)

A deterministic rational linear program and rounding algorithm give a factor of 20/3 for box uncertainty and heterogeneous linear costs. The guarantee improves the source paper’s linear factor. Priority for the first constant approximation is unconfirmed.

Lean checks components of the reduction and rounding inequalities under their stated hypotheses. The rational grid, bit complexity and final algorithm are written proofs.
