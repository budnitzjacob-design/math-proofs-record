# Verification packages, December 16, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/ae05d73e0c8ebaf0fe0f4ec63d8581f05fe21758). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Stable outcomes for proportional contracts

[PDF](proportional-contracts.pdf) · [Verification](proportional-contracts-verification.zip) · [Audit](proportional-contracts-audit.txt)

The source obtains equal shares conditional on existence. This proof guarantees existence throughout the proportional class, including symmetric games. Likely priority for the existence theorem.

Lean checks rational existence and equal shares for symmetric rational games. The paper proves the extension to real data.
