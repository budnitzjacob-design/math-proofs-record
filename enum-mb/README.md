# Verification packages, December 16, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/dddcfc4405ba3f3ac17d706be089cbe25b6041eb). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Lower bounds for makespan balancing with enumerated anchors

[PDF](enum-mb.pdf) · [Verification](enum-mb-verification.zip) · [Audit](enum-mb-audit.txt)

Proposition 3 is the first tier of the construction. Higher tiers improve it from nine machines onward and give a sharp leading constant of one half for two shops. A second family improves selected small cases. Likely priority for these improvements.

Lean verifies both families of anchor execution bounds, the candidate shop costs, and finite arithmetic. The manuscript links those checks to the scheduling model and derives the two-shop limit using the published upper bound.
