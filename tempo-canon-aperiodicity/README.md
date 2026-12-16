# Verification packages, December 16, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/8377b36eb108c421232fa976e202ccacdc455d65). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Aperiodicity of transposed blocks in infinite tempo canons

[PDF](tempo-canon-aperiodicity.pdf) · [Verification](tempo-canon-aperiodicity-verification.zip) · [Audit](tempo-canon-aperiodicity-audit.txt)

Callender states the real-valued claim and defers the proof. This proves the result for every abelian group, with length one as the exact exception. Likely priority for the proof at this scope.

Lean checks the full vanishing result for block length at least two and the length-one example.
