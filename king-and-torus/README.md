# Verification packages, December 15, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/4f5793bbbeeb6ce2f0f4dab36233733557822df9). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Three copies suffice for every king graph

[PDF](king-three.pdf) · [Verification](king-three-verification.zip) · [Audit](king-three-audit.txt)

The lower bound and widths three and four were known. A single three-copy construction improves the previous general upper bound of four and settles every board with both dimensions at least five.

Lean constructs finite words, proves exact alternation and rules out fewer than three copies for boards with both dimensions at least three.

## Three copies for toroidal grids with three rows

[PDF](three-row-torus.pdf) · [Verification](three-row-torus-verification.zip) · [Audit](three-row-torus-audit.txt)

The source gives words for lengths three and four. The formula works at every length, refuting the conjecture for all lengths from five on. Both dimensions at least four is a separate question.

Lean checks the position construction, conversion to a uniform word, lower bound, coordinate swap and infinite family of counterexamples.
