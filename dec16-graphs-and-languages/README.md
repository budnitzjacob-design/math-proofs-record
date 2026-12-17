# Graph invariants, chessboards and formal languages

December 16, 2026

Jacob Budnitz  
Compute sponsored by [Luminal](https://www.luminal.com/)

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/325d66657699f701faf7610968a6882b4c3d6782). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan and Python 3. The Mathlib packages fetch a pinned version. Each package includes the TeX source. The checks cover the specific steps described below.

## Small divisors on Ferrers rook graphs

[Archive](https://jacobbudnitz.com/mathematics/ferrers-rook-divisors/) · [PDF](ferrers-rook-divisors.pdf) · [Verification](ferrers-rook-divisors-verification.zip) · [Audit](ferrers-rook-divisors-audit.txt) · [Related paper](https://arxiv.org/abs/2405.07947)

Jensen and coauthors published the eight-cell board and claimed gonality five. Likely priority here is for the four-chip refutation of Theorem 4.6 and the family with an unbounded gap in Conjecture 3.3. [Comparison source](https://doi.org/10.46787/pump.v8i.4174).

Lean verifies the case conditions, excluded-row counts and one-step firing certificate. The paper relates this certificate to divisorial gonality.

## Odd colorings of rectangular bishop graphs

[Archive](https://jacobbudnitz.com/mathematics/bishop-odd-coloring/) · [PDF](bishop-odd-coloring.pdf) · [Verification](bishop-odd-coloring-verification.zip) · [Audit](bishop-odd-coloring-audit.txt) · [Earlier rectangular formulas](https://doi.org/10.5281/zenodo.25029837)

Gonzalez and subsequent deposits give both values. This exposition pairs the two parities of each block and includes a Lean check of the packing and color compatibility.

Lean verifies the maximum packing size and pairwise compatibility of the flip colors. The parity reduction and the sharp color count are written arguments.

## What finite Boolean observations can decide

[Archive](https://jacobbudnitz.com/mathematics/finite-observation/) · [PDF](finite-observation.pdf) · [Verification](finite-observation-verification.zip) · [Audit](finite-observation-audit.txt) · [Related paper](https://arxiv.org/abs/2509.22598)

The finite bound is implicit in Hayashi and Kamigaito. The converse allows arbitrary predicates. The automaton construction is an existence result with no efficiency claim.

Lean checks the cardinality equivalence, bounded automata construction and unary obstruction. The optimal observation count is derived in the paper.

## Letter maps in colexicographic order

[Archive](https://jacobbudnitz.com/mathematics/wheeler-letter-maps/) · [PDF](wheeler-letter-maps.pdf) · [Verification](wheeler-letter-maps-verification.zip) · [Audit](wheeler-letter-maps-audit.txt) · [Related paper](https://arxiv.org/abs/2606.29405)

D’Agostino and Paradiso already give the alternating sequence for binary complementation. The same sequence works for tied images by comparing lengths. This is a specialization of their criterion. No priority claimed. [Comparison source](https://arxiv.org/abs/2606.29405v3).

Lean checks piecewise monotonicity exactly for strictly increasing letter maps. The Wheeler conclusion uses the published characterization in the text.

## The Wiener index minus total eccentricity on trees

[Archive](https://jacobbudnitz.com/mathematics/wiener-eccentricity-trees/) · [PDF](wiener-eccentricity-trees.pdf) · [Verification](wiener-eccentricity-trees-verification.zip) · [Audit](wiener-eccentricity-trees-audit.txt) · [Cambie, Theorem 5.1](https://arxiv.org/abs/2005.03864)

Cambie proved the stronger connected-graph theorem in 2021. This tree argument reduces the finite check to order eight by counting ancestors of an added leaf.

Lean checks the final integer inequality in the leaf argument. The distance estimates and path formulas are proved in the paper.

## The second Zagreb index and maximum density

[Archive](https://jacobbudnitz.com/mathematics/zagreb-density/) · [PDF](zagreb-density.pdf) · [Verification](zagreb-density-verification.zip) · [Audit](zagreb-density-audit.txt) · [Related paper](https://www.dmlett.com/archive/v16/DML25_v16_pp88-93.pdf)

Došlić and coauthors already give the clique examples and their growth rate. The strict density bound supplies a sufficient range, leaving a gap to their obstruction. No firstness or optimal constant claimed. [Comparison source](https://doi.org/10.47443/dml.2025.169).

Lean verifies the positive-root and threshold inequalities. Sampling and the spectral estimate are written proofs.

## Two Sombor energies on biregular graphs

[Archive](https://jacobbudnitz.com/mathematics/sombor-energy-weights/) · [PDF](sombor-energy-weights.pdf) · [Verification](sombor-energy-weights-verification.zip) · [Audit](sombor-energy-weights-audit.txt) · [Related paper](https://arxiv.org/abs/2508.06531)

Trureturing gave the seven-vertex elliptic example. Newton’s rational-eigenvalue obstruction implies both regular cases. The proof here treats all positive bipartite biregular degree pairs. No priority claimed. [Comparison source](https://doi.org/10.5281/zenodo.23690166).

Lean verifies the arithmetic of the two nonzero squared singular values and the split graph irrationality step. The Galois argument is a written proof.

## A density bound for line graph signature

[Archive](https://jacobbudnitz.com/mathematics/line-signature-density/) · [PDF](line-signature-density.pdf) · [Verification](line-signature-density-verification.zip) · [Audit](line-signature-density-audit.txt) · [Related paper](https://aletheia-technologies.it/research/line-graph-signature-beyond-the-2-core/reader/)

The spectral identity and cycle-rank bound appear in Paone and Paone. Counting eigenvalues gives sufficient density conditions. The general conjecture remains outside this result.

Lean checks the counting identities and threshold arithmetic assuming the spectral counts. The matrix arguments are written proofs.

## Two determinant bounds for graph energy

[Archive](https://jacobbudnitz.com/mathematics/nonsingular-energy-bounds/) · [PDF](nonsingular-energy-bounds.pdf) · [Verification](nonsingular-energy-bounds-verification.zip) · [Audit](nonsingular-energy-bounds-audit.txt) · [Related paper](https://arxiv.org/abs/2207.04599)

This note derives bipartite and sparse bounds from determinant estimates. Earlier work gives stronger results in overlapping regimes. The ten-number example concerns a relaxation only.

Lean checks the scalar bounds after the determinant estimates. The accompanying rational arithmetic verifies the moment example.
