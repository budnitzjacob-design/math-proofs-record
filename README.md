# Math proofs record

Snapshot dated December 4, 2026. Curated public copies of the manuscripts and verification material. The publication and priority status of each claim is stated separately.

## A sharp precinct size for deletion-robust instant runoff

Registered in the local Solved ledger. The `precinct/` directory contains the manuscript PDF, TeX source and `Precinct.lean`. The Lean project uses the pinned toolchain and Mathlib manifest at the repository root.

## Deleting one leaf separates every domination mode

Registered in the local Solved ledger. The `leaf-modes/` directory contains the manuscript PDF, TeX source and complete reproducibility ZIP. The ZIP includes the Lean proof, dependencies and computational checks. Read the paper's priority discussion before citing novelty.

## Two free endpoint choices in a uniform linear hyperpath

Published preprint, [Zenodo record](https://doi.org/10.5281/zenodo.24848772). The `hyperpath/` directory contains the PDF, TeX and Lean source. The underlying numerical divisibility theorem is prior work, and priority for this explanation remains unresolved.

## A counterexample to sharpness in polluted grid bootstrap percolation

Eight blocked sites in a 7 × 7 grid force exactly 16 seeds, one more than the proposed worst-case formula predicts. The [manuscript](polluted-grid/polluted-grid.pdf) gives the seed lower bound and a table of activation times. The full counterexample is verified by `Polluted.exact_counterexample`. Priority remains unresolved.

## The skewness of odd Cartesian grids

The [manuscript](odd-grids/odd-grids.pdf) proves Conjectures 1.3 and 2.4 of Ng, Chia and Ong. Lean verifies the square-sign parity argument. The final declaration, `GridParity.exact_from_published_bounds`, assumes the planar reduction and published bounds used in the written proof. Priority for this application remains unresolved.

## Verification

Install Lean and Lake, then run `lake exe cache get` and `lake env lean` followed by a Lean file path from `precinct/`, `hyperpath/`, `polluted-grid/` or `odd-grids/`. The leaf modes ZIP contains its own full verification instructions. The PDFs present the written arguments. The source and PDF files are retained for inspection and rebuilding.
