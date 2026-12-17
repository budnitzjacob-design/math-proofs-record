# Verification packages, December 16, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/325d66657699f701faf7610968a6882b4c3d6782). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Closed forms and existence for semitone-trichord cycles

[PDF](semitone-trichord-cycles.pdf) · [Verification](semitone-trichord-cycles-verification.zip) · [Audit](semitone-trichord-cycles-audit.txt)

Feldman states the recurrences and gives small-order census data. This paper proves closed forms and supplies uniform scalar constructions. Priority is provisional for those results.

Lean checks the transfer recurrence and closed forms, the scalar constructions, and the finite exclusions under the stated model.

## The edit penalty for cross-cardinality voice leading

[PDF](voice-leading-edit-penalty.pdf) · [Verification](voice-leading-edit-penalty-verification.zip) · [Audit](voice-leading-edit-penalty-audit.txt)

The edit metric is established in earlier matching and edit-distance work. This note applies it to pitch multisets, gives the sharp fixed-cardinality threshold and proves a doubling incompatibility. Priority for the musical specialization remains open.

Lean checks the doubling obstruction, padded quotient metric and fixed-cardinality threshold for the stated model.

## One-sided rhythmic paving modulo two

[PDF](one-sided-mod-two-canons.pdf) · [Verification](one-sided-mod-two-canons-verification.zip) · [Audit](one-sided-mod-two-canons-audit.txt)

Standard group algebra implies the dihedral result. An exact alternating-group example displays right paving without left paving. Priority for that musical application and witness remains open.

Lean checks the dihedral criterion and the one-sided example in the finite group table. The supplied Python check identifies that table with the even permutations on four letters.

## Euler--Sombor extrema at fixed domination number

[PDF](euler-sombor-domination.pdf) · [Verification](euler-sombor-domination-verification.zip) · [Audit](euler-sombor-domination-audit.txt)

Newton’s Lemma 2.1 and Theorem 3.1 already give the tree reduction and the connected maximum for every domination number. His equality graph includes the optimizer of the split family. [Comparison source](https://doi.org/10.5281/zenodo.24402919).

The spanning-tree argument, the degree-cap comparison and split-clique optimization are written proofs. The archived Lean supplement addresses scalar inequalities only.

## The minimum Sombor index of a two-tree

[PDF](two-tree-sombor-minimum.pdf) · [Verification](two-tree-sombor-minimum-verification.zip) · [Audit](two-tree-sombor-minimum-audit.txt)

Du and coauthors conjectured the correct path-square shape. This paper proves its uniqueness and corrects the numerical lower bound. Likely priority concerns the proof and sharp formula.

The degree-sequence and extremality arguments are written proofs. The bundled certificate verifies the strict comparison of the radical constants.
