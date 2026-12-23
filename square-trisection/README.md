# Six Pieces Are Necessary for Square Trisection

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*  
December 22, 2026

[Article](https://jacobbudnitz.com/mathematics/square-trisection) · [Paper](Trisection.pdf) · [TeX](Trisection.tex) · [Priority review](PRIORITY.md) · [Checksums](SHA256SUMS)

Six pieces suffice by translation. The lower bound settles the 2010 conjecture of Blanvillain and Pach. Even allowing reflections and shared boundaries of positive area, five closed pieces cannot cover three labelled unit squares and reassemble into a square of side √3. Each piece must belong to a single small square and interiors must be disjoint within each cover.

## What Lean checks

Lean 4.36.0 verifies Theorems 1 and 2. See `Square.Construction.exact_closed_minimum` in Exact.lean and `Square.Cut.finite_obstruction` in FiniteCut.lean. The fractional lower bound is `Square.Rect.minimum_six`. The reported axioms are propext, Classical.choice and Quot.sound. The release check rebuilt two integration modules and all five extensions against compiled dependencies and ran the statement audit. The minimum module and five extensions passed kernel replay from their imports. We make no claim of a full replay from an empty environment. The area gap and transport equivalence in Theorems 3 and 4 have written proofs.

## Reproduction

Download all three archives from this directory. Each supplies a different part of the same tree. The [main archive](square-trisection.zip) includes the statements, manuscript source, verification logs, source manifest and part of the certificates. [Cases 1](square-trisection-cases-1.zip) and [Cases 2](square-trisection-cases-2.zip) supply the remaining certificate modules.

From this directory in a checkout, run

```sh
shasum -a 256 -c SHA256SUMS
unzip square-trisection.zip
unzip square-trisection-cases-1.zip
unzip square-trisection-cases-2.zip
cd TrisectionProof
shasum -a 256 -c COMPLETE.sha256
```

Then follow START.md. The original README describes the earlier fractional theorem. The full package contains 2,521 Lean source files. See logs/release-replay.log for the release build and axiom audit and logs/kernel.log for the module checks.

Jacob Budnitz selected the problem and directed the investigation. OpenAI Codex developed the arguments, wrote the Lean code, performed the checks and drafted the manuscript.

The [website source revision](https://github.com/budnitzjacob-design/portfolio/commit/3ee1ee95c02f8b2651387aa126f429a34f710ecc) is `3ee1ee95c02f8b2651387aa126f429a34f710ecc`. The PDF and three proof archives match that version byte for byte. The [verification register](https://github.com/budnitzjacob-design/portfolio/blob/3ee1ee95c02f8b2651387aa126f429a34f710ecc/lean-verification/supplements/square-trisection.json) gives the SHA-256 hashes and named declarations.
