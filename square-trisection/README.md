# Six Pieces Are Necessary for Square Trisection

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*  
December 22, 2026

[Article](https://jacobbudnitz.com/mathematics/square-trisection) · [Paper](Trisection.pdf) · [TeX](Trisection.tex) · [Priority review](PRIORITY.md) · [Checksums](SHA256SUMS)

Six pieces suffice by translation. The lower bound settles the 2010 conjecture of Blanvillain and Pach. Even allowing reflections and shared boundaries of positive area, five closed pieces cannot cover three labelled unit squares and reassemble into a square of side √3. Each piece must belong to a single small square and interiors must be disjoint within each cover.

## All four theorems checked in Lean

The [verification supplement](square-trisection-all.zip) supersedes the original verification note on page 8. The paper and its original three proof archives are unchanged.

| Result | Lean declaration |
|---|---|
| Minimum of six | Square.Construction.exact_closed_minimum |
| Finite obstruction | Square.Cut.finite_obstruction |
| Uniform positive area gap | Square.Area.uniform_area_gap |
| Grid corollary, including closed-cell boundary contacts | Square.Area.rectangular_gap |
| Planar equivalence for arbitrary Euclidean isometries | Square.Area.planar_transport |
| All four results together | Square.Area.all_four |

The formal proof obtains the area gap from a limit of smoothed transports. It uses invariant finitely additive area to handle arbitrary, possibly nonmeasurable pieces in the exact-to-transport implication. The constants in the gap are existential.

Lean 4.36.0 accepted the joint theorem. Each of the fourteen axiom reports lists only propext, Classical.choice and Quot.sound. All seventeen new proof modules passed kernel replay against their imports. This release used the compiled geometry and certificate dependencies and makes no claim of a complete replay from an empty kernel.

## Reproduction

Download [sources and logs](square-trisection.zip), [cases 1](square-trisection-cases-1.zip), [cases 2](square-trisection-cases-2.zip) and the [supplement](square-trisection-all.zip). In a checkout, run

```sh
shasum -a 256 -c SHA256SUMS
unzip square-trisection.zip
unzip square-trisection-cases-1.zip
unzip square-trisection-cases-2.zip
unzip square-trisection-all.zip
cd TrisectionProof
shasum -a 256 -c ALL.sha256
lake update
lake exe cache get
lake env python3 verify_all.py --from-source --jobs 4 --replay
```

See ALL.md for the proof guide and the optional full kernel replay. The combined tree contains 2,539 Lean source files. The supplement includes logs/all-build.log, logs/all-kernel.log and logs/all-inputs.log. The older START.md and EXTRACT.txt describe the first three archives only.

Jacob Budnitz selected the problem and directed the investigation. OpenAI Codex developed the arguments, wrote the Lean code, performed the checks and drafted the manuscript.

The [original website source revision](https://github.com/budnitzjacob-design/portfolio/commit/3ee1ee95c02f8b2651387aa126f429a34f710ecc) is `3ee1ee95c02f8b2651387aa126f429a34f710ecc`. The PDF and three proof archives match that version byte for byte. The [verification register](https://github.com/budnitzjacob-design/portfolio/blob/3ee1ee95c02f8b2651387aa126f429a34f710ecc/lean-verification/supplements/square-trisection.json) gives the SHA-256 hashes and named declarations.

The [verification update](https://github.com/budnitzjacob-design/portfolio/commit/cfd7133a3f4e7c77e86119ce098f4d32d851e397) adds the supplement. See the [updated declaration and hash register](https://github.com/budnitzjacob-design/portfolio/blob/cfd7133a3f4e7c77e86119ce098f4d32d851e397/lean-verification/supplements/square-trisection.json).
