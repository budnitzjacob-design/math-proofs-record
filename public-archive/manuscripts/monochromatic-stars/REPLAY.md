# Two edge colors avoiding monochromatic three-edge stars

Run `lean BicliqueCheck.lean` under the included Lean toolchain. Lean checks `local_star_indicator`, `normalized_biclique_table`, `biclique_comparisons` and `k33_star_count`. The source prints their transitive axiom report. No Mathlib dependency is required.

The PDF gives the universal graph proof. Its sign expansion and application of the published extremal theorems are in prose. The local identity and finite arithmetic are checked in Lean. The upper bound follows from Sah, Sawhney, Stoner and Zhao's published reverse Sidorenko inequality. Priority for the particular reduction is unresolved.

Compile the reading edition with `tectonic monochromatic-stars.tex`.
