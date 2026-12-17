# Verification packages, December 16, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/16c834c27123e08eea08dffb3174276eb8f678d9). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## A lattice of worker-quasi-stable contracts

[PDF](contract-quasi-stable-lattice.pdf) · [Verification](contract-quasi-stable-lattice-verification.zip) · [Audit](contract-quasi-stable-lattice-audit.txt)

The earlier theorem treats sets of partners. The extension allows parallel contracts and orders outcomes by the firms’ preferences over contract bundles. Priority is provisional.

Lean checks join closure, the finite lattice construction and the re-equilibration operator in the stated choice model.

## Sharp thresholds for ceteris paribus majority cycles

[PDF](cp-majority-cycles.pdf) · [Verification](cp-majority-cycles-verification.zip) · [Audit](cp-majority-cycles-audit.txt)

A ceteris paribus majority cycle first occurs at four individuals with ties and at five under strict coalition rankings. Priority remains unresolved because the exact scope of the closest earlier transitivity theorem could not be verified.

Lean checks the lower bounds, witnesses and incompatibility with triple acyclicity in the coalition-ranking model.

## Mean window variety of balanced binary words

[PDF](balanced-window-variety.pdf) · [Verification](balanced-window-variety-verification.zip) · [Audit](balanced-window-variety-audit.txt)

The paper proves a sharp bound for pairs of balanced binary words and a bound for longer tuples. The translation to intrinsic Fokker blocks and priority for the discrete bound remain open.

Lean checks the coordinate-slicing bounds and sharp two-word constructions in the discrete model.

## When local Wiener optima on cycles are global

[PDF](cycle-wiener-local-maxima.pdf) · [Verification](cycle-wiener-local-maxima-verification.zip) · [Audit](cycle-wiener-local-maxima-audit.txt)

The source asks which colorings are locally optimal. This paper classifies when every local optimum is optimal within its color-class sizes. The strict-inclusion regimes can still contain unclassified local optima. Priority is provisional.

Lean checks the coincidence criterion, including the odd-cycle three-color case and the strict-inclusion families.

## Majorization and the Wiener index of graph colorings

[PDF](wiener-coloring-majorization.pdf) · [Verification](wiener-coloring-majorization-verification.zip) · [Audit](wiener-coloring-majorization-audit.txt)

The earlier paper gives strict majorization on paths and an even-cycle counterexample. This paper adds results for complete bipartite graphs, cycles and hypercubes. Priority is provisional for the stated extensions.

Lean checks the stated family results. The source computations are included for finite cross-checks.

## Sizes and polygon decompositions of balanced sets

[PDF](balanced-rhythms-2pq.pdf) · [Verification](balanced-rhythms-2pq-verification.zip) · [Audit](balanced-rhythms-2pq-audit.txt)

Earlier work gives the representation, the smaller-prime-three distribution, and six decompositions. The full distribution refinement and integral description of the decomposition space are provisional contributions.

Lean checks the stated distribution and integer-kernel results. The bundled script compares the source’s tables and verifies concrete decompositions.
