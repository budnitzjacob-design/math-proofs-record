# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/f34f8a585ed5119c7788b67bc72fb13f4c5bd1c0). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and uv with Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Three Final Radii in Graph Burning

[PDF](three-radii.pdf) · [Verification](three-radii-verification.zip) · [Audit](three-radii-audit.txt)

The likely new step is the uniform three-radius bound, which gives the quarter criterion for degree-two vertices and an all-orders proof at minimum degree four. Bastide et al. supplied the extraction method. Integer rounding already gives the additive-one bound at minimum degree three. First publication remains uncertain, including the additional estimates in Das et al., whose abstract was available.

Budget.initial proves the count conditional on extraction and the final three-radius lemma. Budget.pairCases, triple, diameterCases and flank check case arithmetic. Budget.quarter, degreeFour, degreeThree and tree check the integer core bounds. Geometric covers, graph reductions and the real square-root comparison are in prose. Python tests are supplementary.
