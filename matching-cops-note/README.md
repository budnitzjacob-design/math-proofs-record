# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/5090c89e0389ec9888998a075365ccc7ffd3c4d2). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Guarding an edge in mK₂-free graphs

[PDF](matching-cops.pdf) · [Verification](matching-cops-verification.zip) · [Audit](matching-cops-audit.txt)

Turcotte gave both the 2m − 2 bound and the edge strategy in Corollary 4.7 and the preceding paragraph. This exposition explains how the mobile cops reach their starting positions. It does not settle the exact maximum asked for by Sivaraman and Testa.

MK.enlarge and MK.reduceEdge check the induced matching reduction. MK.bound checks the induction assuming the two-cop theorem, the edgeless case and the guard strategy. Game play is justified in prose. Python separately tests 772 connected labeled graphs through order five and the Petersen graph.
