# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/a71355757d69a97739d816193be6c07a5022f936). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 a C++17 compiler and uv with Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Four Radii and Spanning Trees in Graph Burning

[PDF](four-radii.pdf) · [Verification](four-radii-verification.zip) · [Audit](four-radii-audit.txt)

Likely priority for the sharp four-radius bound and its all-orders applications to triangle-free graphs of minimum degree at least three and cubic diamond-free graphs. The proof combines earlier extraction and leaf bounds with four finite enumerations. The cutoff 1297 for the wider class is sufficient. Optimality is open here.

Four.terminal and Four.five check numerical cases. Four.capacity checks the induction assuming the geometric inputs. Four.thirds, Four.diamond and Four.trees verify application inequalities. The tree geometry and graph reductions are in prose. Separate C++ and Python enumerations check covers at orders 14, 16, 17 and 18.
