# A sharp relative-width bound for planks on a triangle

Jacob Budnitz. This reading edition proves a conditional result in Bang’s affine plank problem. For the exact real-valued hypotheses, read Theorem 1. The unrestricted four-plank case remains open. Contributions and AI use appear immediately before the references.

## Replay

With Elan and Python 3 installed, unpack the bundle and run these commands from its root. Lake uses the supplied toolchain and dependency manifest. An initial dependency fetch requires network access.

    lake exe cache get
    python3 audit.py
    python3 -m venv .venv
    .venv/bin/pip install z3-solver==5.5.0.0 cvc5==1.4.2
    .venv/bin/python four_heights.py rebuilt.smt2
    cmp rebuilt.smt2 four-heights.smt2
    .venv/bin/python check_cvc5.py
    .venv/bin/python chain_bound.py

The Lean audit compiles the distributed source with warnings as errors, prints the types of the five declarations, and checks their transitive axioms. The compiler used Lean 4.36.0. The permitted axioms here are propositional extensionality, classical choice and quotient soundness. The archived transcript is lean-audit.txt.

## Claims and evidence

| Manuscript claim | Evidence |
| --- | --- |
| Theorem 1, any finite number of remaining planks in the indicated direction class | PlankSwitch.one_sided in normalized triangle coordinates. The affine map to those coordinates and preservation of relative width are explained in the opening paragraph. |
| Balanced widths with independent placements | PlankSwitch.balanced_widths. The mirror and equal-width case follows on substituting a=b and p=q. |
| Consistent and inverted threshold orders | PlankSwitch.consistent_order and PlankSwitch.ordered_projections, plus the state table and proof in the manuscript. |
| Coverage by four positive quarter-width windows | PlankSwitch.attained and the direct proof in the sharpness section. Reversing the second coordinate and merging the last two windows yields the earlier triple of Lucius, Theorem 6.6. |
| Four horizontal slices for the fixed pair of windows | four_heights.py identifies every positive-length open gap on each line by rational endpoints and midpoint membership. The two finishing windows are closed. One may order their slopes by relabeling. Exact rational linear arithmetic in Z3 and cvc5 rules out combined width below 1/2. |
| Maximum coordinatewise chain credit 41/84 for that fixed pair | chain_bound.py checks an explicit rational chain and excludes a larger sum for each of 64 orders by linear arithmetic. At the example a segment is allowed to use endpoints in the closure of a cell. The shortcut through a convex cell and the reduction to distinct cells are proved in the manuscript. |

The fixed-pair computations use external solvers. The normalized theorem is independent of those computations. Source review found published sharp three-direction coverings, including the merged equality example. Priority for the general sufficient condition remains unresolved. This edition claims no improvement to the general unrestricted bound.

## Typesetting and integrity

Run `tectonic manuscript.tex` to rebuild the reading edition. The vector figure is included. With Matplotlib installed, `python3 figure.py` regenerates the vector and web editions. PDF metadata may vary between builds. Run `shasum -a 256 -c SHA256SUMS` to verify the distributed files.

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/e2363cf5a18344c840c07f46faf004166170a5fe) · [Published paper](https://jacobbudnitz.com/math-proof.html#plank-switch)
