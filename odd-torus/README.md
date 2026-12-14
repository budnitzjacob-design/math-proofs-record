Source revision https://github.com/budnitzjacob-design/portfolio/commit/aa9919a137c7fda3141abee699adb2f6a1921e35

A density bound for peaceable queens on odd tori

Lean 4.36.0 checks PeaceableQueens.odd_torus_density for every odd side and every peaceable placement, including the six-square count and the variance inequality.

Extract into a clean directory with elan installed. Run
lake build && lake env lean Audit.lean
Compare with audit.txt. To typeset run tectonic odd-torus.tex.
