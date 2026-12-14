Source revision https://github.com/budnitzjacob-design/portfolio/commit/a8261dcdcc1ebdad22c7a0cdf183d80735e24d09

A density bound for peaceable queens on odd tori

Lean 4.36.0 checks PeaceableQueens.odd_torus_density for every odd side and every peaceable placement, including the six-square count and the variance inequality.

Extract into a clean directory with elan installed. Run
lake build && lake env lean Audit.lean
Compare with audit.txt. To typeset run tectonic odd-torus.tex.
