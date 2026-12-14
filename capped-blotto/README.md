Source revision https://github.com/budnitzjacob-design/portfolio/commit/f433c6d472309b424ea329c5e8973d2152df1890

The value of Colonel Blotto with capped marginal distributions

Partial Lean proof with Lean 4.36.0 and mathlib v4.36.0. Capped.parameters and Capped.support check the scalar budget and probability conditions. Capped.security sums assumed payoff bounds. Capped.cap_gain checks the strict arithmetic gain. The coupling uses Perchet et al., Proposition 4. The marginal laws, perturbation, value argument, root and three-field corollary have written proofs.

Extract into a clean directory with elan installed. Run
lake exe cache get
lake env lean Capped.lean
Compare with audit.txt. To typeset run tectonic capped-blotto.tex.
