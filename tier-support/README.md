# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/7032360bd03c4fb9e7ceef662d043d31c5230e91). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Support languages of probabilistic tier grammars

[PDF](tier-support.pdf) · [Verification](tier-support-verification.zip) · [Audit](tier-support-audit.txt)

Mayer proposed keeping every letter with positive projection probability when the forbidden patterns use only mandatory letters. We prove that rule and give additional sufficient conditions. The three-letter obstruction at every width is already in Mayer’s Tables 17 and 18 and the accompanying argument. No priority claimed.

Lean checks factor persistence, the equivalences and the all-width obstruction in a three-state projection model. The probability interpretation and fixed-alphabet counting argument are written proofs.
