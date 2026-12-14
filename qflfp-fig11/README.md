# Keeping the first two occurrences

Run sh replay.sh in this directory with elan installed. It uses the pinned Lean 4.36.0 core, compiles QFLFPFig11.lean, and compares ten declaration types and their axiom dependencies with types.txt and AXIOM_AUDIT.txt. To typeset the article, run tectonic edition/qflfp-fig11.tex.

## Claim map

All declarations belong to QFLFPFig11.

* f_Fig11_is_OSL3 proves equal current outputs give equal residuals for each continuation. The article explains why suffix equality and longest common prefixes reduce to this statement for this function.
* QFWithA contains predecessor-indexed tests of one label or recursive predicate, truth constants and Boolean operations. PositiveInA checks polarity. lfpIter_iff_lfpTK identifies iteration from below with the intersection of pre-fixed points for positive bodies.
* Theorem 1 uses phi_hat_positive, lfp_phi_hat_iff, outB_Fig11_iff and T_Fig11_correct. The formula in phi_hat expands the two abbreviations in the article. evalTransduction scans both boundary positions as well as letters. phi_seenB_positive, lfp_seenB_iff and phi_secondB_correct handle the separate two-atom selector on all letters.
* Theorem 2 uses no_bare_second. It rules out even agreement on letter positions, leaving endpoint values unconstrained. Its iterative statement applies to all QFWithA bodies. The least fixed point interpretation requires positivity as in the article. It does not rule out using a label test or Boolean operations outside the fixed point.
* The reading of Chandlee and Jardine (2019), Definitions 2–4, equation (11) and Figure 11, is a written comparison. QFLFPFormula explicitly permits outer Boolean operations. Neither the paper nor the formalization proves or disproves Conjecture 1.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/aa9919a137c7fda3141abee699adb2f6a1921e35

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
