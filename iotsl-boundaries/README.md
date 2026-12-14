# Local windows for deleting tiers

Run sh replay.sh in the extracted directory with elan and Python 3 available. The script builds the Lean 4.36.0 modules, checks the printed types and axiom logs and repeats the finite-state comparison. No mathlib or native_decide. Run tectonic edition/iotsl-boundaries.tex to typeset the reading edition.

## Claim map

Theorem 1 is IOTSLWitnessGM.sharp_GM in Sharp.lean. The statement uses the explicit projection, not merely the existential L_GM_in_IOTSL. piIOSL3 sees one neighbor on each side and six prior retained letters when j = 7. A Boolean rule on these finite contexts is the set of its true rows under Graf and Mayer's Definitions 3 and 4. allowed_GM lists the 39 padded seven-letter factors. tierA_in_SL7, tierB_in_SL7 and inSL7_GM_imp_tierA_or_tierB check the tier grammar in both directions. L_GM_imp_pi and pi_imp_L_GM connect the projection to the literal concatenation of nonempty blocks. marker_lower_bound covers every map fixing the three displayed strings. The finite factor containment for widths below seven is checked in the kernel. There is no global lower bound here for projections that change one of those words.

Theorem 2 uses IOTSLBoundaries.L_ab_is_OTSL33, L_ab_on_repeat (n at least two) and otsl33_binary_not_star_free. The first two small cases follow by reading the rule. star_free_aperiodic checks stabilization under arbitrary left and right contexts.

The earlier projection comparison is a written argument with an independent Python check. old.py implements the December 5 keep rule from Theorem 1 at https://jacobbudnitz.com/mathematics/alternating-tier and a reference automaton for the printed language. compare.py swaps the marker roles in the allowed factors. The product explores every reachable pair of reference and streaming states over all five letters. Two pending letters allow the earlier lookahead. The state also keeps one previous input letter and the last six tier letters, or records permanent failure. It flushes pending input and right padding at every state. Width six fails on adcdedb. At width seven the search closes after 627 pairs. The 297 pairs at width six are only the count seen before failure. This auxiliary comparison and the interpretation of the published definitions are outside Lean.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/aa9919a137c7fda3141abee699adb2f6a1921e35

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
