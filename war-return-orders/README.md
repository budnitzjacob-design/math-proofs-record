# Return orders and cycles in War

From this directory with elan installed, run

    lake build
    lake env lean Types.lean
    lake env lean Audit.lean

Compare with types.txt and AXIOM_AUDIT.txt. Lean 4.36.0, no external packages. Run tectonic edition/war-return-orders.tex to typeset. The PDF is the reading edition. The earlier conjecture labels in code are identifiers, not priority claims.

All names below are in WarCycleDivisibility.

* Reachability uses cycle_reachable_from_ordinary_deal and cycleLF_reachable_from_ordinary_deal, allowing seat exchange.
* Theorem 1 uses vscaled_nonspivey_from_ordinary_deal and okwor_conjecture2_disproved_all_valuations. Theorem 2 uses loserFirst_nonspivey_family_from_ordinary_deal. The checked conclusions give existence of a positive return with the stated divisor and exclude every equal-run word with arbitrary phase. The reading edition explains the permutations. The displayed words and slot descriptions are written arguments, not additional minimality claims. For block calculations see vRespectsRank_iterStep_P and lfRespectsRank_iterStepLF_P. The ten-card example uses loserFirst_n10_concrete, including minimality.
* Theorem 3 uses loserFirst_odd_pile_always_wins, loserFirst_odd_cycle_divisible and loserFirst_even_cardN_clock with the constant odd-turn length and maximum in queue two.
* Theorem 4 uses fixedOrder_odd_no_alternating_cycle and fixedOrder_even_exact_period_family. Alternation for the even family follows in the text from the two-turn rotation (see twoStepFO_cycFOAt). The exported even theorem checks the deal, entry and least period.
* Theorem 5 uses every_player_wins_in_cycle, kplayer_universal_triangular_lower_bound, kplayer_triangular_equality_singleton_wins and kplayer_loserFirst_sharp_period_k. The equality declaration checks the winning seat has length one. Uniqueness and restarting at arbitrary phases are written deductions. Lean uses zero-based cards and one explicit assignment of the low and high cards. The arbitrary ordering within each group is justified in the text.

Earlier results and overlap are identified in the paper. No priority claim for a first disproof or for the triangular survival bound.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/20cd66b0c16199f995d7e5772c8f95bbdfd46cce

Check shasum -a 256 -c SHA256SUMS and extract the verification ZIP before running the commands above.
