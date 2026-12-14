# The dictionary in one-move Scrabble

Lean 4.36.0 checks the blank-loss bound, candidate count, span recurrence and state bound, acyclicity and the Hamiltonian equivalence on a unit span. Board geometry, greedy attainment and complexity proofs are written. Python compares 470 small instances.

Run sh replay.sh with Python 3.10 or later and Lean 4.36.0 via elan. Keep assertions enabled. See types.txt and audit.txt for the Lean scope.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/7f99d0fe6723c3296524da7b52e4587b888115d6

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
