# Double Roman domination on narrow cylinders

Lean 4.36.0 checks the exact minimum for widths 3, 4 and 5, the lift to multiples of four and the width-six upper bound. Python checks the width-six lower certificate for every length via 122,655 inequalities and tests the constructions through length 60.

Run sh replay.sh with Python 3.10 or later and Lean 4.36.0 via elan. Keep assertions enabled. See types.txt and audit.txt for the Lean scope.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/7f99d0fe6723c3296524da7b52e4587b888115d6

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
