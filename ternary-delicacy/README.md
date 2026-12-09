# Hamming isolation in ternary square-free words

This reading edition concerns finite ternary factors and fixed radii. The full ternary branch of Przybocki's Question 21 remains open. The publication assessment is provisional for prior existence, quantitative extrema and the repair theorem.

## Reproduce the results

From this directory, with Python 3, C++17 (Clang or GCC with unsigned 128-bit integers), elan and Tectonic available:

```sh
python3 hall.py
python3 power.py
c++ -O2 -std=c++17 minimum.cpp -o minimum
./minimum 54
lake exe cache get Mathlib/Tactic.lean
lake env lean FourDelicate.lean
lake env lean HallRepair.lean
lake env lean PowerGap.lean
tectonic ternary-delicacy.tex
```

Theorem 1. FourDelicate.exact_hall_witness and FourDelicate.exact_five_statement prove square-freeness and the stated isolation for the two exact finite words. hallFactor_length and seedFive_length check the lengths. The finite witness evaluations use native_decide. The included audit transcripts identify its trusted native-evaluation dependencies. The Hall fixed-point membership follows by prolongability. The upper bound uses HallRepair.exclude_squares, the written factor-closure argument, and hall.py with hall.json. Its expected counts are 112 contexts, 40 markers and cost histogram 30,32,24,16,10. The C++ program separately proves the lower length bound by complete traversal, with 13,995,260 normalized sources at lengths 2 through 54 and an empty witness field. Length one is handled directly.

Theorem 2. PowerGap.square_ends_within_horizon proves the implication from the period constraints on the original word to the bound on the end of a new square. Its period inequalities follow from the critical exponent hypothesis as in the written proof. power.py and power.json check 1,011 patches and exhaustive coverage of 29,729 normalized length-40 words. The two finite enumerations and the Hall context table are outside Lean. Release uses the pinned toolchain and mathlib manifest distributed here. SHA256SUMS covers the distributed inputs and transcripts.
