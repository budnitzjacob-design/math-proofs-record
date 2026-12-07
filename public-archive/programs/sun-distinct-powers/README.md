# Sun distinct-powers search

[Download the standalone program](https://raw.githubusercontent.com/budnitzjacob-design/math-proofs-record/main/public-archive/programs/sun-distinct-powers/sun-distinct-powers-program.zip) or browse the Python and C++ sources in this directory.

The program searches for seven distinct residues in a cyclic group for which every ordering has a collision among the multiples with coefficients 1 through 7. The released run found no counterexample at the 18 admissible orders from 61 through 139. The two JSON files preserve the main run and independent audit. The [manuscript](../../manuscripts/distinct-powers.pdf) proves a separate theorem under a stronger element-order hypothesis.

## Run locally

With Python 3.10 or later and a C++17 compiler installed, unzip the download and run from the extracted directory:

```sh
python3 run.py --controls --start 61 --stop 139 --seconds 45 --per-modulus 8
python3 audit.py sun-powers-checkpoint.json --square-blocks
```

The search uses a single worker. It saves each completed modulus in the checkpoint. Repeat the first command to resume, or pass `--checkpoint PATH` to start a different run. Give `verify.py` a modulus followed by seven residues to check a proposed witness independently. The program runs offline using the Python standard library and the installed compiler.

The search uses multiplication by a unit to normalize sets containing a unit and enumerates sets without a unit separately. It prunes via a bound on the number of colliding pairs and checks the remaining assignments directly. The audit uses a weighted-degree bound and checks order 121 by separating units and nonunits.
