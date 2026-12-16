# Verification packages, December 16, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/8f57effb64e483e6e0b500d087f564ef3d4ef6cf). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Two forbidden patterns in bounded confidence dynamics

[PDF](cluster-patterns.pdf) · [Verification](cluster-patterns-verification.zip) · [Audit](cluster-patterns-audit.txt)

Kurz found three singleton clusters in a row. Here 258 agents produce four in a row, and 559 produce three flanked by two pairs on each side. Both patterns survive small independent changes to every starting opinion. No smaller-size record or first-publication claim is made.

Lean checks weighted updates, expansion sums, connectivity, absence of boundary ties and both frozen patterns. Python checks the exact margins and first freezing time. Robustness is proved in prose.
