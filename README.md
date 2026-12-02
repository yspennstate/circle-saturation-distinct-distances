# Circle saturation and a counting obstruction for planar distinct distances

**Author:** Yitzchak Shmalo (Einstein Institute of Mathematics and the Rachel and Selim Benin School of Computer Science and Engineering, The Hebrew University of Jerusalem)

## Summary
This repository contains the LaTeX manuscript, exact JSON certificate, and standalone zero-dependency Python verification script (`verify.py`) on Szemerédi's general-position distinct-distance problem:
1. **Compatible-point classification & sharp circle occupancy:** Exact classification of all points compatible with an extremal even circular set via polynomial rigidity and two squared-distance moments, yielding the sharp nonconcyclic circle-occupancy bound $2s - 1$ (attained by regular $(2s-1)$-gons with center) and settling Szemerédi's conjecture whenever $n - 2$ points (or $n - 3$ for odd $n$) are concyclic.
2. **Basewise isosceles counting barrier:** Exact finite metrics on $n = 4^h$ points over $\mathbb{F}_4^h$ saturating every basewise isosceles bound with only $(n - 1)/3$ distances and strict triangle inequalities.

## Contents
- `main.tex` / `main.pdf` — self-contained manuscript.
- `CERTIFICATE.json` — recomputed exact verification certificate.
- `verify.py` — standalone standard-library exact cyclotomic/rational verifier (`python verify.py`, `rc=0`).
