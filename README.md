# Pointwise spanning coresets for Euclidean flats

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007) · [Zenodo DOI 10.5281/zenodo.25372416](https://doi.org/10.5281/zenodo.25372416) · [GitHub](https://github.com/KoksalBerkay/pointwise-spanning-coresets)

For a finite set of points and a reference affine $q$-flat, the paper constructs
a flat of dimension at most $q$ contained in the affine span of at most
$q + 1 + \lceil (q+1)/\varepsilon \rceil$ input points. Every input point is at
most $1+\varepsilon$ times as far from the new flat as from the reference flat,
simultaneously for every nonnegative weighting and every $\ell_\rho$ objective
($1 \le \rho \le \infty$). A matching lower bound shows that the worst-case
support size is $\Theta((q+1)/\varepsilon)$ (and $\Theta(q/\varepsilon)$ in the
linear version). This is a spanning coreset, not a weighted sample that
estimates the cost of every candidate flat.

## Read and reproduce

- **Paper:** [paper/Denktas - Pointwise spanning coresets for Euclidean flats.pdf](paper/Denktas%20-%20Pointwise%20spanning%20coresets%20for%20Euclidean%20flats.pdf);
  editable AMS-LaTeX manuscript and bibliography in [paper/paper.tex](paper/paper.tex)
  and [paper/references.bib](paper/references.bib).
- **Lean 4:** [lean/SpanningCoreset.lean](lean/SpanningCoreset.lean) (Lean 4.36.0,
  `Init` only; axiom audit recorded in [AXIOMS.txt](AXIOMS.txt)). This verifies
  the algebraic proof core, not the entire real Euclidean theorem:
  `vectorResidualIncrement` verifies the per-coordinate exchange sum,
  `finiteExchangeCertificate` verifies the leverage cancellation for arbitrary
  finite exchange lists, and `normalizedSquaredBound` verifies the final scalar
  comparison under explicit ordered-ring laws. Matrix/affine interpretations,
  the lower bound, and the corollaries are mathematical proofs in the paper.
  All nine transitive axiom audits report only `propext`; there are no `sorry`s.
- **Independent arithmetic checks:** [tests/check_exchange.py](tests/check_exchange.py),
  using Python's exact rational arithmetic across 160 independent designs and
  808 exact exchanges (including 12 singular replacements). This is a test
  program, not a formal proof.

With Lean 4.36.0 on `PATH` (or set `LEAN=/path/to/lean`) and Python 3:

    ./check.sh

To rebuild the PDF from `paper/` with TeX Live (AMS, Latin Modern, `geometry`,
`microtype`, `hyperref`) or Tectonic:

    cd paper && pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex

## Where the problem comes from

- [Kerber and Raghvendra (2015), §3](https://arxiv.org/pdf/1407.2063v2#page=9):
  affine spanning coresets for projective clustering.
- [Woodruff and Yasuda (2025), §1.6](https://arxiv.org/html/2407.03262v3#S1.SS6):
  separate representative-subspace questions. Their accuracy parameter is
  stated for the powered loss, rather than its root.
- [Lin, Mirrokni and Woodruff (2026)](https://arxiv.org/abs/2608.26047):
  related strong coresets; the guarantee is different.
