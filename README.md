# Sharp bounds for the asymptotic variance of average precision
Michael Bushko · 18 December 2026 · ORCID [0009-0000-9485-3239](https://orcid.org/0009-0000-9485-3239)

Version 1.0 · [Zenodo DOI](https://doi.org/10.5281/zenodo.25387895) · [GitHub](https://github.com/tonal-architect/average-precision)

How many positives does a test set need? For independent observations with continuous scores, the sharp worst-case bound gives **596 expected positives** for a nominal 95% margin of five percentage points under a normal approximation. Finite samples require separate analysis.

Read [the preprint](paper.pdf) and [the computational supplement](supplement.md). The paper relies on [Jiang’s preprint, version 1](https://arxiv.org/abs/2612.21154v1). Two results have distinct verification requirements.

- **Computer-assisted proof.** Section 7 encloses the supremum between 0.387420806022 and 0.387420806093. The Python checks implement the numerical steps. The mathematical reductions are in the paper.
- **Lean 4 verification.** Section 8.2 proves 0.3874 < sup J ≤ 0.39302 < 0.40 for the curve problem. Jiang’s variance formula and the identification with the distribution supremum are outside this formal proof.

The archive contains these same files under `average-precision/`. For an integrity check, run `sha256sum -c SHA256SUMS.txt` in that directory on Linux or `shasum -a 256 -c SHA256SUMS.txt` on macOS. The list covers all distributed files except itself. Check before recompiling or regenerating logs.

## Build the paper

Run `tectonic paper.tex` from the repository root, or use a LaTeX installation with amsart, geometry, amsmath, amssymb, amsthm, booktabs, graphicx, url and hyperref. The two figures, sim.tex and table_score.tex are included. The compiled PDF is included.

## Verify the numerical results

Use Python 3.12 with NumPy (tested with 2.5.3). Run from the directory containing this README with assertions enabled. Do not use Python -O or PYTHONOPTIMIZE.

    python verification/check_all.py

The clean verification copies just the code and its inputs into a temporary directory. It does not reuse saved search outputs or require a numerical optimizer. It compares the results to the saved files at the end. A successful run ends with “PASS: fresh numerical reproduction matched the stored outputs”. The recorded run is verification/reproduction.log. Scientific notation in console summaries is for display. The inequalities are checked before formatting.

| File in verification | What to check |
|---|---|
| polynomial.py | Three fitted arrays, interpreted as exact binary rationals. Rational Chebyshev bounds verify the error conditions in Table 1. The radii are supplied as fractions and checked independently of how they were selected. |
| scalar.py | The competing family of Lemma 11 and explicit step curves, using integer intervals in units of 10⁻³⁶. See witness36.json, witness401.json and witness.json. |
| integer_search.py | Four passes of the reduction and interval search. The only exponentials use polynomial enclosures. Stage output exact0–3.json uses scale 10²⁷. |
| parameters.py | Reconstructs the six displayed curve parameters and checks the width in log time. |
| hull.py | Evaluates the objective once over the full final parameter box with both error intervals. See hull-result.json. |
| scores.py | Checks the 19 score certificates and the separate degree-six bound in exact arithmetic. Verifies the 100 fine bins and the 20 printed entries. |

The order of the final search hull is c, d, y, Θ, ρ. The code calls y “z”. The Θ entry in exact3.json is the hull of enclosures for the 36 retained boxes. The slightly wider one-pass enclosure in hull-result.json is the one used in the paper. Integer endpoints are divided by the recorded scale. An independent reviewer can also run the six scripts in the order above in a scratch copy of verification. Direct runs of integer_search.py write restart journals under checkpoints. The single-command check deliberately starts from scratch.

The archived 149,678,910-box count describes the earlier method. It is not the expected output of this verifier. The proof can be checked without running that exploratory search or refitting any coefficients. This package contains the verification path, not the full research history.

## Other checks

    python verification/examples.py
    python verification/check_finite.py
    python verification/check_J.py

The examples script reproduces the targets, the interval example in Section 9 and the simulation summaries from the logs. It checks the recorded percentages without regenerating the samples.

The finite-sample script is separate from check_all.py. It uses Python integers and fractions for the variance constants. Divide columns two and three in check_finite.log by 10⁷ for outward lower and upper endpoints on the sharper constant. The remaining columns are illustrations of bias limit, Chebyshev offset and their sum. The last line is the five-positive deletion example. The conditional target matters.

The check_J script compares two quadratures with simulated rank statistics under three distributions. It uses NumPy. For each distribution the first two rows give resolution, prevalence, AP, the two integrals and the implied variance on the total-sample scale. The remaining rows give sample size, replications, mean, n times variance, n times prevalence times variance, and a Monte Carlo standard error for the latter. These simulations do not certify an inequality.

## Lean

See lean/03-lean.md, lean/LeanCheck.lean and lean/lean-logs/LeanCheck.log. The 12 original source files are included unchanged. The additional wrapper states the bounds directly on the supremum of J. Lean 4.36.0, a matching built Mathlib v4.36.0 project and its sibling dependencies, Python and Git are needed to repeat the build. The libraries and compiled project objects are not included. From the lean folder run

    python -X utf8 rebuild.py PATH_TO_PACKAGES NEW_EMPTY_DIRECTORY

The first path contains mathlib, aesop, batteries and the other dependency directories. A successful run saves a new manifest and logs. Use a scratch copy to preserve the supplied files. The formalisation does not include the statistical reduction, the high-precision enclosure, the score-dependent bounds or the finite-sample results.

## Empirical results

Run scripts from their own directories. In extra, `python cover3.py` uses small.py and proved_by_score.json. The reference values use numerical integration. The recorded outputs in cover3.log are the basis of Section 10.1. The score-specific test checks the reference point before taking an interval hull.

In realdata, `python real1.py` uses NumPy and scikit-learn. Its log includes additional digits experiments outside the two datasets discussed in Section 10.2. For `python real2.py 1500`, place the credit card fraud data (OpenML 1597, creditcard.arff) in a data subdirectory of realdata. The script creates a local array cache. The raw transactions are not distributed. The manuscript reports the supplied logs. The models and datasets are not needed for the mathematical verification. Training results may depend on library versions.

## Authorship and disclosure

I chose Jiang’s open question as part of my investigation into whether AI-assisted searches for mathematical patterns can help make progress on unsolved problems. Here I was interested in which rankings make average precision hardest to estimate.

Under my direction, Claude (Anthropic, principally Claude Fable 5.2) wrote the original proofs, software and manuscript. Further Claude sessions checked the arguments. OpenAI Codex (GPT-6) checked the variance formula, examined the proofs, implemented independent numerical checks, added the Lean statement about the supremum, rebuilt the Lean project and revised the paper. The author has read the paper but has not checked the proofs in detail, and it has not yet been reviewed by an outside mathematician. I take full responsibility for the content of this work.

## Citation and licensing

Michael Bushko (2026). *Sharp bounds for the asymptotic variance of average precision*. Version 1.0. Zenodo. [10.5281/zenodo.25387895](https://doi.org/10.5281/zenodo.25387895).

- [MIT](LICENSE) covers the Python and Lean sources.
- [CC BY 4.0](LICENSE-CC-BY-4.0.txt) covers the paper, LaTeX, figures, documentation and original research outputs.
- External data and dependencies retain their own terms. Neither dataset nor Jiang’s paper is redistributed.
