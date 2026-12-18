# Computational supplement

**Sharp bounds for the asymptotic variance of average precision**  
Michael Bushko · 18 December 2026

This supplement distinguishes the argument used for the sharp bound from the calculations that first suggested it. See README.md for commands. Paths below are relative to the directory containing this file. The statement about sampling variance uses [Jiang, version 1](https://arxiv.org/abs/2612.21154v1) and the identification proved in Lemma 4 of the manuscript.

## What the numerical proof needs

* **An admissible example.** The 36-step witness has J above 0.38735. This justifies the cutoff used at the start of Section 5 without presupposing the answer. The 401- and 4,001-step examples give stronger lower bounds. The sharp lower endpoint follows via the separate existence and exclusion argument.
* **Exclusion of case B.** The original proof of Lemma 11 reports 400,000 subintervals. Section 7.1 gives an independent bisection calculation on the same middle range. Its 50,145 tested boxes include parents. The distinction explains the different counts. The two tails are bounded analytically. For the logarithm, the argument of the reduced arctanh series has magnitude at most 1/3. The integer scale is 10³⁶.
* **The initial segment.** Treat each fitted coefficient as its exact stored binary rational. Polynomial defects, derivative terms and matrix entries are bounded on 16 rectangles per fit, using local Chebyshev coefficients. The error tests apply to the whole past of a possible trajectory. The printed bounds round upwards. The search uses the tighter certified rational radii in proof0.json through proof2.json. The fits need no statistical interpretation.
* **Exhaustion.** Start with the four coordinates of Section 7.6. Transfer only after proving applicability of the broad approximation or subdivide until exclusion or transfer. A new search covers the broad rectangle. The two narrower passes recheck applicability. Closed boxes meet along their boundaries. The interval derivative tests include the two independent error coordinates. Division by a possible zero cannot justify discarding a box.
* **Objective.** The four passes tested 2,288, 7,030, 936 and 1,468 boxes. They transferred or retained 109, 387, 22 and 36 respectively. In the final file the order is c, d, y, Θ, ρ, with y named z in the code. The Θ coordinate encloses the separate box evaluations. The proof reports a further evaluation over their entire coordinatewise hull with errors. In verification/hull-result.json the lower and upper integers are 387420806023705796155201188 and 387420806091661510442357585 at scale 10²⁷. Thus the whole enclosure lies inside Theorem 1. A feasible box by itself cannot certify existence.
* **Score dependence.** The exact checks for the two polynomial maps and the endpoint objective are separate from the global search. The table uses the sharp result in bins 48 through 61 inclusive, numbering from zero. Its 20 printed entries round up from groups of five. The degree-six certificate also provides an independent way of proving the conjectured upper bound, conditional on the same statistical reduction.

## How the earlier search differed

The original exploratory procedure split a five-dimensional region in ρ, δ, τ and the two running moments. It reported 149,678,910 boxes, each excluded or transferred to a region where the first approximation applied. With three coordinates c, y, τ, the first fit left c in [0.0204, 0.0442], y in [0.7288, 0.7978] and τ in [1.401, 1.604]. Two refinements reported widths below 5 × 10⁻⁸ in c and y and 2 × 10⁻⁷ in τ, with Θ between 0.387420806022 and 0.387420806093.

That exploratory search widened library logarithms and exponentials by a relative 1.2 × 10⁻¹⁵. Tests against 40-digit arithmetic reported a maximum discrepancy of 2.1 × 10⁻¹⁶. The polynomial calculations used 60 digits and 2% padding. Those observations give no uniform rounding proof. The historical figures are recorded for comparison and are not a dependency of the revised verifier. Its change of variables eliminates δ, and integer enclosures and exact polynomial tests replace those error assumptions. It shares the variational argument and fitted inputs with the earlier work.

## Scope of the formal check

The original 12 Lean modules and one additional supremum theorem were built against existing dependencies. Lean and Mathlib were both at version 4.36.0. The reported axioms for the supremum theorem were propext, Classical.choice and Quot.sound. See lean/03-lean.md, lean/lean-logs/manifest.json and lean/lean-logs/LeanCheck.log. The bound verified in Lean is 0.3874 < sup J ≤ 0.39302. The translation to a distribution supremum, the asymptotic law, the sharp interval, the score table and the finite-count proof require separate reasoning.

## Statistical checks

The independent quadrature in verification/check_J.py evaluates both forms using running averages and tail integrals. At the finer resolution the two values agree to within 3 × 10⁻¹² for each of three examples. The J values are approximately 0.192000, 0.306548 and 0.308770. The sample simulations in the same log serve only as a scale check.

For Section 9, verification/examples.py intersects each of the 100 closed bins with the interval defined by its own bound. It also checks the simulation minima against the supplied logs. The two rows in Table 4 are separate minima. They need not occur on the same curve. A direct test of the true value precedes taking the interval hull in Section 10.1. In Section 10.2 the score-specific calculation takes a grid approximation to the hull. The latter tests a hybrid rule that switches at the observed positive count, even when a setting is named by its expected count.

The numerical constants in Appendix A can be checked with verification/check_finite.py. The upper endpoints for the sharper variance coefficients are 1.0520070 at 100 positives and 1.0298044 at 8,500 positives. They apply to the conditional experiment described in Section 11.

