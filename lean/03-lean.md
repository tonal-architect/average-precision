# Lean verification of the curve bounds

Lean 4.36.0, compiler commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Mathlib tag v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

The build starts in an empty project output directory and uses the prebuilt Mathlib dependencies read-only. The archive supplies the sources, checksums, logs and rebuild script. It omits external libraries and machine-specific compiled objects.

The Lean sources retain their original comments for reproducibility. References to Section 2 and equation (2.1) in the opening comment of `AvgPrec/Defs.lean` refer to an earlier draft. See Section 4 of the accompanying version for the definition of the functional J.

All 12 original modules compiled with exit code 0. There were ten nonfatal warnings about unused declarations and deprecated names. The additional LeanCheck.lean module also passed. See lean-logs/manifest.json and lean-logs/LeanCheck.log. The project sources contain no proof placeholders or native_decide steps. The five positive certificate checks in Cert3.lean use decide +kernel. Both deliberate mutations in Audit.lean were proved to return false, one with bound 19/50 and one with changed table data.

InV uses a monotone extended nonnegative v on the open unit interval with precision t/(t+v) and zero for infinite v. Rbar, Wbar and J have the stated integrals, factors and signs. Endpoint values are immaterial. The original theorem J_le bounds J above for every such curve. The original exists_J_gt gives one admissible curve with J above 0.3874. Density.lean imports the lower example and extends the step result to the full class.

The wrapper theorem audited_sup defines the set of real J-values, proves it is nonempty using the witness and bounded above by 0.39302 using J_le, and applies the least-upper-bound rules. Lean accepted the literal conclusion

    0.3874 < sSup curveValues ∧ sSup curveValues ≤ 0.39302 ∧ 0.39302 < 0.40.

The reported axioms for J_le, exists_J_gt, main_bounds, both mutation results and audited_sup are exactly propext, Classical.choice and Quot.sound. There is no sorryAx dependency.

**Scope.** Given Jiang's variance formula and the identification of the distribution supremum with the curve supremum, this verifies the bounds needed for Jiang's Conjecture 3.4. The wrapper does not formalize either statistical step. The sharp enclosure, variational analysis, other polynomial certificates and finite-sample bounds are outside this Lean verification.

**Reproduction.** With Lean v4.36.0 and the matching built Mathlib project, run the following inside this folder, supplying the directory containing mathlib and its sibling packages and a new empty output path.

    python -X utf8 rebuild.py PATH_TO_PACKAGES NEW_OUTPUT_DIRECTORY

For an interrupted build use the same output directory with unchanged dependencies. The script checks source and object hashes before skipping completed modules. Use a different empty directory for an independent clean build. The script requires Git for the Mathlib commit record.
