import AvgPrec.CertGlue
import AvgPrec.Cert3Data

/-!
# The upper bound from the degree-3 certificate

The five polynomial inequalities are checked by the Lean kernel (`decide +kernel`, no `native_decide`).
-/

namespace AvgPrec
open AvgPrec.Cert3

set_option maxRecDepth 100000 in
theorem c3HA : checkPoly degHA treeHA (polyH den Utab chartA) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3HB : checkPoly degHB treeHB (polyH den Utab chartB) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3DA : checkPoly degDA treeDA (polyD Utab chartA) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3DB : checkPoly degDB treeDB (polyD Utab chartB) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3T : checkPoly degT treeT (polyT den bn bd Utab) = true := by decide +kernel

/-- `J r ≤ 0.39302` for every curve whose `v` is a nondecreasing step function with finitely many steps. -/
theorem J_le_step {r : ℝ → ℝ} (hr : InVstep r) : J r ≤ 19651 / 50000 := by
  have c := cert_of_checks den bn bd Utab (by decide) (by decide) _ _ _ _ _ _ _ _ _ _
    c3HA c3HB c3DA c3DB c3T
  have h := J_le_of_cert c hr
  have e : ((bn : ℤ) : ℝ) / ((bd : ℤ) : ℝ) = 19651 / 50000 := by norm_num [bn, bd]
  rwa [e] at h

/-- the bound asked for in Conjecture 3.4 of Jiang (arXiv:2612.21154), for step curves -/
theorem J_lt_two_fifths_step {r : ℝ → ℝ} (hr : InVstep r) : J r < 0.40 :=
  lt_of_le_of_lt (J_le_step hr) (by norm_num)

end AvgPrec

#print axioms AvgPrec.J_le_step
#print axioms AvgPrec.J_lt_two_fifths_step
