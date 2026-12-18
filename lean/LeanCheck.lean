import AvgPrec.Density
import AvgPrec.Audit
open AvgPrec
#check AvgPrec.J_le
#check AvgPrec.exists_J_gt
#check AvgPrec.main_bounds
#print axioms AvgPrec.J_le
#print axioms AvgPrec.exists_J_gt
#print axioms AvgPrec.main_bounds
#print axioms AvgPrec.mutation_bound_rejected
#print axioms AvgPrec.mutation_table_rejected

def curveValues : Set ℝ := {x | ∃ r : ℝ → ℝ, InV r ∧ J r = x}

theorem audited_sup :
    (0.3874 : ℝ) < sSup curveValues ∧ sSup curveValues ≤ (0.39302 : ℝ) ∧
    (0.39302 : ℝ) < 0.40 := by
  obtain ⟨r, hr, h⟩ := AvgPrec.exists_J_gt
  have mem : J r ∈ curveValues := ⟨r, hr, rfl⟩
  have ub : ∀ x ∈ curveValues, x ≤ (0.39302 : ℝ) := by
    rintro _ ⟨f, hf, rfl⟩
    exact le_trans (AvgPrec.J_le hf) (by norm_num)
  exact ⟨lt_of_lt_of_le h (le_csSup ⟨_, ub⟩ mem), csSup_le ⟨_, mem⟩ ub, by norm_num⟩

#print axioms audited_sup
