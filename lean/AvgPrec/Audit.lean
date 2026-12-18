import AvgPrec.Cert3

/-! Audit: axioms of the final theorems, and a planted error. -/

#print axioms AvgPrec.J_le_step
#print axioms AvgPrec.J_lt_two_fifths_step
#print axioms AvgPrec.checkPoly_sound
#print axioms AvgPrec.J_le_of_cert

namespace AvgPrec
open AvgPrec.Cert3

/-- Planted error: with the false bound 19/50 = 0.38 in place of 19651/50000 the checker says no. -/
theorem mutation_bound_rejected : checkPoly degT treeT (polyT den 19 50 Utab) = false := by
  decide +kernel

/-- Planted error: with one coefficient of `U` changed (115 to 0) condition (10) is rejected. -/
theorem mutation_table_rejected :
    checkPoly degHA treeHA (polyH den ([[0, -28964, 208] :: Utab.head!.tail] ++ Utab.tail) chartA) = false := by
  decide +kernel

end AvgPrec
