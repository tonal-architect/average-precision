import AvgPrec.PolySound
import AvgPrec.CertDefs
import AvgPrec.Upper

/-!
# From five kernel-checked polynomial inequalities to a certificate

`cert_of_checks`: if the checker accepts the five polynomials built from a coefficient table,
then the table polynomial `U` (divided by `den`) is a certificate in the sense of `Cert`.
-/

namespace AvgPrec

/-- the real function given by a table and a denominator -/
noncomputable def Uf (den : ℤ) (U : P3) (x w r : ℝ) : ℝ := Ops.ev (aff x w r) U / den

/-- the two charts cover the set `Reg` -/
theorem coverA {x w r : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hw0 : x ^ 2 ≤ w) (hw1 : w ≤ x)
    (hr0 : 0 ≤ r) (hrx : r ≤ x) :
    ∃ l m : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧ w = x ^ 2 + l * (x - x ^ 2) ∧ r = m * x := by
  rcases hx0.eq_or_lt with hx | hx
  · subst hx
    exact ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by nlinarith, by nlinarith⟩
  have hm : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ r = m * x :=
    ⟨r / x, div_nonneg hr0 hx.le, (div_le_one hx).2 hrx, by field_simp⟩
  obtain ⟨m, hm0, hm1, hm⟩ := hm
  rcases hx1.eq_or_lt with hx' | hx'
  · subst hx'
    exact ⟨0, m, le_rfl, zero_le_one, hm0, hm1, by nlinarith, hm⟩
  have hd : 0 < x - x ^ 2 := by nlinarith
  refine ⟨(w - x ^ 2) / (x - x ^ 2), m, div_nonneg (by linarith) hd.le,
    (div_le_one hd).2 (by linarith), hm0, hm1, ?_, hm⟩
  field_simp; ring

theorem coverB {x w r : ℝ} (h : Reg x w r) (hrx : x < r) :
    ∃ l m : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧ w = x ^ 2 + l * (1 - m) * (x - x ^ 2) ∧
      r = x + m * (x - x ^ 2) := by
  obtain ⟨hr0, hx0, hx1, hw0, hw1, hw2⟩ := h
  have hd : 0 < x - x ^ 2 := by linarith
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ r = x + m * (x - x ^ 2) :=
    ⟨(r - x) / (x - x ^ 2), div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith),
      by rw [div_mul_cancel₀ _ hd.ne']; ring⟩
  rcases hm1.eq_or_lt with hm' | hm'
  · subst hm'
    exact ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, by nlinarith, hm⟩
  have hd2 : 0 < (1 - m) * (x - x ^ 2) := mul_pos (by linarith) hd
  refine ⟨(w - x ^ 2) / ((1 - m) * (x - x ^ 2)), m, div_nonneg (by linarith) hd2.le,
    (div_le_one hd2).2 (by nlinarith), hm0, hm1, ?_, hm⟩
  rw [mul_assoc, div_mul_cancel₀ _ hd2.ne']; ring

/-! ### values of the chart polynomials and of the certificate polynomials -/

theorem ev_chartA (x l m : ℝ) :
    Ops.ev (aff x l m) chartA.1 = x ∧ Ops.ev (aff x l m) chartA.2.1 = x ^ 2 + l * (x - x ^ 2) ∧
      Ops.ev (aff x l m) chartA.2.2 = m * x := by
  have hz := aff_z x l m
  refine ⟨ev_vX x l m, ?_, ?_⟩
  · simp only [chartA, sub3, Laws.ev_add, Laws.ev_mul _ hz, Laws.ev_scl, ev_vX, ev_vL]
    push_cast; ring
  · simp only [chartA, Laws.ev_mul _ hz, ev_vX, ev_vM]

theorem ev_chartB (x l m : ℝ) :
    Ops.ev (aff x l m) chartB.1 = x ∧
      Ops.ev (aff x l m) chartB.2.1 = x ^ 2 + l * (1 - m) * (x - x ^ 2) ∧
      Ops.ev (aff x l m) chartB.2.2 = x + m * (x - x ^ 2) := by
  have hz := aff_z x l m
  refine ⟨ev_vX x l m, ?_, ?_⟩
  · simp only [chartB, sub3, Laws.ev_add, Laws.ev_mul _ hz, Laws.ev_scl, ev_vX, ev_vL, ev_vM,
      ev_const3 _ hz]
    push_cast; ring
  · simp only [chartB, sub3, Laws.ev_add, Laws.ev_mul _ hz, Laws.ev_scl, ev_vX, ev_vM]
    push_cast; ring

theorem ev_polyH (E : Env) (hz : ∀ i, E.z i = 1) (den : ℤ) (U : P3) (c : P3 × P3 × P3) :
    Ops.ev E (polyH den U c) =
      Ops.ev (aff (Ops.ev E c.1) (Ops.ev E c.2.1) (Ops.ev E c.2.2)) U
      + Ops.ev (aff (Ops.ev E c.1) (Ops.ev E c.2.1) (Ops.ev E c.2.2)) (Ux U) * (Ops.ev E c.2.2 - Ops.ev E c.1)
      + Ops.ev (aff (Ops.ev E c.1) (Ops.ev E c.2.1) (Ops.ev E c.2.2)) (Uw U) *
          ((Ops.ev E c.2.2) ^ 2 - Ops.ev E c.2.1)
      + Ops.ev (aff (Ops.ev E c.1) (Ops.ev E c.2.1) (Ops.ev E c.2.2)) (Ur U) *
          (Ops.ev E c.2.2 * (1 - Ops.ev E c.2.2))
      - 2 * den * (Ops.ev E c.2.2 * ((2 - Ops.ev E c.2.2) * Ops.ev E c.1 - Ops.ev E c.2.1)) := by
  simp only [polyH, compC, sub3, Laws.ev_add, Laws.ev_mul E hz, Laws.ev_scl, ev_comp3 E hz,
    ev_const3 E hz]
  push_cast; ring

theorem ev_polyD (E : Env) (hz : ∀ i, E.z i = 1) (U : P3) (c : P3 × P3 × P3) :
    Ops.ev E (polyD U c) =
      - Ops.ev (aff (Ops.ev E c.1) (Ops.ev E c.2.1) (Ops.ev E c.2.2)) (Ur U) := by
  simp only [polyD, compC, Laws.ev_scl, ev_comp3 E hz]
  push_cast; ring

theorem ev_polyT (x l m : ℝ) (den bn bd : ℤ) (U : P3) :
    Ops.ev (aff x l m) (polyT den bn bd U) =
      bn * den - bd * (Ops.ev (aff x (x ^ 2 + l * (x - x ^ 2)) 0) U
        + den * ((x ^ 2 + l * (x - x ^ 2)) * (1 + 2 * x) - 3 * x ^ 2)) := by
  have hz := aff_z x l m
  obtain ⟨h1, h2, -⟩ := ev_chartA x l m
  simp only [polyT, sub3, Laws.ev_add, Laws.ev_mul _ hz, Laws.ev_scl, ev_comp3 _ hz,
    ev_const3 _ hz, h1, h2, ev_nil]
  push_cast; ring

/-- **The checker's verdicts give a certificate.** -/
theorem cert_of_checks (den bn bd : ℤ) (U : P3) (hden : 0 < den) (hbd : 0 < bd)
    (nHA nHB nDA nDB nT : ℕ × ℕ × ℕ) (tHA tHB tDA tDB tT : Tree)
    (hHA : checkPoly nHA tHA (polyH den U chartA) = true)
    (hHB : checkPoly nHB tHB (polyH den U chartB) = true)
    (hDA : checkPoly nDA tDA (polyD U chartA) = true)
    (hDB : checkPoly nDB tDB (polyD U chartB) = true)
    (hT : checkPoly nT tT (polyT den bn bd U) = true) :
    Cert (Uf den U) (Uf den (Ux U)) (Uf den (Uw U)) (Uf den (Ur U)) ((bn : ℝ) / bd) := by
  have hd : (0:ℝ) < den := by exact_mod_cast hden
  have hb : (0:ℝ) < bd := by exact_mod_cast hbd
  refine ⟨(continuous_ev3 U).div_const _, ?_, ?_, ?_, ?_⟩
  · intro X W R X' W' R' t hX hW hR
    have := (hasDerivAt_ev3 X W R X' W' R' t hX hW hR U).div_const (den : ℝ)
    refine HasDerivAt.congr_deriv this ?_
    simp only [Uf, Ux, Uw, Ur]; ring
  · intro x w r hreg
    have key : ∀ (c : P3 × P3 × P3) (l m : ℝ), 0 ≤ Ops.ev (aff x l m) (polyH den U c) →
        Ops.ev (aff x l m) c.1 = x → Ops.ev (aff x l m) c.2.1 = w → Ops.ev (aff x l m) c.2.2 = r →
        2 * (r * ((2 - r) * x - w)) ≤ Uf den U x w r + Uf den (Ux U) x w r * (r - x)
          + Uf den (Uw U) x w r * (r ^ 2 - w) + Uf den (Ur U) x w r * (r * (1 - r)) := by
      intro c l m h0 e1 e2 e3
      rw [ev_polyH _ (aff_z x l m), e1, e2, e3] at h0
      simp only [Uf]
      have : 2 * (r * ((2 - r) * x - w)) * den ≤ Ops.ev (aff x w r) U
          + Ops.ev (aff x w r) (Ux U) * (r - x) + Ops.ev (aff x w r) (Uw U) * (r ^ 2 - w)
          + Ops.ev (aff x w r) (Ur U) * (r * (1 - r)) := by linarith
      have h2 := (le_div_iff₀ hd).2 this
      calc 2 * (r * ((2 - r) * x - w)) ≤ _ := h2
        _ = _ := by ring
    obtain ⟨hr0, hx0, hx1, hw0, hw1, hw2⟩ := hreg
    rcases le_or_gt r x with hrx | hrx
    · obtain ⟨l, m, hl0, hl1, hm0, hm1, ew, er⟩ := coverA hx0 hx1 hw0 hw1 hr0 hrx
      obtain ⟨e1, e2, e3⟩ := ev_chartA x l m
      exact key chartA l m (checkPoly_sound _ _ _ hHA hx0 hx1 hl0 hl1 hm0 hm1) e1 (e2.trans ew.symm)
        (e3.trans er.symm)
    · obtain ⟨l, m, hl0, hl1, hm0, hm1, ew, er⟩ := coverB ⟨hr0, hx0, hx1, hw0, hw1, hw2⟩ hrx
      obtain ⟨e1, e2, e3⟩ := ev_chartB x l m
      exact key chartB l m (checkPoly_sound _ _ _ hHB hx0 hx1 hl0 hl1 hm0 hm1) e1 (e2.trans ew.symm)
        (e3.trans er.symm)
  · intro x w r hreg
    have key : ∀ (c : P3 × P3 × P3) (l m : ℝ), 0 ≤ Ops.ev (aff x l m) (polyD U c) →
        Ops.ev (aff x l m) c.1 = x → Ops.ev (aff x l m) c.2.1 = w → Ops.ev (aff x l m) c.2.2 = r →
        Uf den (Ur U) x w r ≤ 0 := by
      intro c l m h0 e1 e2 e3
      rw [ev_polyD _ (aff_z x l m), e1, e2, e3] at h0
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    obtain ⟨hr0, hx0, hx1, hw0, hw1, hw2⟩ := hreg
    rcases le_or_gt r x with hrx | hrx
    · obtain ⟨l, m, hl0, hl1, hm0, hm1, ew, er⟩ := coverA hx0 hx1 hw0 hw1 hr0 hrx
      obtain ⟨e1, e2, e3⟩ := ev_chartA x l m
      exact key chartA l m (checkPoly_sound _ _ _ hDA hx0 hx1 hl0 hl1 hm0 hm1) e1 (e2.trans ew.symm)
        (e3.trans er.symm)
    · obtain ⟨l, m, hl0, hl1, hm0, hm1, ew, er⟩ := coverB ⟨hr0, hx0, hx1, hw0, hw1, hw2⟩ hrx
      obtain ⟨e1, e2, e3⟩ := ev_chartB x l m
      exact key chartB l m (checkPoly_sound _ _ _ hDB hx0 hx1 hl0 hl1 hm0 hm1) e1 (e2.trans ew.symm)
        (e3.trans er.symm)
  · intro x w hx0 hx1 hw0 hw1
    obtain ⟨l, m, hl0, hl1, hm0, hm1, ew, -⟩ := coverA (r := 0) hx0 hx1 hw0 hw1 le_rfl hx0
    have h0 := checkPoly_sound _ _ _ hT hx0 hx1 hl0 hl1 hm0 hm1
    rw [ev_polyT, ← ew] at h0
    simp only [Uf]
    have hE : Ops.ev (aff x w 0) U = Ops.ev (aff x w 0) U / den * den := by field_simp
    rw [hE] at h0
    generalize Ops.ev (aff x w 0) U / (den:ℝ) = u at h0 ⊢
    have h1 : (bd:ℝ) * (u + w * (1 + 2 * x) - 3 * x ^ 2) * den ≤ bn * den := by linarith
    have h2 := le_of_mul_le_mul_right h1 hd
    rw [le_div_iff₀ hb]; linarith

end AvgPrec
