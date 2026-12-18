import AvgPrec.Upper

/-!
# Lower bound: an explicit curve of the class with `J > 0.3874`

The curve has precision `q/(q+k)` on `(0,q]`, then `t/(t+k)` on `(q,α]` (no new negatives), then `0`.
-/

open Set MeasureTheory
open scoped ENNReal

namespace AvgPrec

macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring) | ring)

noncomputable def vW (q k α t : ℝ) : ℝ≥0∞ :=
  if t ≤ q then ENNReal.ofReal (t * k / q) else if t ≤ α then ENNReal.ofReal k else ⊤

/-- the witness curve -/
noncomputable def rW (q k α t : ℝ) : ℝ := prec (vW q k α t) t

noncomputable def sgc (q k : ℝ) : ℝ := q / (q + k) * q - (q + k)
noncomputable def tac (q k : ℝ) : ℝ := (q / (q + k)) ^ 2 * q - (q + k) + k ^ 2 / (q + k)

noncomputable def Hc (q k u : ℝ) : ℝ :=
  (sgc q k - tac q k + k) * (Real.log (u + k) - Real.log (q + k)) - (k * sgc q k + k ^ 2) / (u + k)
    + k / 2 * ((Real.log (u + k) - Real.log (q + k)) * (Real.log (u + k) - Real.log (q + k)))
    + k ^ 2 * ((Real.log (u + k) - Real.log (q + k)) / (u + k) + 1 / (u + k))

noncomputable def hexp (q k u : ℝ) : ℝ :=
  (sgc q k - tac q k + k) / (u + k) + (k * sgc q k + k ^ 2) / (u + k) ^ 2
    + k * (Real.log (u + k) - Real.log (q + k)) / (u + k)
    - k ^ 2 * (Real.log (u + k) - Real.log (q + k)) / (u + k) ^ 2

/-- the value of `J` at the witness, as a function of `Λ = log((α+k)/(q+k))` -/
noncomputable def JL (q k α Λ : ℝ) : ℝ :=
  (((q / (q + k)) ^ 2 * q + ((α - q) - 2 * k * Λ + k ^ 2 * (1 / (q + k) - 1 / (α + k)))))
  - 3 * (q / (q + k) * q + ((α - q) - k * Λ)) ^ 2
  + 2 * (q / (q + k) * q + ((α - q) - k * Λ)) *
      ((q / (q + k)) ^ 2 * q + ((α - q) - 2 * k * Λ + k ^ 2 * (1 / (q + k) - 1 / (α + k))))
  + (2 * (q / (q + k) * ((2 - q / (q + k)) * (q / (q + k)) - (q / (q + k)) ^ 2)) * q
    + 2 * (((sgc q k - tac q k + k) * Λ - (k * sgc q k + k ^ 2) / (α + k) + k / 2 * (Λ * Λ)
        + k ^ 2 * (Λ / (α + k) + 1 / (α + k)))
      - (-(k * sgc q k + k ^ 2) / (q + k) + k ^ 2 * (1 / (q + k)))))

section witness
variable {q k α : ℝ} (hq : 0 < q) (hk : 0 < k) (hqα : q < α) (hα : α < 1)

include hq hk in
theorem rW_low {t : ℝ} (h0 : 0 < t) (h1 : t ≤ q) : rW q k α t = q / (q + k) := by
  unfold rW vW
  rw [if_pos h1, prec_of_ne_top ENNReal.ofReal_ne_top h0.le, ENNReal.toReal_ofReal (by positivity)]
  have : t + t * k / q = t * (q + k) / q := by fsr
  rw [this]; fsr

include hq hk in
theorem rW_mid {t : ℝ} (h0 : q < t) (h1 : t ≤ α) : rW q k α t = t / (t + k) := by
  unfold rW vW
  rw [if_neg (not_le.2 h0), if_pos h1, prec_of_ne_top ENNReal.ofReal_ne_top (hq.le.trans h0.le),
    ENNReal.toReal_ofReal hk.le]

include hqα in
theorem rW_high {t : ℝ} (h : α < t) : rW q k α t = 0 := by
  unfold rW vW
  rw [if_neg (by linarith), if_neg (not_le.2 h), prec_top]

include hq hk hqα in
theorem vW_mono : MonotoneOn (vW q k α) (Ioo 0 1) := by
  intro s hs t ht hst
  unfold vW
  split_ifs <;>
    first
    | exact le_top
    | exact le_rfl
    | (exfalso; linarith)
    | exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst hk.le) hq.le)
    | exact ENNReal.ofReal_le_ofReal (by rw [div_le_iff₀ hq]; nlinarith)

include hq hk hqα in
theorem curveW : Curve (rW q k α) (vW q k α) := ⟨vW_mono hq hk hqα, fun _ _ => rfl⟩

include hq hk in
theorem S_low {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ q) :
    ∫ u in (0:ℝ)..t, rW q k α u = q / (q + k) * t := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => q / (q + k)) (ae_of_all _ fun u hu => by
    rw [uIoc_of_le ht0] at hu; exact rW_low hq hk hu.1 (hu.2.trans ht)),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

include hq hk in
theorem Q_low {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ q) :
    ∫ u in (0:ℝ)..t, (rW q k α u) ^ 2 = (q / (q + k)) ^ 2 * t := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (q / (q + k)) ^ 2) (ae_of_all _ fun u hu => by
    rw [uIoc_of_le ht0] at hu; show (rW q k α u) ^ 2 = _; rw [rW_low hq hk hu.1 (hu.2.trans ht)]),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

include hq hk in
theorem S_piece {t : ℝ} (h1 : q ≤ t) (h2 : t ≤ α) :
    ∫ u in q..t, rW q k α u = (t - q) - k * (Real.log (t + k) - Real.log (q + k)) := by
  have hpos : ∀ u ∈ uIcc q t, 0 < u + k := fun u hu => by
    rw [uIcc_of_le h1] at hu; linarith [hu.1]
  have hd : ∀ u ∈ uIcc q t, HasDerivAt (fun u : ℝ => u - k * Real.log (u + k)) (u / (u + k)) u := by
    intro u hu
    have hne := (hpos u hu).ne'
    have := (hasDerivAt_id' u).fun_sub ((((hasDerivAt_id' u).add_const k).log hne).const_mul k)
    refine this.congr_deriv ?_
    fsr
  have hc : ContinuousOn (fun u : ℝ => u / (u + k)) (uIcc q t) :=
    continuousOn_id.div (continuous_id.add continuous_const).continuousOn
      fun u hu => (hpos u hu).ne'
  rw [intervalIntegral.integral_congr_ae (g := fun u => u / (u + k)) (ae_of_all _ fun u hu => by
    rw [uIoc_of_le h1] at hu; exact rW_mid hq hk hu.1 (hu.2.trans h2)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

include hq hk in
theorem Q_piece {t : ℝ} (h1 : q ≤ t) (h2 : t ≤ α) :
    ∫ u in q..t, (rW q k α u) ^ 2 =
      (t - q) - 2 * k * (Real.log (t + k) - Real.log (q + k)) + k ^ 2 * (1 / (q + k) - 1 / (t + k)) := by
  have hpos : ∀ u ∈ uIcc q t, 0 < u + k := fun u hu => by
    rw [uIcc_of_le h1] at hu; linarith [hu.1]
  have hd : ∀ u ∈ uIcc q t, HasDerivAt
      (fun u : ℝ => u - 2 * k * Real.log (u + k) - k ^ 2 / (u + k)) ((u / (u + k)) ^ 2) u := by
    intro u hu
    have hne := (hpos u hu).ne'
    have hx := (hasDerivAt_id' u).add_const k
    have := ((hasDerivAt_id' u).fun_sub ((hx.log hne).const_mul (2 * k))).fun_sub
      ((hasDerivAt_const u (k ^ 2)).fun_div hx hne)
    refine this.congr_deriv ?_
    fsr
  have hc : ContinuousOn (fun u : ℝ => (u / (u + k)) ^ 2) (uIcc q t) :=
    (continuousOn_id.div (continuous_id.add continuous_const).continuousOn
      fun u hu => (hpos u hu).ne').pow 2
  rw [intervalIntegral.integral_congr_ae (g := fun u => (u / (u + k)) ^ 2) (ae_of_all _ fun u hu => by
    rw [uIoc_of_le h1] at hu; show (rW q k α u) ^ 2 = _; rw [rW_mid hq hk hu.1 (hu.2.trans h2)]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

include hq hk hqα hα in
theorem S_mid {t : ℝ} (h1 : q ≤ t) (h2 : t ≤ α) :
    ∫ u in (0:ℝ)..t, rW q k α u =
      q / (q + k) * q + ((t - q) - k * (Real.log (t + k) - Real.log (q + k))) := by
  have hC := curveW hq hk hqα
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intInt_sub hC.int1 le_rfl hq.le (by linarith)) (intInt_sub hC.int1 hq.le h1 (by linarith)),
    S_low hq hk hq.le le_rfl, S_piece hq hk h1 h2]

include hq hk hqα hα in
theorem Q_mid {t : ℝ} (h1 : q ≤ t) (h2 : t ≤ α) :
    ∫ u in (0:ℝ)..t, (rW q k α u) ^ 2 = (q / (q + k)) ^ 2 * q +
      ((t - q) - 2 * k * (Real.log (t + k) - Real.log (q + k)) + k ^ 2 * (1 / (q + k) - 1 / (t + k))) := by
  have hC := curveW hq hk hqα
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intInt_sub hC.int2 le_rfl hq.le (by linarith)) (intInt_sub hC.int2 hq.le h1 (by linarith)),
    Q_low hq hk hq.le le_rfl, Q_piece hq hk h1 h2]

include hq hk hqα hα in
theorem M_eq : ∫ u in (0:ℝ)..1, rW q k α u =
    q / (q + k) * q + ((α - q) - k * (Real.log (α + k) - Real.log (q + k))) := by
  have hC := curveW hq hk hqα
  have h0 : ∫ u in α..1, rW q k α u = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) (ae_of_all _ fun u hu => by
      rw [uIoc_of_le hα.le] at hu; exact rW_high hqα hu.1)]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intInt_sub hC.int1 le_rfl (by linarith) hα.le) (intInt_sub hC.int1 (by linarith) hα.le le_rfl),
    h0, S_mid hq hk hqα hα hqα.le le_rfl, add_zero]

include hq hk hqα hα in
theorem T_eq : ∫ u in (0:ℝ)..1, (rW q k α u) ^ 2 = (q / (q + k)) ^ 2 * q +
    ((α - q) - 2 * k * (Real.log (α + k) - Real.log (q + k)) + k ^ 2 * (1 / (q + k) - 1 / (α + k))) := by
  have hC := curveW hq hk hqα
  have h0 : ∫ u in α..1, (rW q k α u) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) (ae_of_all _ fun u hu => by
      rw [uIoc_of_le hα.le] at hu; show (rW q k α u) ^ 2 = 0; rw [rW_high hqα hu.1]; ring)]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intInt_sub hC.int2 le_rfl (by linarith) hα.le) (intInt_sub hC.int2 (by linarith) hα.le le_rfl),
    h0, Q_mid hq hk hqα hα hqα.le le_rfl, add_zero]

include hq hk in
theorem hasDerivAt_Hc {u : ℝ} (hu : 0 < u + k) : HasDerivAt (Hc q k) (hexp q k u) u := by
  have hne := hu.ne'
  have hx := (hasDerivAt_id' u).add_const k
  have hL : HasDerivAt (fun u : ℝ => Real.log (u + k) - Real.log (q + k)) (1 / (u + k)) u :=
    (hx.log hne).sub_const _
  have t1 := hL.const_mul (sgc q k - tac q k + k)
  have t2 := (hasDerivAt_const u (k * sgc q k + k ^ 2)).fun_div hx hne
  have t3 := (hL.fun_mul hL).const_mul (k / 2)
  have t4 := hL.fun_div hx hne
  have t5 := (hasDerivAt_const u (1:ℝ)).fun_div hx hne
  have all := ((t1.fun_sub t2).fun_add t3).fun_add ((t4.fun_add t5).const_mul (k ^ 2))
  refine HasDerivAt.congr_deriv (f := Hc q k) all ?_
  unfold hexp
  fsr

include hq hk hqα hα in
theorem G_eq : ∫ u in (0:ℝ)..1, gfun (rW q k α) u =
    2 * (q / (q + k) * ((2 - q / (q + k)) * (q / (q + k)) - (q / (q + k)) ^ 2)) * q
      + 2 * (Hc q k α - Hc q k q) := by
  have hC := curveW hq hk hqα
  have hlow : ∫ u in (0:ℝ)..q, gfun (rW q k α) u =
      2 * (q / (q + k) * ((2 - q / (q + k)) * (q / (q + k)) - (q / (q + k)) ^ 2)) * q := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun _ => 2 * (q / (q + k) * ((2 - q / (q + k)) * (q / (q + k)) - (q / (q + k)) ^ 2)))
      (ae_of_all _ fun u hu => by
        rw [uIoc_of_le hq.le] at hu
        have hu0 := hu.1.ne'
        show gfun (rW q k α) u = _
        unfold gfun Rbar Wbar
        rw [rW_low hq hk hu.1 hu.2, S_low hq hk hu.1.le hu.2, Q_low hq hk hu.1.le hu.2]
        fsr),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hhigh : ∫ u in α..1, gfun (rW q k α) u = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) (ae_of_all _ fun u hu => by
      rw [uIoc_of_le hα.le] at hu; show gfun (rW q k α) u = 0
      unfold gfun; rw [rW_high hqα hu.1]; ring)]
    simp
  have hae : ∀ u ∈ Set.uIoc q α, gfun (rW q k α) u = 2 * hexp q k u := by
    intro u hu
    rw [uIoc_of_le hqα.le] at hu
    have hu0 : u ≠ 0 := (hq.trans hu.1).ne'
    have huk : u + k ≠ 0 := by linarith [hu.1]
    have hqk : q + k ≠ 0 := by linarith
    unfold gfun Rbar Wbar
    rw [rW_mid hq hk hu.1 hu.2, S_mid hq hk hqα hα hu.1.le hu.2, Q_mid hq hk hqα hα hu.1.le hu.2]
    unfold hexp sgc tac
    field_simp
    ring
  have hgi := intInt_sub hC.int_g hq.le hqα.le hα.le
  have hmid : ∫ u in q..α, gfun (rW q k α) u = 2 * (Hc q k α - Hc q k q) := by
    have hi : IntervalIntegrable (fun u => 2 * hexp q k u) volume q α :=
      hgi.congr hae
    rw [intervalIntegral.integral_congr_ae (g := fun u => 2 * hexp q k u) (ae_of_all _ hae)]
    have hd : ∀ u ∈ uIcc q α, HasDerivAt (fun u => 2 * Hc q k u) (2 * hexp q k u) u := by
      intro u hu
      rw [uIcc_of_le hqα.le] at hu
      exact (hasDerivAt_Hc hq hk (by linarith [hu.1])).const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intInt_sub hC.int_g le_rfl (by linarith) hα.le) (intInt_sub hC.int_g (by linarith) hα.le le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
    (intInt_sub hC.int_g le_rfl hq.le (by linarith)) hgi, hlow, hmid, hhigh]
  ring

include hq hk hqα hα in
/-- closed form of `J` at the witness -/
theorem J_rW : J (rW q k α) = JL q k α (Real.log (α + k) - Real.log (q + k)) := by
  have hg : ∫ t in (0:ℝ)..1, gfun (rW q k α) t = 2 * ∫ t in (0:ℝ)..1,
      rW q k α t * ((2 - rW q k α t) * Rbar (rW q k α) t - Wbar (rW q k α) t) :=
    intervalIntegral.integral_const_mul _ _
  unfold J
  rw [← hg, G_eq hq hk hqα hα, M_eq hq hk hqα hα, T_eq hq hk hqα hα]
  unfold JL Hc
  ring

end witness

theorem log_seven_halves : 1.25276 < Real.log (7 / 2) := by
  have h2 := Real.log_two_gt_d9
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 8) (by rw [abs_of_pos] <;> norm_num) 7
  have e : Real.log (7 / 2) = 2 * Real.log 2 + Real.log (1 - 1 / 8) := by
    rw [show (7:ℝ) / 2 = 2 * 2 * (1 - 1 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hs : (∑ i ∈ Finset.range 7, (1 / 8 : ℝ) ^ (i + 1) / (i + 1)) = 29403739 / 220200960 := by
    simp [Finset.sum_range_succ]; norm_num
  rw [hs, abs_le] at h
  norm_num at h
  linarith [h.1]

/-- **Lower bound.** A curve of the class `𝒱` with `J > 0.3874`. -/
theorem exists_J_gt : ∃ r : ℝ → ℝ, InV r ∧ 0.3874 < J r := by
  have hq : (0:ℝ) < 280641 / 2000000 := by norm_num
  have hk : (0:ℝ) < 136359 / 2000000 := by norm_num
  have hqα : (280641 / 2000000 : ℝ) < 1323141 / 2000000 := by norm_num
  have hα : (1323141 / 2000000 : ℝ) < 1 := by norm_num
  refine ⟨rW (280641 / 2000000) (136359 / 2000000) (1323141 / 2000000),
    ⟨_, vW_mono hq hk hqα, fun _ _ => rfl⟩, ?_⟩
  rw [J_rW hq hk hqα hα, ← Real.log_div (by norm_num) (by norm_num),
    show ((1323141 / 2000000 + 136359 / 2000000 : ℝ) / (280641 / 2000000 + 136359 / 2000000)) = 7 / 2
      by norm_num]
  have hL := log_seven_halves
  generalize Real.log (7 / 2) = Λ at hL ⊢
  have e : JL (280641 / 2000000) (136359 / 2000000) (1323141 / 2000000) Λ =
      291311776881 / 4000000000000 * Λ ^ 2 + 447310107336106143 / 14000000000000000000 * Λ
        + 3263274417805654505739 / 14000000000000000000000 := by
    unfold JL sgc tac; ring
  rw [e]
  have h2 : (1.25276:ℝ) ^ 2 < Λ ^ 2 := by nlinarith
  nlinarith

end AvgPrec

#print axioms AvgPrec.exists_J_gt
