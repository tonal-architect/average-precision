import AvgPrec.Defs

/-!
# Running means of a curve in `𝒱`: integrability and the inequalities of Lemma 4 of the paper
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace AvgPrec

/-- `r` is the curve of the nondecreasing `v` -/
structure Curve (r : ℝ → ℝ) (v : ℝ → ℝ≥0∞) : Prop where
  mono : MonotoneOn v (Ioo 0 1)
  eq : ∀ t ∈ Ioo (0:ℝ) 1, r t = prec (v t) t

theorem intInt_of_bdd {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioo (0:ℝ) 1)))
    (C : ℝ) (hb : ∀ t ∈ Ioo (0:ℝ) 1, |f t| ≤ C) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Integrable.mono' (integrable_const C) hf ?_
  exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => by simpa using hb t ht)

theorem intInt_sub {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable f volume a b :=
  hf.mono_set (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)

theorem int_mono {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : ∀ u ∈ Ioo (0:ℝ) t, f u ≤ g u) : ∫ u in (0:ℝ)..t, f u ≤ ∫ u in (0:ℝ)..t, g u :=
  intervalIntegral.integral_mono_on_of_le_Ioo ht0 (intInt_sub hf le_rfl ht0 ht1)
    (intInt_sub hg le_rfl ht0 ht1) h

section curve
variable {r : ℝ → ℝ} {v : ℝ → ℝ≥0∞} (h : Curve r v)
include h

theorem Curve.nonneg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ r t := by
  rw [h.eq t ht]; exact prec_nonneg _ _

theorem Curve.le_one {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : r t ≤ 1 := by
  rw [h.eq t ht]; exact prec_le_one _ _

theorem Curve.aesm : AEStronglyMeasurable r (volume.restrict (Ioo (0:ℝ) 1)) := by
  have hv : AEMeasurable v (volume.restrict (Ioo (0:ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo h.mono
  have h1 : AEMeasurable (fun t => prec (v t) t) (volume.restrict (Ioo (0:ℝ) 1)) := by
    unfold prec
    exact ((ENNReal.measurable_ofReal.aemeasurable).div
      ((ENNReal.measurable_ofReal.aemeasurable).add hv)).ennreal_toReal
  have h2 : r =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun t => prec (v t) t :=
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ h.eq)
  exact (h1.congr h2.symm).aestronglyMeasurable

theorem Curve.int1 : IntervalIntegrable r volume 0 1 :=
  intInt_of_bdd h.aesm 1 fun t ht => by rw [abs_of_nonneg (h.nonneg ht)]; exact h.le_one ht

theorem Curve.int2 : IntervalIntegrable (fun t => (r t) ^ 2) volume 0 1 :=
  intInt_of_bdd (h.aesm.pow 2) 1 fun t ht => by
    have h0 := h.nonneg ht; have h1 := h.le_one ht
    rw [abs_of_nonneg (by positivity)]; nlinarith

theorem Curve.S_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ ∫ u in (0:ℝ)..t, r u := by
  have := int_mono (f := fun _ => (0:ℝ)) (by simp) h.int1 ht0 ht1
    (fun u hu => h.nonneg ⟨hu.1, hu.2.trans_le ht1⟩)
  simpa using this

theorem Curve.Q_le_S {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in (0:ℝ)..t, (r u) ^ 2 ≤ ∫ u in (0:ℝ)..t, r u :=
  int_mono h.int2 h.int1 ht0 ht1 fun u hu => by
    have h0 := h.nonneg ⟨hu.1, hu.2.trans_le ht1⟩; have h1 := h.le_one ⟨hu.1, hu.2.trans_le ht1⟩
    nlinarith

theorem Curve.S_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ∫ u in (0:ℝ)..t, r u ≤ t := by
  have := int_mono (g := fun _ => (1:ℝ)) h.int1 (by simp) ht0 ht1
    (fun u hu => h.le_one ⟨hu.1, hu.2.trans_le ht1⟩)
  simpa using this

theorem Curve.Q_nonneg {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) : 0 ≤ ∫ u in (0:ℝ)..t, (r u) ^ 2 :=
  intervalIntegral.integral_nonneg ht0 fun u _ => sq_nonneg _

/-- Cauchy–Schwarz: `(∫₀ᵗ r)² ≤ t ∫₀ᵗ r²` -/
theorem Curve.S_sq_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ u in (0:ℝ)..t, r u) ^ 2 ≤ t * ∫ u in (0:ℝ)..t, (r u) ^ 2 := by
  have i1 := intInt_sub h.int1 le_rfl ht0.le ht1
  have i2 := intInt_sub h.int2 le_rfl ht0.le ht1
  have key : ∀ c : ℝ, 0 ≤ (∫ u in (0:ℝ)..t, (r u) ^ 2) - 2 * c * (∫ u in (0:ℝ)..t, r u) + c ^ 2 * t := by
    intro c
    have e : ∫ u in (0:ℝ)..t, ((r u) ^ 2 - 2 * c * r u + c ^ 2) =
        (∫ u in (0:ℝ)..t, (r u) ^ 2) - 2 * c * (∫ u in (0:ℝ)..t, r u) + c ^ 2 * t := by
      rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) (by simp),
        intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul]
      simp [mul_comm]
    rw [← e]
    exact intervalIntegral.integral_nonneg ht0.le fun u _ => by nlinarith [sq_nonneg (r u - c)]
  have h0 := key ((∫ u in (0:ℝ)..t, r u) / t)
  generalize (∫ u in (0:ℝ)..t, r u) = S at h0 ⊢
  generalize (∫ u in (0:ℝ)..t, (r u) ^ 2) = Q at h0 ⊢
  have : Q - 2 * (S / t) * S + (S / t) ^ 2 * t = Q - S ^ 2 / t := by field_simp; ring
  rw [this] at h0
  have : S ^ 2 / t ≤ Q := by linarith
  rwa [div_le_iff₀ ht0, mul_comm] at this

end curve

theorem curve_const (k : ℝ≥0∞) : Curve (prec k) (fun _ => k) :=
  ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => rfl⟩

/-- the integral behind Lemma 4: `∫₀ᵗ (1 - u/(u+k))² du = t (1 - t/(t+k))` -/
theorem int_one_sub_prec_sq (k : ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    ∫ u in (0:ℝ)..t, (1 - prec k u) ^ 2 = t * (1 - prec k t) := by
  by_cases hk : k = ⊤
  · subst hk; simp [prec_top]
  by_cases hk0 : k = 0
  · subst hk0
    rw [prec_zero ht]
    have : ∫ u in (0:ℝ)..t, (1 - prec 0 u) ^ 2 = ∫ u in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      refine ae_of_all _ fun u hu => ?_
      rw [uIoc_of_le ht.le] at hu
      rw [prec_zero hu.1]; simp
    rw [this]; simp
  · have hκ0 : 0 < k.toReal := ENNReal.toReal_pos hk0 hk
    obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = k.toReal := ⟨_, rfl⟩
    have hκ : 0 < κ := hκdef ▸ hκ0
    have e1 : ∫ u in (0:ℝ)..t, (1 - prec k u) ^ 2 = ∫ u in (0:ℝ)..t, κ ^ 2 / (u + κ) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.le] at hu
      have : u + κ ≠ 0 := by linarith [hu.1]
      show (1 - prec k u) ^ 2 = κ ^ 2 / (u + κ) ^ 2
      rw [prec_of_ne_top hk hu.1, ← hκdef]; field_simp; ring
    have hd : ∀ u ∈ uIcc (0:ℝ) t, HasDerivAt (fun u : ℝ => -(κ ^ 2 / (u + κ)))
        (κ ^ 2 / (u + κ) ^ 2) u := by
      intro u hu
      rw [uIcc_of_le ht.le] at hu
      have hne : u + κ ≠ 0 := by linarith [hu.1]
      have h1 : HasDerivAt (fun u : ℝ => κ ^ 2 / (u + κ))
          ((0 * (u + κ) - κ ^ 2 * 1) / (u + κ) ^ 2) u :=
        (hasDerivAt_const u (κ ^ 2)).fun_div ((hasDerivAt_id' u).add_const κ) hne
      convert h1.fun_neg using 1
      field_simp; ring
    have hc : ContinuousOn (fun u : ℝ => κ ^ 2 / (u + κ) ^ 2) (uIcc 0 t) := by
      refine ContinuousOn.div continuousOn_const
        ((continuous_id.add continuous_const).pow 2).continuousOn fun u hu => ?_
      rw [uIcc_of_le ht.le] at hu
      have : 0 < u + κ := by linarith [hu.1]
      exact pow_ne_zero 2 this.ne'
    rw [e1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
      prec_of_ne_top hk ht.le, ← hκdef]
    have : t + κ ≠ 0 := by positivity
    field_simp; ring

section curve2
variable {r : ℝ → ℝ} {v : ℝ → ℝ≥0∞} (h : Curve r v)
include h

/-- Lemma 4 of the paper (`2R̄ - W̄ ≥ r`), in the form used at jumps:
if `u/(u+k) ≤ r(u)` on `(0,t)` then `t · t/(t+k) ≤ 2∫₀ᵗr - ∫₀ᵗr²`. -/
theorem Curve.reach (k : ℝ≥0∞) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hk : ∀ u ∈ Ioo (0:ℝ) t, prec k u ≤ r u) :
    t * prec k t ≤ 2 * (∫ u in (0:ℝ)..t, r u) - ∫ u in (0:ℝ)..t, (r u) ^ 2 := by
  have i1 := intInt_sub h.int1 le_rfl ht0.le ht1
  have i2 := intInt_sub h.int2 le_rfl ht0.le ht1
  have hc := curve_const k
  have a1 : IntervalIntegrable (fun u => (1 - r u) ^ 2) volume 0 1 :=
    intInt_of_bdd ((aestronglyMeasurable_const.sub h.aesm).pow 2) 1 fun u hu => by
      have h0 := h.nonneg hu; have h1 := h.le_one hu
      rw [abs_of_nonneg (by positivity)]; nlinarith
  have a2 : IntervalIntegrable (fun u => (1 - prec k u) ^ 2) volume 0 1 :=
    intInt_of_bdd ((aestronglyMeasurable_const.sub hc.aesm).pow 2) 1 fun u hu => by
      have h0 := prec_nonneg k u; have h1 := prec_le_one k u
      rw [abs_of_nonneg (by positivity)]; nlinarith
  have m := int_mono a1 a2 ht0.le ht1 fun u hu => by
    have h0 := prec_nonneg k u
    have h1 := h.le_one ⟨hu.1, hu.2.trans_le ht1⟩
    have h2 := hk u hu
    show (1 - r u) ^ 2 ≤ (1 - prec k u) ^ 2
    nlinarith
  rw [int_one_sub_prec_sq k ht0] at m
  have e : ∫ u in (0:ℝ)..t, (1 - r u) ^ 2 =
      t - 2 * (∫ u in (0:ℝ)..t, r u) + ∫ u in (0:ℝ)..t, (r u) ^ 2 := by
    have : (fun u => (1 - r u) ^ 2) = fun u => (1 - 2 * r u) + (r u) ^ 2 := by
      funext u; ring
    rw [this, intervalIntegral.integral_add ((by simp : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 t).sub
      (i1.const_mul 2)) i2, intervalIntegral.integral_sub (by simp) (i1.const_mul 2),
      intervalIntegral.integral_const_mul]
    simp
  rw [e] at m
  linarith

end curve2

end AvgPrec
