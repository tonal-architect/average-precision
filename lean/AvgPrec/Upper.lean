import AvgPrec.Running

/-!
# Proposition 12 of the paper: a polynomial certificate bounds `J`

`Cert U Ux Uw Ur B` collects conditions (10) and (11) of the paper for a function `U` with partial
derivatives `Ux, Uw, Ur`, and the final maximum. `J_le_of_cert` proves `J r ≤ B` for every curve
whose `v` is a nondecreasing step function with finitely many steps.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace AvgPrec

/-- the set on which the certificate conditions are required -/
def Reg (x w r : ℝ) : Prop := 0 ≤ r ∧ 0 ≤ x ∧ x ≤ 1 ∧ x ^ 2 ≤ w ∧ w ≤ x ∧ w ≤ 2 * x - r

/-- a certificate: conditions (10), (11) of the paper and the bound on the final maximum -/
structure Cert (U Ux Uw Ur : ℝ → ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  cont : Continuous fun p : ℝ × ℝ × ℝ => U p.1 p.2.1 p.2.2
  deriv : ∀ (X W R : ℝ → ℝ) (X' W' R' t : ℝ), HasDerivAt X X' t → HasDerivAt W W' t →
    HasDerivAt R R' t → HasDerivAt (fun s => U (X s) (W s) (R s))
      (Ux (X t) (W t) (R t) * X' + Uw (X t) (W t) (R t) * W' + Ur (X t) (W t) (R t) * R') t
  H : ∀ x w r, Reg x w r → 2 * (r * ((2 - r) * x - w)) ≤
    U x w r + Ux x w r * (r - x) + Uw x w r * (r ^ 2 - w) + Ur x w r * (r * (1 - r))
  D : ∀ x w r, Reg x w r → Ur x w r ≤ 0
  T : ∀ x w, 0 ≤ x → x ≤ 1 → x ^ 2 ≤ w → w ≤ x → U x w 0 + w * (1 + 2 * x) - 3 * x ^ 2 ≤ B

/-- the integrand of `2I` -/
noncomputable def gfun (r : ℝ → ℝ) (t : ℝ) : ℝ := 2 * (r t * ((2 - r t) * Rbar r t - Wbar r t))

section
variable {U Ux Uw Ur : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (c : Cert U Ux Uw Ur B)
include c

/-- `U` decreases in its third argument inside the set -/
theorem Cert.anti {x w r₁ r₂ : ℝ} (hreg : Reg x w r₂) (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    U x w r₂ ≤ U x w r₁ := by
  have hd : ∀ ρ, HasDerivAt (fun s => U x w s) (Ur x w ρ) ρ := by
    intro ρ
    have := c.deriv (fun _ => x) (fun _ => w) id 0 0 1 ρ (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_id ρ)
    simpa using this
  have ha : AntitoneOn (fun s => U x w s) (Icc 0 r₂) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r₂)
    · exact fun ρ _ => (hd ρ).continuousAt.continuousWithinAt
    · exact fun ρ _ => (hd ρ).differentiableAt.differentiableWithinAt
    · intro ρ hρ
      rw [interior_Icc] at hρ
      rw [(hd ρ).deriv]
      exact c.D x w ρ ⟨hρ.1.le, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1,
        by linarith [hreg.2.2.2.2.2, hρ.2]⟩
  exact ha ⟨h0, h12⟩ ⟨h0.trans h12, le_rfl⟩ h12

end

section curve
variable {r : ℝ → ℝ} {v : ℝ → ℝ≥0∞} (h : Curve r v)
include h

/-- the point `(R̄(t), W̄(t), t/(t+k))` lies in the set when `k` bounds `v` on `(0,t)` -/
theorem Curve.reg (k : ℝ≥0∞) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hk : ∀ u ∈ Ioo (0:ℝ) t, v u ≤ k) :
    Reg (Rbar r t) (Wbar r t) (prec k t) := by
  have h1 := h.S_nonneg ht0.le ht1
  have h2 := h.S_le ht0.le ht1
  have h3 := h.Q_le_S ht0.le ht1
  have h4 := h.S_sq_le ht0 ht1
  have h5 := h.reach k ht0 ht1 fun u hu => by
    rw [h.eq u ⟨hu.1, hu.2.trans_le ht1⟩]; exact prec_anti (hk u hu) u
  unfold Rbar Wbar
  generalize (∫ u in (0:ℝ)..t, r u) = S at *
  generalize (∫ u in (0:ℝ)..t, (r u) ^ 2) = Q at *
  refine ⟨prec_nonneg _ _, div_nonneg h1 ht0.le, (div_le_one ht0).2 h2, ?_,
    div_le_div_of_nonneg_right h3 ht0.le, ?_⟩
  · rw [div_pow, div_le_div_iff₀ (by positivity) ht0]; nlinarith
  · have : prec k t ≤ (2 * S - Q) / t := by rw [le_div_iff₀ ht0]; linarith
    have e : (2 * S - Q) / t = 2 * (S / t) - Q / t := by ring
    linarith

theorem Curve.contS : ContinuousOn (fun t => ∫ u in (0:ℝ)..t, r u) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval' h.int1 left_mem_uIcc
  rwa [uIcc_of_le zero_le_one] at this

theorem Curve.contQ : ContinuousOn (fun t => ∫ u in (0:ℝ)..t, (r u) ^ 2) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval' h.int2 left_mem_uIcc
  rwa [uIcc_of_le zero_le_one] at this

theorem Curve.cwaRbar {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : ContinuousWithinAt (Rbar r) (Icc 0 1) t :=
  (h.contS t ⟨ht0.le, ht1⟩).div continuousWithinAt_id ht0.ne'

theorem Curve.cwaWbar {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : ContinuousWithinAt (Wbar r) (Icc 0 1) t :=
  (h.contQ t ⟨ht0.le, ht1⟩).div continuousWithinAt_id ht0.ne'

theorem Curve.int_g : IntervalIntegrable (gfun r) volume 0 1 := by
  have mR : AEStronglyMeasurable (Rbar r) (volume.restrict (Ioo (0:ℝ) 1)) :=
    ContinuousOn.aestronglyMeasurable
      (fun t ht => (h.cwaRbar ht.1 ht.2.le).mono Ioo_subset_Icc_self) measurableSet_Ioo
  have mW : AEStronglyMeasurable (Wbar r) (volume.restrict (Ioo (0:ℝ) 1)) :=
    ContinuousOn.aestronglyMeasurable
      (fun t ht => (h.cwaWbar ht.1 ht.2.le).mono Ioo_subset_Icc_self) measurableSet_Ioo
  refine intInt_of_bdd (f := gfun r)
    ((h.aesm.mul (((aestronglyMeasurable_const (b := (2:ℝ))).sub h.aesm).mul mR |>.sub mW)).const_mul 2)
    6 fun t ht => ?_
  have hreg := h.reg ⊤ ht.1 ht.2.le (fun _ _ => le_top)
  obtain ⟨-, x0, x1, hw0, hw1, -⟩ := hreg
  have r0 := h.nonneg ht; have r1 := h.le_one ht
  have w0 : 0 ≤ Wbar r t := le_trans (sq_nonneg _) hw0
  unfold gfun
  generalize Rbar r t = x at *
  generalize Wbar r t = w at *
  generalize r t = ρ at *
  have hA1 : -1 ≤ (2 - ρ) * x - w := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 - ρ) x0]
  have hA2 : (2 - ρ) * x - w ≤ 2 := by nlinarith [mul_nonneg r0 x0]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg r0 (by linarith : (0:ℝ) ≤ (2 - ρ) * x - w + 1),
    mul_nonneg r0 (by linarith : (0:ℝ) ≤ 2 - ((2 - ρ) * x - w))]

end curve

section main
variable {U Ux Uw Ur : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (c : Cert U Ux Uw Ur B)
variable {r : ℝ → ℝ} {v : ℝ → ℝ≥0∞} (h : Curve r v)
include c h

/-- one flat piece: `d(t U) ≥ 2 r {(2-r) R̄ - W̄} dt` integrated over `(a,b)` -/
theorem piece (k : ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hflat : ∀ t ∈ Ioo a b, v t = k) (hle : ∀ t ∈ Ioo (0:ℝ) b, v t ≤ k) :
    ∫ t in a..b, gfun r t ≤
      b * U (Rbar r b) (Wbar r b) (prec k b) - a * U (Rbar r a) (Wbar r a) (prec k a) := by
  have hrk : ∀ s ∈ Ioo a b, r s = prec k s := fun s hs => by
    rw [h.eq s ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩, hflat s hs]
  have hca : ∀ s ∈ Ioo a b, ContinuousAt r s := fun s hs =>
    (continuousAt_prec k (ha.trans_lt hs.1)).congr
      (by filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu using (hrk u hu).symm)
  have hcube : ∀ s, 0 < s → s ≤ b → (Rbar r s, Wbar r s, prec k s) ∈
      Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    intro s hs0 hsb
    obtain ⟨p0, x0, x1, hw0, hw1, -⟩ := h.reg k hs0 (hsb.trans hb)
      (fun u hu => hle u ⟨hu.1, hu.2.trans_le hsb⟩)
    exact ⟨⟨x0, x1⟩, ⟨le_trans (sq_nonneg _) hw0, hw1.trans x1⟩, ⟨p0, prec_le_one _ _⟩⟩
  refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab.le
    (g := fun t => t * U (Rbar r t) (Wbar r t) (prec k t))
    (g' := fun t => U (Rbar r t) (Wbar r t) (prec k t)
      + Ux (Rbar r t) (Wbar r t) (prec k t) * (prec k t - Rbar r t)
      + Uw (Rbar r t) (Wbar r t) (prec k t) * ((prec k t) ^ 2 - Wbar r t)
      + Ur (Rbar r t) (Wbar r t) (prec k t) * (prec k t * (1 - prec k t))) ?_ ?_ ?_ ?_
  · -- continuity on the closed interval
    intro t ht
    rcases (ha.trans ht.1).eq_or_lt with ht0 | ht0
    · -- at `t = 0` the factor `t` makes the product small
      subst ht0
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
        c.cont.continuousOn
      have hb' : ∀ s ∈ Icc a b, ‖s * U (Rbar r s) (Wbar r s) (prec k s)‖ ≤ |s| * |C| := by
        intro s hs
        rcases (ha.trans hs.1).eq_or_lt with hs0 | hs0
        · subst hs0; simp
        · rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hC _ (hcube s hs0 hs.2)).trans (le_abs_self C)) (abs_nonneg _)
      have ht' : Tendsto (fun s : ℝ => |s| * |C|) (𝓝[Icc a b] 0) (𝓝 0) :=
        ((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      have := squeeze_zero_norm' (eventually_nhdsWithin_of_forall hb') ht'
      simpa [ContinuousWithinAt] using this
    · have ht1 : t ≤ 1 := ht.2.trans hb
      have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
      have hR := (h.cwaRbar ht0 ht1).mono hsub
      have hW := (h.cwaWbar ht0 ht1).mono hsub
      have hP : ContinuousWithinAt (prec k) (Icc a b) t := (continuousAt_prec k ht0).continuousWithinAt
      have hUc := c.cont.continuousAt.comp_continuousWithinAt (hR.prodMk (hW.prodMk hP))
      exact continuousWithinAt_id.mul hUc
  · -- the derivative inside the piece
    intro t ht
    have ht0 : 0 < t := ha.trans_lt ht.1
    have ht1 : t < 1 := ht.2.trans_le hb
    have hco : ContinuousOn r (Ioo a b) := fun s hs => (hca s hs).continuousWithinAt
    have hS : HasDerivAt (fun s => ∫ u in (0:ℝ)..s, r u) (r t) t :=
      intervalIntegral.integral_hasDerivAt_right (intInt_sub h.int1 le_rfl ht0.le ht1.le)
        (hco.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hca t ht)
    have hQ : HasDerivAt (fun s => ∫ u in (0:ℝ)..s, (r u) ^ 2) ((r t) ^ 2) t :=
      intervalIntegral.integral_hasDerivAt_right (intInt_sub h.int2 le_rfl ht0.le ht1.le)
        ((hco.pow 2).stronglyMeasurableAtFilter isOpen_Ioo t ht) ((hca t ht).pow 2)
    have hRb : HasDerivAt (Rbar r) ((r t * t - (∫ u in (0:ℝ)..t, r u) * 1) / t ^ 2) t :=
      hS.fun_div (hasDerivAt_id' t) ht0.ne'
    have hWb : HasDerivAt (Wbar r) (((r t) ^ 2 * t - (∫ u in (0:ℝ)..t, (r u) ^ 2) * 1) / t ^ 2) t :=
      hQ.fun_div (hasDerivAt_id' t) ht0.ne'
    have hU := c.deriv (Rbar r) (Wbar r) (prec k) _ _ _ t hRb hWb (hasDerivAt_prec k ht0)
    have hΨ := (hasDerivAt_id' t).fun_mul hU
    convert hΨ.hasDerivWithinAt using 1
    rw [hrk t ht]
    unfold Rbar Wbar
    field_simp
    ring
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp (intInt_sub h.int_g ha hab.le hb)
  · intro t ht
    have ht0 : 0 < t := ha.trans_lt ht.1
    have ht1 : t < 1 := ht.2.trans_le hb
    have hreg := h.reg k ht0 ht1.le (fun u hu => hle u ⟨hu.1, hu.2.trans ht.2⟩)
    have := c.H _ _ _ hreg
    show gfun r t ≤ _
    unfold gfun
    rw [hrk t ht]
    exact this

/-- induction over the values of the step function -/
theorem claim (hfin : (v '' Ioo 0 1).Finite) : ∀ N : ℕ, ∀ (b : ℝ) (k : ℝ≥0∞), 0 < b → b ≤ 1 →
    (v '' Ioo 0 b).ncard ≤ N → (∀ t ∈ Ioo (0:ℝ) b, v t ≤ k) →
    ∫ t in (0:ℝ)..b, gfun r t ≤ b * U (Rbar r b) (Wbar r b) (prec k b) := by
  intro N
  induction N with
  | zero =>
    intro b k hb0 hb1 hN _
    exfalso
    have hfb : (v '' Ioo 0 b).Finite := hfin.subset (image_mono (Ioo_subset_Ioo_right hb1))
    have h1 : v '' Ioo 0 b = ∅ := (Set.ncard_eq_zero hfb).mp (Nat.le_zero.mp hN)
    exact (nonempty_Ioo.mpr hb0).ne_empty (image_eq_empty.mp h1)
  | succ N ih =>
    intro b k hb0 hb1 hN hk
    have hfb : (v '' Ioo 0 b).Finite := hfin.subset (image_mono (Ioo_subset_Ioo_right hb1))
    have hne : (v '' Ioo 0 b).Nonempty := (nonempty_Ioo.mpr hb0).image v
    obtain ⟨km, hkm, hmax⟩ : ∃ km ∈ v '' Ioo 0 b, ∀ x ∈ v '' Ioo 0 b, x ≤ km := by
      obtain ⟨km, hkm, hmax⟩ := hfb.toFinset.exists_max_image id (by simpa using hne)
      exact ⟨km, by simpa using hkm, fun x hx => hmax x (by simpa using hx)⟩
    obtain ⟨ts, hts, rfl⟩ := hkm
    have hmax' : ∀ t ∈ Ioo (0:ℝ) b, v t ≤ v ts := fun t ht => hmax _ (mem_image_of_mem v ht)
    obtain ⟨A, hAdef⟩ : ∃ A : Set ℝ, A = {t | t ∈ Ioo (0:ℝ) b ∧ v t = v ts} := ⟨_, rfl⟩
    have hA : ts ∈ A := by rw [hAdef]; exact ⟨hts, rfl⟩
    have hAmem : ∀ t ∈ A, t ∈ Ioo (0:ℝ) b ∧ v t = v ts := fun t ht => by rw [hAdef] at ht; exact ht
    have hbdd : BddBelow A := ⟨0, fun t ht => (hAmem t ht).1.1.le⟩
    have ha0 : 0 ≤ sInf A := le_csInf ⟨ts, hA⟩ (fun t ht => (hAmem t ht).1.1.le)
    have hats : sInf A ≤ ts := csInf_le hbdd hA
    have hab : sInf A < b := hats.trans_lt hts.2
    have hflat : ∀ t ∈ Ioo (sInf A) b, v t = v ts := by
      intro t ht
      obtain ⟨t', ht'A, ht't⟩ := exists_lt_of_csInf_lt ⟨ts, hA⟩ ht.1
      obtain ⟨ht'1, ht'2⟩ := hAmem t' ht'A
      have hm := h.mono ⟨ht'1.1, ht'1.2.trans_le hb1⟩ ⟨ha0.trans_lt ht.1, ht.2.trans_le hb1⟩ ht't.le
      exact le_antisymm (hmax' t ⟨ha0.trans_lt ht.1, ht.2⟩) (ht'2 ▸ hm)
    have hreg := h.reg (v ts) hb0 hb1 hmax'
    have hstep1 : U (Rbar r b) (Wbar r b) (prec (v ts) b) ≤ U (Rbar r b) (Wbar r b) (prec k b) :=
      c.anti hreg (prec_nonneg _ _) (prec_anti (hk ts hts) b)
    have hp := piece c h (v ts) ha0 hab hb1 hflat hmax'
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intInt_sub h.int_g le_rfl ha0 (hab.le.trans hb1)) (intInt_sub h.int_g ha0 hab.le hb1)
    have hleft : ∫ t in (0:ℝ)..sInf A, gfun r t ≤
        sInf A * U (Rbar r (sInf A)) (Wbar r (sInf A)) (prec (v ts) (sInf A)) := by
      rcases ha0.eq_or_lt with ha | ha
      · rw [← ha]; simp
      · apply ih (sInf A) (v ts) ha (hab.le.trans hb1) ?_ (fun t ht => hmax' t ⟨ht.1, ht.2.trans hab⟩)
        have hsub : v '' Ioo 0 (sInf A) ⊆ (v '' Ioo 0 b) \ {v ts} := by
          rintro _ ⟨t, ht, rfl⟩
          refine ⟨mem_image_of_mem v ⟨ht.1, ht.2.trans hab⟩, fun heq => ?_⟩
          have : t ∈ A := by rw [hAdef]; exact ⟨⟨ht.1, ht.2.trans hab⟩, heq⟩
          exact absurd (csInf_le hbdd this) (not_le.mpr ht.2)
        have h1 := Set.ncard_le_ncard hsub (hfb.diff)
        rw [Set.ncard_sdiff_singleton_of_mem (mem_image_of_mem v hts)] at h1
        omega
    have := mul_le_mul_of_nonneg_left hstep1 hb0.le
    linarith

end main

/-- **Proposition 12 of the paper, for step curves.** A certificate bounds `J`. -/
theorem J_le_of_cert {U Ux Uw Ur : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (c : Cert U Ux Uw Ur B) {r : ℝ → ℝ}
    (hr : InVstep r) : J r ≤ B := by
  obtain ⟨v, hv, hfin, hrv⟩ := hr
  have h : Curve r v := ⟨hv, hrv⟩
  have hc := claim c h hfin _ 1 ⊤ zero_lt_one le_rfl le_rfl (fun _ _ => le_top)
  rw [prec_top, one_mul] at hc
  have hg : ∫ t in (0:ℝ)..1, gfun r t =
      2 * ∫ t in (0:ℝ)..1, r t * ((2 - r t) * Rbar r t - Wbar r t) :=
    intervalIntegral.integral_const_mul _ _
  have hR1 : Rbar r 1 = ∫ t in (0:ℝ)..1, r t := by simp [Rbar]
  have hW1 : Wbar r 1 = ∫ t in (0:ℝ)..1, (r t) ^ 2 := by simp [Wbar]
  rw [hg, hR1, hW1] at hc
  have h1 := h.S_nonneg zero_le_one le_rfl
  have h2 := h.S_le zero_le_one le_rfl
  have h3 := h.Q_le_S zero_le_one le_rfl
  have h4 := h.S_sq_le zero_lt_one le_rfl
  rw [one_mul] at h4
  have hT := c.T _ _ h1 h2 h4 h3
  unfold J
  linarith

end AvgPrec
