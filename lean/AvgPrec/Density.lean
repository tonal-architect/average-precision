import AvgPrec.Cert3
import AvgPrec.Lower

/-!
# From step curves to the whole class `𝒱`

The values of `v` are rounded down to multiples of `1/n` (and to `∞` above `n`). The rounded curves are
step curves, converge pointwise on `(0,1)`, and `J` passes to the limit by dominated convergence.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace AvgPrec

noncomputable def quant (n : ℕ) (y : ℝ≥0∞) : ℝ≥0∞ :=
  if (n : ℝ≥0∞) ≤ y then ⊤ else ((⌊y.toReal * n⌋₊ : ℕ) : ℝ≥0∞) / n

theorem quant_mono (n : ℕ) : Monotone (quant n) := by
  intro y y' h
  unfold quant
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · exact le_top
  · have hy' : y' ≠ ⊤ := ne_top_of_lt (not_le.mp h2)
    exact ENNReal.div_le_div_right (by
      exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hy' h)
        (Nat.cast_nonneg n))) _

theorem quant_finite (n : ℕ) : (range (quant n)).Finite := by
  refine (((Set.finite_le_nat (n * n)).image (fun j : ℕ => (j : ℝ≥0∞) / n)).union
    (finite_singleton ⊤)).subset ?_
  rintro _ ⟨y, rfl⟩
  unfold quant
  split_ifs with h1
  · right; rfl
  · left
    refine ⟨_, ?_, rfl⟩
    show ⌊y.toReal * n⌋₊ ≤ n * n
    apply Nat.floor_le_of_le
    push_cast
    have h2 := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (not_le.mp h1).le
    rw [ENNReal.toReal_natCast] at h2
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)

theorem quant_tendsto (y : ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => prec (quant n y) t) atTop (𝓝 (prec y t)) := by
  by_cases hy : y = ⊤
  · subst hy; simp [quant, prec_top]
  · have hev : ∀ᶠ n : ℕ in atTop, prec (quant n y) t = t / (t + (⌊y.toReal * n⌋₊ : ℝ) / n) := by
      obtain ⟨N, hN⟩ := exists_nat_gt y.toReal
      filter_upwards [eventually_gt_atTop N] with n hn
      have hn0 : n ≠ 0 := by omega
      have hlt : ¬ (n : ℝ≥0∞) ≤ y := by
        rw [not_le, ← ENNReal.toReal_lt_toReal hy (ENNReal.natCast_ne_top n), ENNReal.toReal_natCast]
        exact hN.trans (by exact_mod_cast hn)
      have hne : ((⌊y.toReal * n⌋₊ : ℕ) : ℝ≥0∞) / n ≠ ⊤ :=
        (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr hn0)).ne
      unfold quant
      rw [if_neg hlt, prec_of_ne_top hne ht.le, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast]
    rw [prec_of_ne_top hy ht.le]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have hfl := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (ENNReal.toReal_nonneg (a := y))).comp
      tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div (tendsto_const_nhds.add hfl)
      (by have := ENNReal.toReal_nonneg (a := y); positivity)

theorem ae_ne_one : ∀ᵐ x : ℝ, x ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton 1)

theorem int_congr01 {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo (0:ℝ) 1, f t = g t) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : ∫ t in (0:ℝ)..b, f t = ∫ t in (0:ℝ)..b, g t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_ne_one] with x hx hxm
  rw [uIoc_of_le hb0] at hxm
  exact h x ⟨hxm.1, lt_of_le_of_ne (hxm.2.trans hb1) hx⟩

/-- `J` depends only on the values on `(0,1)` -/
theorem J_congr {r s : ℝ → ℝ} (h : ∀ t ∈ Ioo (0:ℝ) 1, r t = s t) : J r = J s := by
  have h2 : ∀ t ∈ Ioo (0:ℝ) 1, (r t) ^ 2 = (s t) ^ 2 := fun t ht => by rw [h t ht]
  have hR : ∀ t ∈ Ioo (0:ℝ) 1, Rbar r t = Rbar s t := fun t ht => by
    unfold Rbar; rw [int_congr01 h ht.1.le ht.2.le]
  have hW : ∀ t ∈ Ioo (0:ℝ) 1, Wbar r t = Wbar s t := fun t ht => by
    unfold Wbar; rw [int_congr01 h2 ht.1.le ht.2.le]
  unfold J
  rw [int_congr01 h zero_le_one le_rfl, int_congr01 h2 zero_le_one le_rfl,
    int_congr01 (f := fun t => r t * ((2 - r t) * Rbar r t - Wbar r t))
      (g := fun t => s t * ((2 - s t) * Rbar s t - Wbar s t))
      (fun t ht => by simp only [h t ht, hR t ht, hW t ht]) zero_le_one le_rfl]

theorem dct01 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {b C : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hm : ∀ n, IntervalIntegrable (F n) volume 0 b) (hbd : ∀ n, ∀ x ∈ Ioo (0:ℝ) 1, |F n x| ≤ C)
    (hl : ∀ x ∈ Ioo (0:ℝ) 1, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x in (0:ℝ)..b, F n x) atTop (𝓝 (∫ x in (0:ℝ)..b, f x)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_) (by simp) ?_
  · rw [uIoc_of_le hb0]; exact (hm n).1.aestronglyMeasurable
  · filter_upwards [ae_ne_one] with x hx hxm
    rw [uIoc_of_le hb0] at hxm
    exact hbd n x ⟨hxm.1, lt_of_le_of_ne (hxm.2.trans hb1) hx⟩
  · filter_upwards [ae_ne_one] with x hx hxm
    rw [uIoc_of_le hb0] at hxm
    exact hl x ⟨hxm.1, lt_of_le_of_ne (hxm.2.trans hb1) hx⟩

theorem gfun_bdd {r : ℝ → ℝ} {v : ℝ → ℝ≥0∞} (h : Curve r v) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    |gfun r t| ≤ 6 := by
  obtain ⟨-, x0, x1, hw0, hw1, -⟩ := h.reg ⊤ ht.1 ht.2.le (fun _ _ => le_top)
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

/-- a bound valid for all step curves is valid on the whole class -/
theorem J_le_of_step {B : ℝ} (hB : ∀ r, InVstep r → J r ≤ B) {r : ℝ → ℝ} (hr : InV r) : J r ≤ B := by
  obtain ⟨v, hv, hrv⟩ := hr
  rw [J_congr hrv]
  set s : ℝ → ℝ := fun t => prec (v t) t with hs
  set sn : ℕ → ℝ → ℝ := fun n t => prec (quant n (v t)) t with hsn
  have hC : Curve s v := ⟨hv, fun _ _ => rfl⟩
  have hCn : ∀ n, Curve (sn n) (fun t => quant n (v t)) := fun n =>
    ⟨fun a ha b hb hab => quant_mono n (hv ha hb hab), fun _ _ => rfl⟩
  have hstep : ∀ n, InVstep (sn n) := fun n =>
    ⟨_, (hCn n).mono, (quant_finite n).subset (by rintro _ ⟨t, -, rfl⟩; exact ⟨v t, rfl⟩),
      (hCn n).eq⟩
  have hpt : ∀ x ∈ Ioo (0:ℝ) 1, Tendsto (fun n => sn n x) atTop (𝓝 (s x)) :=
    fun x hx => quant_tendsto (v x) hx.1
  have hpt2 : ∀ x ∈ Ioo (0:ℝ) 1, Tendsto (fun n => (sn n x) ^ 2) atTop (𝓝 ((s x) ^ 2)) :=
    fun x hx => (hpt x hx).pow 2
  have b1 : ∀ n, ∀ x ∈ Ioo (0:ℝ) 1, |sn n x| ≤ 1 := fun n x _ => by
    rw [abs_of_nonneg (prec_nonneg _ _)]; exact prec_le_one _ _
  have b2 : ∀ n, ∀ x ∈ Ioo (0:ℝ) 1, |(sn n x) ^ 2| ≤ 1 := fun n x _ => by
    have h0 := prec_nonneg (quant n (v x)) x; have h1 := prec_le_one (quant n (v x)) x
    rw [abs_of_nonneg (by positivity)]; show (prec _ x) ^ 2 ≤ 1; nlinarith
  have hS : ∀ b, 0 ≤ b → b ≤ 1 → Tendsto (fun n => ∫ u in (0:ℝ)..b, sn n u) atTop
      (𝓝 (∫ u in (0:ℝ)..b, s u)) := fun b hb0 hb1 =>
    dct01 hb0 hb1 (fun n => intInt_sub (hCn n).int1 le_rfl hb0 hb1) b1 hpt
  have hQ : ∀ b, 0 ≤ b → b ≤ 1 → Tendsto (fun n => ∫ u in (0:ℝ)..b, (sn n u) ^ 2) atTop
      (𝓝 (∫ u in (0:ℝ)..b, (s u) ^ 2)) := fun b hb0 hb1 =>
    dct01 hb0 hb1 (fun n => intInt_sub (hCn n).int2 le_rfl hb0 hb1) b2 hpt2
  have hG : Tendsto (fun n => ∫ u in (0:ℝ)..1, gfun (sn n) u) atTop (𝓝 (∫ u in (0:ℝ)..1, gfun s u)) := by
    refine dct01 zero_le_one le_rfl (fun n => (hCn n).int_g) (fun n x hx => gfun_bdd (hCn n) hx)
      fun x hx => ?_
    have hR : Tendsto (fun n => Rbar (sn n) x) atTop (𝓝 (Rbar s x)) :=
      (hS x hx.1.le hx.2.le).div_const x
    have hW : Tendsto (fun n => Wbar (sn n) x) atTop (𝓝 (Wbar s x)) :=
      (hQ x hx.1.le hx.2.le).div_const x
    exact ((hpt x hx).mul (((tendsto_const_nhds.sub (hpt x hx)).mul hR).sub hW)).const_mul 2
  have hJ : ∀ p : ℝ → ℝ, J p = (∫ t in (0:ℝ)..1, (p t) ^ 2) - 3 * (∫ t in (0:ℝ)..1, p t) ^ 2
      + 2 * (∫ t in (0:ℝ)..1, p t) * (∫ t in (0:ℝ)..1, (p t) ^ 2) + ∫ t in (0:ℝ)..1, gfun p t := by
    intro p
    have : ∫ t in (0:ℝ)..1, gfun p t =
        2 * ∫ t in (0:ℝ)..1, p t * ((2 - p t) * Rbar p t - Wbar p t) :=
      intervalIntegral.integral_const_mul _ _
    rw [this]; rfl
  have hM := hS 1 zero_le_one le_rfl
  have hT := hQ 1 zero_le_one le_rfl
  have hlim : Tendsto (fun n => J (sn n)) atTop (𝓝 (J s)) := by
    simp only [hJ]
    exact (((hT.sub ((hM.pow 2).const_mul 3)).add ((hM.const_mul 2).mul hT)).add hG)
  exact le_of_tendsto' hlim fun n => hB _ (hstep n)

/-- **Upper bound on the whole class `𝒱`.** -/
theorem J_le {r : ℝ → ℝ} (hr : InV r) : J r ≤ 19651 / 50000 :=
  J_le_of_step (fun _ h => J_le_step h) hr

/-- **Both bounds**: over the class `𝒱`, `J` is everywhere below `0.40` and somewhere above `0.3874`. -/
theorem main_bounds : (∀ r : ℝ → ℝ, InV r → J r < 0.40) ∧ ∃ r : ℝ → ℝ, InV r ∧ 0.3874 < J r :=
  ⟨fun _ hr => lt_of_le_of_lt (J_le hr) (by norm_num), exists_J_gt⟩

end AvgPrec

#print axioms AvgPrec.J_le
#print axioms AvgPrec.main_bounds
