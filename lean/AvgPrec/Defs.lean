import Mathlib

/-!
# Definitions: the functional `J` and the class of precision–recall curves

These follow Section 2 of the paper (`paper/paper.tex`, equation (2.1)) and Appendix B of
W. Jiang, arXiv:2612.21154. Here `J` is taken as the *definition*: the identity
`π σ² = J(r)` (Jiang, Proposition B.1) is not formalised.
-/

open Set MeasureTheory
open scoped ENNReal

namespace AvgPrec

/-- mean of `r` over `(0,t)` -/
noncomputable def Rbar (r : ℝ → ℝ) (t : ℝ) : ℝ := (∫ u in (0:ℝ)..t, r u) / t

/-- mean of `r²` over `(0,t)` -/
noncomputable def Wbar (r : ℝ → ℝ) (t : ℝ) : ℝ := (∫ u in (0:ℝ)..t, (r u) ^ 2) / t

/-- The functional `J(r) = T - 3M² + 2MT + 2I` with `M = ∫r`, `T = ∫r²`,
`I = ∫ r {(2-r) R̄ - W̄}` (integrals over `(0,1)`). -/
noncomputable def J (r : ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, (r t) ^ 2) - 3 * (∫ t in (0:ℝ)..1, r t) ^ 2
    + 2 * (∫ t in (0:ℝ)..1, r t) * (∫ t in (0:ℝ)..1, (r t) ^ 2)
    + 2 * ∫ t in (0:ℝ)..1, r t * ((2 - r t) * Rbar r t - Wbar r t)

/-- precision at recall `t` when `k` negatives per positive rank above: `t / (t + k)`,
and `0` when `k = ∞` -/
noncomputable def prec (k : ℝ≥0∞) (t : ℝ) : ℝ := (ENNReal.ofReal t / (ENNReal.ofReal t + k)).toReal

/-- The class `𝒱` of the paper: `r(t) = t / (t + v(t))` on `(0,1)` with
`v : (0,1) → [0,∞]` nondecreasing. -/
def InV (r : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ≥0∞, MonotoneOn v (Ioo 0 1) ∧ ∀ t ∈ Ioo (0:ℝ) 1, r t = prec (v t) t

/-- The curves of `𝒱` whose `v` is a step function with finitely many steps
(a nondecreasing function with finitely many values). -/
def InVstep (r : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ≥0∞, MonotoneOn v (Ioo 0 1) ∧ (v '' Ioo 0 1).Finite ∧
    ∀ t ∈ Ioo (0:ℝ) 1, r t = prec (v t) t

theorem InVstep.inV {r : ℝ → ℝ} (h : InVstep r) : InV r :=
  let ⟨v, hv, _, hr⟩ := h; ⟨v, hv, hr⟩

/-! ### elementary facts about `prec` -/

theorem prec_top (t : ℝ) : prec ⊤ t = 0 := by simp [prec]

theorem prec_of_ne_top {k : ℝ≥0∞} (hk : k ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    prec k t = t / (t + k.toReal) := by
  rw [prec, ENNReal.toReal_div, ENNReal.toReal_add ENNReal.ofReal_ne_top hk, ENNReal.toReal_ofReal ht]

theorem prec_nonneg (k : ℝ≥0∞) (t : ℝ) : 0 ≤ prec k t := ENNReal.toReal_nonneg

theorem prec_le_one (k : ℝ≥0∞) (t : ℝ) : prec k t ≤ 1 := by
  have h : ENNReal.ofReal t / (ENNReal.ofReal t + k) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
  have := ENNReal.toReal_mono ENNReal.one_ne_top h
  rwa [ENNReal.toReal_one] at this

theorem prec_anti {k k' : ℝ≥0∞} (h : k ≤ k') (t : ℝ) : prec k' t ≤ prec k t := by
  have h1 : ENNReal.ofReal t / (ENNReal.ofReal t + k) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top h1)
    (ENNReal.div_le_div_left (by gcongr) _)

theorem prec_zero {t : ℝ} (ht : 0 < t) : prec 0 t = 1 := by
  rw [prec_of_ne_top ENNReal.zero_ne_top ht.le]; simp [ht.ne']

theorem hasDerivAt_prec (k : ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (prec k) (prec k t * (1 - prec k t) / t) t := by
  by_cases hk : k = ⊤
  · subst hk
    have : prec ⊤ = fun _ => (0:ℝ) := funext prec_top
    rw [this]; simpa using hasDerivAt_const t (0:ℝ)
  · have hκ : 0 ≤ k.toReal := ENNReal.toReal_nonneg
    have hne : t + k.toReal ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => s / (s + k.toReal))
        ((1 * (t + k.toReal) - t * 1) / (t + k.toReal) ^ 2) t :=
      (hasDerivAt_id t).div ((hasDerivAt_id t).add_const _) hne
    have h2 : prec k =ᶠ[nhds t] fun s : ℝ => s / (s + k.toReal) := by
      filter_upwards [lt_mem_nhds ht] with s hs using prec_of_ne_top hk hs.le
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [prec_of_ne_top hk ht.le]
    field_simp

theorem continuousAt_prec (k : ℝ≥0∞) {t : ℝ} (ht : 0 < t) : ContinuousAt (prec k) t :=
  (hasDerivAt_prec k ht).continuousAt

end AvgPrec
