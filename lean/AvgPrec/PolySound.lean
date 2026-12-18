import AvgPrec.Poly

/-!
# Soundness of the checker for three variables, and calculus for table polynomials
-/

namespace AvgPrec

/-- environment for three levels: level 0 is the innermost list -/
def mkEnv (y0 y1 y2 z0 z1 z2 : ℝ) (d : ℕ × ℕ × ℕ) : Env :=
  ⟨fun i => if i = 0 then y0 else if i = 1 then y1 else y2,
   fun i => if i = 0 then z0 else if i = 1 then z1 else z2,
   fun i => if i = 0 then d.2.2 else if i = 1 then d.2.1 else d.1⟩

/-- ordinary evaluation point: outer, middle, inner variable -/
def aff (v2 v1 v0 : ℝ) : Env := mkEnv v0 v1 v2 1 1 1 (0, 0, 0)

theorem aff_z (v2 v1 v0 : ℝ) : ∀ i, (aff v2 v1 v0).z i = 1 := by
  intro i; simp only [aff, mkEnv]; split_ifs <;> rfl

theorem ev_nil {α : Type} [Ops α] (E : Env) : Ops.ev E ([] : List α) = 0 := rfl
theorem ev_int (E : Env) (c : ℤ) : Ops.ev E c = (c : ℝ) := rfl

theorem shapeOk_iff {n : ℕ × ℕ × ℕ} {F : P3} : shapeOk n F = true ↔
    F.length = n.1 + 1 ∧ ∀ a ∈ F, a.length = n.2.1 + 1 ∧ ∀ b ∈ a, b.length = n.2.2 + 1 := by
  simp [shapeOk, List.all_eq_true]

section axes
variable (k : ℤ) (n : ℕ × ℕ × ℕ) (F : P3) (y0 y1 y2 z0 z1 z2 v : ℝ)

theorem ax0B (hF : F.length = n.1 + 1) (h : k * v + y2 = z2) :
    Ops.ev (mkEnv y0 y1 y2 z0 z1 v n) (opB k F) = Ops.ev (mkEnv y0 y1 y2 z0 z1 z2 n) F :=
  ev_opB k (mkEnv y0 y1 y2 z0 z1 z2 n) _ F hF rfl rfl h
    (fun i hi => by have hi' : i < 2 := hi; interval_cases i <;> simp [mkEnv])

theorem ax0A (hF : F.length = n.1 + 1) (h : k * v + z2 = y2) :
    Ops.ev (mkEnv y0 y1 v z0 z1 z2 n) (opA k F) = Ops.ev (mkEnv y0 y1 y2 z0 z1 z2 n) F :=
  ev_opA k (mkEnv y0 y1 y2 z0 z1 z2 n) _ F hF rfl rfl h
    (fun i hi => by have hi' : i < 2 := hi; interval_cases i <;> simp [mkEnv])

theorem ax1B (hF : ∀ a ∈ F, a.length = n.2.1 + 1) (h : k * v + y1 = z1) :
    Ops.ev (mkEnv y0 y1 y2 z0 v z2 n) (F.map (opB k)) = Ops.ev (mkEnv y0 y1 y2 z0 z1 z2 n) F :=
  ev_map _ (mkEnv y0 y1 y2 z0 z1 z2 n) _ F rfl rfl rfl fun a ha =>
    ev_opB k (mkEnv y0 y1 y2 z0 z1 z2 n) _ a (hF a ha) rfl rfl h
      (fun i hi => by have hi' : i < 1 := hi; interval_cases i; simp [mkEnv])

theorem ax1A (hF : ∀ a ∈ F, a.length = n.2.1 + 1) (h : k * v + z1 = y1) :
    Ops.ev (mkEnv y0 v y2 z0 z1 z2 n) (F.map (opA k)) = Ops.ev (mkEnv y0 y1 y2 z0 z1 z2 n) F :=
  ev_map _ (mkEnv y0 y1 y2 z0 z1 z2 n) _ F rfl rfl rfl fun a ha =>
    ev_opA k (mkEnv y0 y1 y2 z0 z1 z2 n) _ a (hF a ha) rfl rfl h
      (fun i hi => by have hi' : i < 1 := hi; interval_cases i; simp [mkEnv])

theorem ax2B (hF : ∀ a ∈ F, ∀ b ∈ a, b.length = n.2.2 + 1) (h : k * v + y0 = z0) :
    Ops.ev (mkEnv y0 y1 y2 v z1 z2 n) (F.map fun a => a.map (opB k)) =
      Ops.ev (mkEnv y0 y1 y2 z0 z1 z2 n) F :=
  ev_map _ (mkEnv y0 y1 y2 z0 z1 z2 n) _ F rfl rfl rfl fun a ha =>
    ev_map _ (mkEnv y0 y1 y2 z0 z1 z2 n) _ a rfl rfl rfl fun b hb =>
      ev_opB k (mkEnv y0 y1 y2 z0 z1 z2 n) _ b (hF a ha b hb) rfl rfl h
        (fun i hi => absurd (show i < 0 from hi) (Nat.not_lt_zero i))

theorem ax2A (hF : ∀ a ∈ F, ∀ b ∈ a, b.length = n.2.2 + 1) (h : k * v + z0 = y0) :
    Ops.ev (mkEnv v y1 y2 z0 z1 z2 n) (F.map fun a => a.map (opA k)) =
      Ops.ev (mkEnv y0 y1 y2 z0 z1 z2 n) F :=
  ev_map _ (mkEnv y0 y1 y2 z0 z1 z2 n) _ F rfl rfl rfl fun a ha =>
    ev_map _ (mkEnv y0 y1 y2 z0 z1 z2 n) _ a rfl rfl rfl fun b hb =>
      ev_opA k (mkEnv y0 y1 y2 z0 z1 z2 n) _ b (hF a ha b hb) rfl rfl h
        (fun i hi => absurd (show i < 0 from hi) (Nat.not_lt_zero i))

end axes

theorem mkEnv_nonneg {y0 y1 y2 z0 z1 z2 : ℝ} (n : ℕ × ℕ × ℕ) (h0 : 0 ≤ y0) (h1 : 0 ≤ y1)
    (h2 : 0 ≤ y2) (k0 : 0 ≤ z0) (k1 : 0 ≤ z1) (k2 : 0 ≤ z2) :
    (∀ i, 0 ≤ (mkEnv y0 y1 y2 z0 z1 z2 n).y i) ∧ (∀ i, 0 ≤ (mkEnv y0 y1 y2 z0 z1 z2 n).z i) := by
  constructor <;> intro i <;> simp only [mkEnv] <;> split_ifs <;> assumption

/-- a form accepted by `check` is nonnegative on the nonnegative orthant -/
theorem check_sound (n : ℕ × ℕ × ℕ) : ∀ (t : Tree) (F : P3), check n t F = true →
    ∀ y0 y1 y2 z0 z1 z2 : ℝ, 0 ≤ y0 → 0 ≤ y1 → 0 ≤ y2 → 0 ≤ z0 → 0 ≤ z1 → 0 ≤ z2 →
    0 ≤ Ops.ev (mkEnv y0 y1 y2 z0 z1 z2 n) F := by
  intro t
  induction t with
  | L =>
    intro F h y0 y1 y2 z0 z1 z2 h0 h1 h2 k0 k1 k2
    obtain ⟨hy, hz⟩ := mkEnv_nonneg n h0 h1 h2 k0 k1 k2
    exact Laws.ev_nonneg _ hy hz F h
  | S0 l r ihl ihr =>
    intro F h y0 y1 y2 z0 z1 z2 h0 h1 h2 k0 k1 k2
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hl⟩, hr⟩ := h
    obtain ⟨hlen, hin⟩ := shapeOk_iff.mp hs
    rcases le_total y2 z2 with hc | hc
    · have := ihl _ hl y0 y1 y2 z0 z1 ((z2 - y2) / 2) h0 h1 h2 k0 k1 (by linarith)
      rwa [ax0B 2 n F y0 y1 y2 z0 z1 z2 _ hlen (by push_cast; ring)] at this
    · have := ihr _ hr y0 y1 ((y2 - z2) / 2) z0 z1 z2 h0 h1 (by linarith) k0 k1 k2
      rwa [ax0A 2 n F y0 y1 y2 z0 z1 z2 _ hlen (by push_cast; ring)] at this
  | S1 l r ihl ihr =>
    intro F h y0 y1 y2 z0 z1 z2 h0 h1 h2 k0 k1 k2
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hl⟩, hr⟩ := h
    obtain ⟨hlen, hin⟩ := shapeOk_iff.mp hs
    rcases le_total y1 z1 with hc | hc
    · have := ihl _ hl y0 y1 y2 z0 ((z1 - y1) / 2) z2 h0 h1 h2 k0 (by linarith) k2
      rwa [ax1B 2 n F y0 y1 y2 z0 z1 z2 _ (fun a ha => (hin a ha).1) (by push_cast; ring)] at this
    · have := ihr _ hr y0 ((y1 - z1) / 2) y2 z0 z1 z2 h0 (by linarith) h2 k0 k1 k2
      rwa [ax1A 2 n F y0 y1 y2 z0 z1 z2 _ (fun a ha => (hin a ha).1) (by push_cast; ring)] at this
  | S2 l r ihl ihr =>
    intro F h y0 y1 y2 z0 z1 z2 h0 h1 h2 k0 k1 k2
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hl⟩, hr⟩ := h
    obtain ⟨hlen, hin⟩ := shapeOk_iff.mp hs
    rcases le_total y0 z0 with hc | hc
    · have := ihl _ hl y0 y1 y2 ((z0 - y0) / 2) z1 z2 h0 h1 h2 (by linarith) k1 k2
      rwa [ax2B 2 n F y0 y1 y2 z0 z1 z2 _ (fun a ha => (hin a ha).2) (by push_cast; ring)] at this
    · have := ihr _ hr ((y0 - z0) / 2) y1 y2 z0 z1 z2 (by linarith) h1 h2 k0 k1 k2
      rwa [ax2A 2 n F y0 y1 y2 z0 z1 z2 _ (fun a ha => (hin a ha).2) (by push_cast; ring)] at this

theorem ev_toForm (n : ℕ × ℕ × ℕ) (P : P3) (hs : shapeOk n P = true) (x l m : ℝ) :
    Ops.ev (mkEnv m l x (1 - m) (1 - l) (1 - x) n) (toForm P) = Ops.ev (mkEnv m l x 1 1 1 n) P := by
  obtain ⟨hlen, hin⟩ := shapeOk_iff.mp hs
  unfold toForm
  rw [ax0B 1 n _ m l x (1 - m) (1 - l) 1 (1 - x) (by simpa using hlen) (by push_cast; ring),
    ax1B 1 n _ m l x (1 - m) 1 1 (1 - l) ?_ (by push_cast; ring),
    ax2B 1 n P m l x 1 1 1 (1 - m) (fun a ha => (hin a ha).2) (by push_cast; ring)]
  intro a ha
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  simpa using (hin a0 ha0).1

theorem ev_pad3 (E : Env) (n : ℕ × ℕ × ℕ) (P : P3) : Ops.ev E (pad3 n P) = Ops.ev E P := by
  unfold pad3
  rw [ev_map _ E E _ rfl rfl rfl (fun a _ => ?_), ev_padTo]
  rw [ev_map _ E E _ rfl rfl rfl (fun b _ => ev_padTo E _ b), ev_padTo]

/-- **Soundness of the checker**: an accepted polynomial is nonnegative on the unit cube. -/
theorem checkPoly_sound (n : ℕ × ℕ × ℕ) (t : Tree) (P : P3) (h : checkPoly n t P = true)
    {x l m : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ Ops.ev (aff x l m) P := by
  simp only [checkPoly, Bool.and_eq_true] at h
  have h1 := check_sound n t _ h.2 m l x (1 - m) (1 - l) (1 - x) hm0 hl0 hx0 (by linarith)
    (by linarith) (by linarith)
  rw [ev_toForm n _ h.1, ev_pad3] at h1
  have hz : ∀ i, (mkEnv m l x 1 1 1 n).z i = 1 := by
    intro i; simp only [mkEnv]; split_ifs <;> rfl
  rwa [Laws.ev_affine (aff x l m) (mkEnv m l x 1 1 1 n) (aff_z x l m) hz (fun i => rfl)]

/-! ## ordinary polynomials: constants, variables, composition -/

theorem ev_const3 (E : Env) (hz : ∀ i, E.z i = 1) (c : ℤ) : Ops.ev E (const3 c) = c := by
  simp [const3, ev_cons E hz, ev_nil, ev_int]

theorem ev_vX (x l m : ℝ) : Ops.ev (aff x l m) vX = x := by
  simp [vX, ev_cons _ (aff_z x l m), ev_nil, ev_int]; rfl

theorem ev_vL (x l m : ℝ) : Ops.ev (aff x l m) vL = l := by
  simp [vL, ev_cons _ (aff_z x l m), ev_nil, ev_int]; rfl

theorem ev_vM (x l m : ℝ) : Ops.ev (aff x l m) vM = m := by
  simp [vM, ev_cons _ (aff_z x l m), ev_nil, ev_int]; rfl

section comp
variable (E : Env) (hz : ∀ i, E.z i = 1) (X W R : P3)
include hz

theorem ev_comp1 (v2 v1 : ℝ) : ∀ l : P1,
    Ops.ev E (comp1 R l) = Ops.ev (aff v2 v1 (Ops.ev E R)) l
  | [] => rfl
  | c :: cs => by
    rw [comp1, Laws.ev_add, Laws.ev_mul E hz, ev_comp1 v2 v1 cs, ev_const3 E hz,
      ev_cons _ (aff_z _ _ _)]; rfl

theorem ev_comp2 (v2 : ℝ) : ∀ l : P2,
    Ops.ev E (comp2 W R l) = Ops.ev (aff v2 (Ops.ev E W) (Ops.ev E R)) l
  | [] => rfl
  | c :: cs => by
    rw [comp2, Laws.ev_add, Laws.ev_mul E hz, ev_comp2 v2 cs, ev_comp1 E hz R v2 (Ops.ev E W),
      ev_cons _ (aff_z _ _ _)]; rfl

theorem ev_comp3 : ∀ l : P3,
    Ops.ev E (comp3 X W R l) = Ops.ev (aff (Ops.ev E X) (Ops.ev E W) (Ops.ev E R)) l
  | [] => rfl
  | c :: cs => by
    rw [comp3, Laws.ev_add, Laws.ev_mul E hz, ev_comp3 cs, ev_comp2 E hz W R (Ops.ev E X),
      ev_cons _ (aff_z _ _ _)]; rfl

end comp

/-! ## derivatives along a path, and continuity -/

theorem ev_lder {α : Type} [Ops α] [Laws α] (E : Env) (hz : ∀ i, E.z i = 1) (c : α) (cs : List α) :
    Ops.ev E (lder (c :: cs)) = Ops.ev E cs + E.y (Ops.lvl α) * Ops.ev E (lder cs) := by
  show Ops.ev E (Ops.add cs (lshift (lder cs))) = _
  rw [Laws.ev_add, ev_lshift E hz]

section deriv
variable (X W R : ℝ → ℝ) (X' W' R' t0 : ℝ)

theorem hasDerivAt_ev1 (hR : HasDerivAt R R' t0) : ∀ l : P1,
    HasDerivAt (fun t => Ops.ev (aff (X t) (W t) (R t)) l)
      (Ops.ev (aff (X t0) (W t0) (R t0)) (lder l) * R') t0
  | [] => by simpa [ev_nil, lder] using hasDerivAt_const t0 (0:ℝ)
  | c :: cs => by
    have key : (fun t => Ops.ev (aff (X t) (W t) (R t)) (c :: cs)) =
        fun t => (c:ℝ) + R t * Ops.ev (aff (X t) (W t) (R t)) cs :=
      funext fun t => by rw [ev_cons _ (aff_z _ _ _)]; rfl
    rw [key, ev_lder _ (aff_z _ _ _)]
    convert (hasDerivAt_const t0 (c:ℝ)).add (hR.mul (hasDerivAt_ev1 hR cs)) using 1
    show (_ + R t0 * _) * _ = _
    ring

theorem hasDerivAt_ev2 (hW : HasDerivAt W W' t0) (hR : HasDerivAt R R' t0) : ∀ l : P2,
    HasDerivAt (fun t => Ops.ev (aff (X t) (W t) (R t)) l)
      (Ops.ev (aff (X t0) (W t0) (R t0)) (lder l) * W' +
        Ops.ev (aff (X t0) (W t0) (R t0)) (l.map lder) * R') t0
  | [] => by simpa [ev_nil, lder] using hasDerivAt_const t0 (0:ℝ)
  | c :: cs => by
    have key : (fun t => Ops.ev (aff (X t) (W t) (R t)) (c :: cs)) =
        fun t => Ops.ev (aff (X t) (W t) (R t)) c + W t * Ops.ev (aff (X t) (W t) (R t)) cs :=
      funext fun t => by rw [ev_cons _ (aff_z _ _ _)]; rfl
    rw [key, ev_lder _ (aff_z _ _ _), List.map_cons, ev_cons _ (aff_z _ _ _)]
    convert (hasDerivAt_ev1 X W R R' t0 hR c).add (hW.mul (hasDerivAt_ev2 hW hR cs)) using 1
    show (_ + W t0 * _) * _ + (_ + W t0 * _) * _ = _
    ring

theorem hasDerivAt_ev3 (hX : HasDerivAt X X' t0) (hW : HasDerivAt W W' t0)
    (hR : HasDerivAt R R' t0) : ∀ l : P3,
    HasDerivAt (fun t => Ops.ev (aff (X t) (W t) (R t)) l)
      (Ops.ev (aff (X t0) (W t0) (R t0)) (lder l) * X' +
        Ops.ev (aff (X t0) (W t0) (R t0)) (l.map lder) * W' +
        Ops.ev (aff (X t0) (W t0) (R t0)) (l.map fun a => a.map lder) * R') t0
  | [] => by simpa [ev_nil, lder] using hasDerivAt_const t0 (0:ℝ)
  | c :: cs => by
    have key : (fun t => Ops.ev (aff (X t) (W t) (R t)) (c :: cs)) =
        fun t => Ops.ev (aff (X t) (W t) (R t)) c + X t * Ops.ev (aff (X t) (W t) (R t)) cs :=
      funext fun t => by rw [ev_cons _ (aff_z _ _ _)]; rfl
    rw [key, ev_lder _ (aff_z _ _ _), List.map_cons, List.map_cons, ev_cons _ (aff_z _ _ _),
      ev_cons _ (aff_z _ _ _)]
    convert (hasDerivAt_ev2 X W R W' R' t0 hW hR c).add (hX.mul (hasDerivAt_ev3 hX hW hR cs)) using 1
    show (_ + X t0 * _) * _ + (_ + X t0 * _) * _ + (_ + X t0 * _) * _ = _
    ring

end deriv

theorem continuous_ev1 : ∀ l : P1, Continuous fun p : ℝ × ℝ × ℝ => Ops.ev (aff p.1 p.2.1 p.2.2) l
  | [] => by simpa [ev_nil] using continuous_const
  | c :: cs => by
    have key : (fun p : ℝ × ℝ × ℝ => Ops.ev (aff p.1 p.2.1 p.2.2) (c :: cs)) =
        fun p => (c:ℝ) + p.2.2 * Ops.ev (aff p.1 p.2.1 p.2.2) cs :=
      funext fun p => by rw [ev_cons _ (aff_z _ _ _)]; rfl
    rw [key]
    exact continuous_const.add ((continuous_snd.comp continuous_snd).mul (continuous_ev1 cs))

theorem continuous_ev2 : ∀ l : P2, Continuous fun p : ℝ × ℝ × ℝ => Ops.ev (aff p.1 p.2.1 p.2.2) l
  | [] => by simpa [ev_nil] using continuous_const
  | c :: cs => by
    have key : (fun p : ℝ × ℝ × ℝ => Ops.ev (aff p.1 p.2.1 p.2.2) (c :: cs)) =
        fun p => Ops.ev (aff p.1 p.2.1 p.2.2) c + p.2.1 * Ops.ev (aff p.1 p.2.1 p.2.2) cs :=
      funext fun p => by rw [ev_cons _ (aff_z _ _ _)]; rfl
    rw [key]
    exact (continuous_ev1 c).add ((continuous_fst.comp continuous_snd).mul (continuous_ev2 cs))

theorem continuous_ev3 : ∀ l : P3, Continuous fun p : ℝ × ℝ × ℝ => Ops.ev (aff p.1 p.2.1 p.2.2) l
  | [] => by simpa [ev_nil] using continuous_const
  | c :: cs => by
    have key : (fun p : ℝ × ℝ × ℝ => Ops.ev (aff p.1 p.2.1 p.2.2) (c :: cs)) =
        fun p => Ops.ev (aff p.1 p.2.1 p.2.2) c + p.1 * Ops.ev (aff p.1 p.2.1 p.2.2) cs :=
      funext fun p => by rw [ev_cons _ (aff_z _ _ _)]; rfl
    rw [key]
    exact (continuous_ev2 c).add (continuous_fst.mul (continuous_ev3 cs))

end AvgPrec
