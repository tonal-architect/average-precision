import Mathlib

/-!
# Reflective polynomial arithmetic and a Bernstein-subdivision checker

Polynomials in three variables with integer coefficients are nested lists `List (List (List ℤ))`.
The same nested lists are read in two ways, both given by `Ops.ev` with an environment `Env`:

* as ordinary polynomials (all `z = 1`), with verified `add`, `mul`;
* as forms `∑ c_ijk y₂^i z₂^(n₂-i) y₁^j z₁^(n₁-j) y₀^k z₀^(n₀-k)`, for the positivity test:
  a form with nonnegative coefficients is nonnegative for nonnegative `y, z`, and a form can be
  split in two along an axis (`y ≤ z` or `z ≤ y`).

Everything here is evaluated by the Lean kernel (`decide +kernel`), not by compiled code.
-/

namespace AvgPrec
set_option linter.unusedSectionVars false

/-- values of the variables and degrees, by level -/
structure Env where
  y : ℕ → ℝ
  z : ℕ → ℝ
  deg : ℕ → ℕ

/-- `∑_j f(l_j) y^(i+j) z^(n-(i+j))` -/
def homD {α : Type} (n : ℕ) (y z : ℝ) (f : α → ℝ) : ℕ → List α → ℝ
  | _, [] => 0
  | i, c :: cs => f c * y ^ i * z ^ (n - i) + homD n y z f (i + 1) cs

/-- computable coefficient operations, with their meaning `ev` -/
class Ops (α : Type) where
  lvl : ℕ
  zero : α
  add : α → α → α
  scl : ℤ → α → α
  mul : α → α → α
  nonneg : α → Bool
  ev : Env → α → ℝ

instance : Ops ℤ where
  lvl := 0
  zero := 0
  add a b := a + b
  scl k a := k * a
  mul a b := a * b
  nonneg c := decide (0 ≤ c)
  ev _ c := (c : ℝ)

section lists
variable {α : Type} [Ops α]

def ladd : List α → List α → List α
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => Ops.add a b :: ladd as bs

/-- multiply by the variable -/
def lshift : List α → List α
  | [] => []
  | a :: as => Ops.zero :: a :: as

def lmul : List α → List α → List α
  | [], _ => []
  | a :: as, q => ladd (q.map (Ops.mul a)) (lshift (lmul as q))

instance : Ops (List α) where
  lvl := Ops.lvl α + 1
  zero := []
  add := ladd
  scl k := List.map (Ops.scl k)
  mul := lmul
  nonneg l := l.all Ops.nonneg
  ev E l := homD (E.deg (Ops.lvl α)) (E.y (Ops.lvl α)) (E.z (Ops.lvl α)) (Ops.ev E) 0 l

/-- helper for `mulLin` -/
def mulLinAux (k : ℤ) : α → List α → List α
  | p, [] => [Ops.scl k p]
  | p, g :: gs => Ops.add g (Ops.scl k p) :: mulLinAux k g gs

/-- multiply a form by `k y + z` -/
def mulLin (k : ℤ) : List α → List α
  | [] => []
  | g :: gs => g :: mulLinAux k g gs

def addHead (c : α) : List α → List α
  | [] => [c]
  | h :: t => Ops.add c h :: t

/-- substitute `y ← k y + z` -/
def opA (k : ℤ) : List α → List α
  | [] => []
  | c :: cs => addHead c (mulLin k (opA k cs))

/-- substitute `z ← k z + y` -/
def opB (k : ℤ) (l : List α) : List α := (opA k l.reverse).reverse

/-- append zeros up to length `N` -/
def padTo : ℕ → List α → List α
  | 0, l => l
  | N + 1, [] => Ops.zero :: padTo N []
  | N + 1, a :: as => a :: padTo N as

end lists

abbrev P1 := List ℤ
abbrev P2 := List P1
abbrev P3 := List P2

def pad3 (n : ℕ × ℕ × ℕ) (P : P3) : P3 :=
  (padTo (n.1 + 1) P).map fun a => (padTo (n.2.1 + 1) a).map (padTo (n.2.2 + 1))

def shapeOk (n : ℕ × ℕ × ℕ) (F : P3) : Bool :=
  F.length == n.1 + 1 && F.all fun a => a.length == n.2.1 + 1 && a.all fun b => b.length == n.2.2 + 1

/-- power basis (padded) to the form basis: `z ← z + y` on every axis, innermost first -/
def toForm (P : P3) : P3 := opB 1 ((P.map fun a => a.map (opB 1)).map (opB 1))

/-- subdivision hints -/
inductive Tree where
  | L : Tree
  | S0 : Tree → Tree → Tree
  | S1 : Tree → Tree → Tree
  | S2 : Tree → Tree → Tree

def check (n : ℕ × ℕ × ℕ) : Tree → P3 → Bool
  | .L, F => Ops.nonneg F
  | .S0 l r, F => shapeOk n F && check n l (opB 2 F) && check n r (opA 2 F)
  | .S1 l r, F => shapeOk n F && check n l (F.map (opB 2)) && check n r (F.map (opA 2))
  | .S2 l r, F => shapeOk n F && check n l (F.map fun a => a.map (opB 2)) && check n r (F.map fun a => a.map (opA 2))

/-- the full test for a polynomial in power basis -/
def checkPoly (n : ℕ × ℕ × ℕ) (t : Tree) (P : P3) : Bool :=
  shapeOk n (pad3 n P) && check n t (toForm (pad3 n P))


/-! ## Meaning of the operations -/

section homD
variable {α : Type} {n : ℕ} {y z : ℝ} {f : α → ℝ}

theorem homD_congr {g : α → ℝ} : ∀ (l : List α) (i : ℕ), (∀ a ∈ l, f a = g a) →
    homD n y z f i l = homD n y z g i l
  | [], _, _ => rfl
  | c :: cs, i, h => by
    simp only [homD]
    rw [h c (by simp), homD_congr cs (i + 1) (fun a ha => h a (by simp [ha]))]

theorem homD_map {β : Type} (g : β → α) : ∀ (l : List β) (i : ℕ),
    homD n y z f i (l.map g) = homD n y z (fun b => f (g b)) i l
  | [], _ => rfl
  | c :: cs, i => by simp only [List.map, homD]; rw [homD_map g cs (i + 1)]

theorem homD_nonneg (hy : 0 ≤ y) (hz : 0 ≤ z) : ∀ (l : List α) (i : ℕ), (∀ a ∈ l, 0 ≤ f a) →
    0 ≤ homD n y z f i l
  | [], _, _ => le_refl _
  | c :: cs, i, h => by
    simp only [homD]
    have h1 := h c (by simp)
    have h2 := homD_nonneg hy hz cs (i + 1) (fun a ha => h a (by simp [ha]))
    positivity

theorem homD_succ : ∀ (l : List α) (i : ℕ),
    homD (n + 1) y z f (i + 1) l = y * homD n y z f i l
  | [], _ => by simp [homD]
  | c :: cs, i => by
    simp only [homD]
    rw [homD_succ cs (i + 1), Nat.add_sub_add_right]; ring

theorem homD_one_succ : ∀ (l : List α) (i : ℕ),
    homD n y 1 f (i + 1) l = y * homD n y 1 f i l
  | [], _ => by simp [homD]
  | c :: cs, i => by
    simp only [homD]
    rw [homD_one_succ cs (i + 1)]; simp only [one_pow]; ring

theorem homD_one_deg (n' : ℕ) : ∀ (l : List α) (i : ℕ),
    homD n y 1 f i l = homD n' y 1 f i l
  | [], _ => rfl
  | c :: cs, i => by simp only [homD, one_pow]; rw [homD_one_deg n' cs (i + 1)]

theorem homD_lift : ∀ (l : List α) (i : ℕ), i + l.length ≤ n + 1 →
    homD (n + 1) y z f i l = z * homD n y z f i l
  | [], _, _ => by simp [homD]
  | c :: cs, i, h => by
    simp only [homD]
    simp only [List.length_cons] at h
    have e : n + 1 - i = (n - i) + 1 := by omega
    rw [homD_lift cs (i + 1) (by omega), e]; ring

theorem homD_append (c : α) : ∀ (l : List α) (i : ℕ),
    homD n y z f i (l ++ [c]) =
      homD n y z f i l + f c * y ^ (i + l.length) * z ^ (n - (i + l.length))
  | [], i => by simp [homD]
  | d :: ds, i => by
    simp only [List.cons_append, homD, List.length_cons]
    rw [homD_append c ds (i + 1)]
    have : i + 1 + ds.length = i + (ds.length + 1) := by omega
    rw [this]; ring

theorem homD_reverse : ∀ (l : List α) (n : ℕ) (y z : ℝ), l.length = n + 1 →
    homD n y z f 0 l.reverse = homD n z y f 0 l
  | [], _, _, _, h => by simp at h
  | c :: cs, n, y, z, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.reverse_cons, homD_append]
    simp only [homD, List.length_reverse, Nat.zero_add, h, Nat.sub_self, pow_zero, mul_one,
      Nat.sub_zero]
    suffices hs : homD n y z f 0 cs.reverse = homD n z y f 1 cs by rw [hs]; ring
    cases n with
    | zero =>
      have : cs = [] := List.length_eq_zero_iff.mp h
      subst this; rfl
    | succ m =>
      rw [homD_lift _ _ (by simp [h]), homD_reverse cs m y z h, homD_succ]
termination_by l => l.length

end homD

section listops
variable {α : Type} [Ops α] {n : ℕ} {y z : ℝ} {f : α → ℝ}

theorem homD_ladd (hadd : ∀ a b, f (Ops.add a b) = f a + f b) : ∀ (a b : List α) (i : ℕ),
    homD n y z f i (ladd a b) = homD n y z f i a + homD n y z f i b
  | [], b, i => by simp [ladd, homD]
  | a :: as, [], i => by simp [ladd, homD]
  | a :: as, b :: bs, i => by
    simp only [ladd, homD]
    rw [homD_ladd hadd as bs (i + 1), hadd]; ring

theorem homD_scl (k : ℤ) (hscl : ∀ a, f (Ops.scl k a) = k * f a) : ∀ (l : List α) (i : ℕ),
    homD n y z f i (l.map (Ops.scl k)) = k * homD n y z f i l
  | [], _ => by simp [homD]
  | c :: cs, i => by
    simp only [List.map, homD]
    rw [homD_scl k hscl cs (i + 1), hscl]; ring

theorem homD_mulc (a : α) (hmul : ∀ b, f (Ops.mul a b) = f a * f b) : ∀ (l : List α) (i : ℕ),
    homD n y z f i (l.map (Ops.mul a)) = f a * homD n y z f i l
  | [], _ => by simp [homD]
  | c :: cs, i => by
    simp only [List.map, homD]
    rw [homD_mulc a hmul cs (i + 1), hmul]; ring

theorem homD_lshift (hzero : f Ops.zero = 0) (l : List α) (i : ℕ) :
    homD n y 1 f i (lshift l) = y * homD n y 1 f i l := by
  cases l with
  | nil => simp [lshift, homD]
  | cons a as =>
    show homD n y 1 f i (Ops.zero :: a :: as) = _
    rw [homD, hzero, homD_one_succ]; ring

theorem homD_lmul (hzero : f Ops.zero = 0) (hadd : ∀ a b, f (Ops.add a b) = f a + f b)
    (hmul : ∀ a b, f (Ops.mul a b) = f a * f b) : ∀ (a q : List α),
    homD n y 1 f 0 (lmul a q) = homD n y 1 f 0 a * homD n y 1 f 0 q
  | [], q => by simp [lmul, homD]
  | a :: as, q => by
    simp only [lmul]
    rw [homD_ladd hadd, homD_mulc a (hmul a), homD_lshift hzero, homD_lmul hzero hadd hmul as q]
    simp only [homD, pow_zero, mul_one, one_pow]
    rw [homD_one_succ]; ring

theorem homD_padTo (hzero : f Ops.zero = 0) : ∀ (N : ℕ) (l : List α) (i : ℕ),
    homD n y z f i (padTo N l) = homD n y z f i l
  | 0, l, i => by simp [padTo]
  | N + 1, [], i => by simp [padTo, homD, hzero, homD_padTo hzero N [] (i + 1)]
  | N + 1, a :: as, i => by simp [padTo, homD, homD_padTo hzero N as (i + 1)]

theorem length_padTo : ∀ (N : ℕ) (l : List α), l.length ≤ N → (padTo N l).length = N
  | 0, l, h => by simpa [padTo] using h
  | N + 1, [], _ => by simp [padTo, length_padTo N [] (Nat.zero_le _)]
  | N + 1, a :: as, h => by
    simp only [List.length_cons] at h
    simp [padTo, length_padTo N as (by omega)]

theorem homD_mulLinAux (k : ℤ) (hadd : ∀ a b, f (Ops.add a b) = f a + f b)
    (hscl : ∀ a, f (Ops.scl k a) = k * f a) : ∀ (gs : List α) (p : α) (i : ℕ),
    i + 1 + gs.length ≤ n + 1 →
    homD (n + 1) y z f (i + 1) (mulLinAux k p gs) =
      k * f p * y ^ (i + 1) * z ^ (n - i) + (k * y + z) * homD n y z f (i + 1) gs
  | [], p, i, _ => by
    simp only [mulLinAux, homD, hscl, Nat.add_sub_add_right]; ring
  | g :: gs, p, i, h => by
    simp only [List.length_cons] at h
    simp only [mulLinAux, homD, hadd, hscl, Nat.add_sub_add_right]
    rw [homD_mulLinAux k hadd hscl gs g (i + 1) (by omega)]
    have e : n - i = (n - (i + 1)) + 1 := by omega
    rw [e]; ring

theorem homD_mulLin (k : ℤ) (hadd : ∀ a b, f (Ops.add a b) = f a + f b)
    (hscl : ∀ a, f (Ops.scl k a) = k * f a) (l : List α) (i : ℕ) (h : i + l.length ≤ n + 1) :
    homD (n + 1) y z f i (mulLin k l) = (k * y + z) * homD n y z f i l := by
  cases l with
  | nil => simp [mulLin, homD]
  | cons g gs =>
    simp only [List.length_cons] at h
    simp only [mulLin, homD]
    have e : n + 1 - i = (n - i) + 1 := by omega
    rw [homD_mulLinAux k hadd hscl gs g i (by omega), e]; ring

theorem homD_addHead (hadd : ∀ a b, f (Ops.add a b) = f a + f b) (c : α) (l : List α) :
    homD n y z f 0 (addHead c l) = f c * z ^ n + homD n y z f 0 l := by
  cases l with
  | nil => simp [addHead, homD]
  | cons h t => simp only [addHead, homD, hadd, Nat.sub_zero]; ring

theorem length_mulLinAux (k : ℤ) : ∀ (gs : List α) (p : α), (mulLinAux k p gs).length = gs.length + 1
  | [], _ => rfl
  | g :: gs, _ => by simp [mulLinAux, length_mulLinAux k gs g]

theorem length_opA (k : ℤ) : ∀ l : List α, (opA k l).length = l.length
  | [] => rfl
  | [c] => rfl
  | c :: d :: ds => by
    have h := length_opA k (d :: ds)
    simp only [opA] at h ⊢
    generalize addHead d (mulLin k (opA k ds)) = q at h ⊢
    cases q with
    | nil => simp at h
    | cons g gs => simp only [List.length_cons] at h; simp [mulLin, addHead, length_mulLinAux, h]

theorem length_opB (k : ℤ) (l : List α) : (opB k l).length = l.length := by
  simp [opB, length_opA]

theorem homD_opA (k : ℤ) (hadd : ∀ a b, f (Ops.add a b) = f a + f b)
    (hscl : ∀ a, f (Ops.scl k a) = k * f a) : ∀ (l : List α) (n : ℕ), l.length = n + 1 →
    homD n y z f 0 (opA k l) = homD n (k * y + z) z f 0 l
  | [], _, h => by simp at h
  | [c], n, h => by
    simp only [List.length_cons, List.length_nil] at h
    have : n = 0 := by omega
    subst this
    simp [opA, mulLin, addHead, homD]
  | c :: d :: ds, n, h => by
    simp only [List.length_cons] at h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ih := homD_opA k hadd hscl (d :: ds) m (by simp; omega)
    have hl := length_opA k (d :: ds)
    rw [show opA k (c :: d :: ds) = addHead c (mulLin k (opA k (d :: ds))) from rfl,
      homD_addHead hadd, homD_mulLin k hadd hscl _ _ (by rw [hl]; simp; omega), ih]
    simp only [homD, pow_zero, mul_one, Nat.sub_zero, Nat.zero_add]
    rw [homD_succ]
    simp only [pow_one, Nat.add_sub_cancel]; ring

theorem homD_opB (k : ℤ) (hadd : ∀ a b, f (Ops.add a b) = f a + f b)
    (hscl : ∀ a, f (Ops.scl k a) = k * f a) (l : List α) (n : ℕ) (h : l.length = n + 1) :
    homD n y z f 0 (opB k l) = homD n y (k * z + y) f 0 l := by
  unfold opB
  rw [homD_reverse _ _ _ _ (by rw [length_opA]; simpa using h),
    homD_opA k hadd hscl _ n (by simpa using h), homD_reverse _ _ _ _ h]

end listops

/-- the laws of the coefficient operations -/
class Laws (α : Type) [Ops α] : Prop where
  ev_zero : ∀ E, Ops.ev E (Ops.zero : α) = 0
  ev_add : ∀ E (a b : α), Ops.ev E (Ops.add a b) = Ops.ev E a + Ops.ev E b
  ev_scl : ∀ E (k : ℤ) (a : α), Ops.ev E (Ops.scl k a) = k * Ops.ev E a
  ev_mul : ∀ E : Env, (∀ i, E.z i = 1) → ∀ a b : α, Ops.ev E (Ops.mul a b) = Ops.ev E a * Ops.ev E b
  ev_nonneg : ∀ E : Env, (∀ i, 0 ≤ E.y i) → (∀ i, 0 ≤ E.z i) → ∀ a : α, Ops.nonneg a = true →
    0 ≤ Ops.ev E a
  ev_congr : ∀ E E' : Env, (∀ i < Ops.lvl α, E.y i = E'.y i ∧ E.z i = E'.z i ∧ E.deg i = E'.deg i) →
    ∀ a : α, Ops.ev E a = Ops.ev E' a
  ev_affine : ∀ E E' : Env, (∀ i, E.z i = 1) → (∀ i, E'.z i = 1) → (∀ i, E.y i = E'.y i) →
    ∀ a : α, Ops.ev E a = Ops.ev E' a

instance : Laws ℤ where
  ev_zero _ := by simp [Ops.ev, Ops.zero]
  ev_add _ a b := by simp [Ops.ev, Ops.add]
  ev_scl _ k a := by simp [Ops.ev, Ops.scl]
  ev_mul _ _ a b := by simp [Ops.ev, Ops.mul]
  ev_nonneg _ _ _ a h := by
    have : (0:ℤ) ≤ a := by simpa [Ops.nonneg] using h
    simpa [Ops.ev] using this
  ev_congr _ _ _ _ := rfl
  ev_affine _ _ _ _ _ _ := rfl

theorem ev_list {α : Type} [Ops α] (E : Env) (l : List α) :
    Ops.ev E l = homD (E.deg (Ops.lvl α)) (E.y (Ops.lvl α)) (E.z (Ops.lvl α)) (Ops.ev E) 0 l := rfl

theorem lvl_list {α : Type} [Ops α] : Ops.lvl (List α) = Ops.lvl α + 1 := rfl

instance {α : Type} [Ops α] [Laws α] : Laws (List α) where
  ev_zero E := rfl
  ev_add E a b := homD_ladd (Laws.ev_add E) a b 0
  ev_scl E k a := homD_scl k (Laws.ev_scl E k) a 0
  ev_mul E hz a b := by
    simp only [ev_list, hz]
    exact homD_lmul (Laws.ev_zero E) (Laws.ev_add E) (Laws.ev_mul E hz) a b
  ev_nonneg E hy hz a h := by
    rw [ev_list]
    refine homD_nonneg (hy _) (hz _) a 0 fun c hc => Laws.ev_nonneg E hy hz c ?_
    exact (List.all_eq_true.mp h) c hc
  ev_congr E E' h a := by
    rw [ev_list, ev_list]
    obtain ⟨h1, h2, h3⟩ := h (Ops.lvl α) (by rw [lvl_list]; omega)
    rw [h1, h2, h3]
    exact homD_congr a 0 fun c _ => Laws.ev_congr E E' (fun i hi => h i (by rw [lvl_list]; omega)) c
  ev_affine E E' hz hz' hy a := by
    rw [ev_list, ev_list, hz, hz', hy, homD_one_deg (E'.deg (Ops.lvl α))]
    exact homD_congr a 0 fun c _ => Laws.ev_affine E E' hz hz' hy c

section onelevel
variable {α : Type} [Ops α] [Laws α]

theorem ev_opB (k : ℤ) (E E' : Env) (l : List α) (hlen : l.length = E.deg (Ops.lvl α) + 1)
    (hy : E'.y (Ops.lvl α) = E.y (Ops.lvl α)) (hd : E'.deg (Ops.lvl α) = E.deg (Ops.lvl α))
    (hz : k * E'.z (Ops.lvl α) + E.y (Ops.lvl α) = E.z (Ops.lvl α))
    (hlow : ∀ i < Ops.lvl α, E'.y i = E.y i ∧ E'.z i = E.z i ∧ E'.deg i = E.deg i) :
    Ops.ev E' (opB k l) = Ops.ev E l := by
  rw [ev_list, ev_list, hy, hd, homD_opB k (Laws.ev_add E') (Laws.ev_scl E' k) l _ hlen, hz]
  exact homD_congr l 0 fun c _ => Laws.ev_congr E' E hlow c

theorem ev_opA (k : ℤ) (E E' : Env) (l : List α) (hlen : l.length = E.deg (Ops.lvl α) + 1)
    (hz : E'.z (Ops.lvl α) = E.z (Ops.lvl α)) (hd : E'.deg (Ops.lvl α) = E.deg (Ops.lvl α))
    (hy : k * E'.y (Ops.lvl α) + E.z (Ops.lvl α) = E.y (Ops.lvl α))
    (hlow : ∀ i < Ops.lvl α, E'.y i = E.y i ∧ E'.z i = E.z i ∧ E'.deg i = E.deg i) :
    Ops.ev E' (opA k l) = Ops.ev E l := by
  rw [ev_list, ev_list, hz, hd, homD_opA k (Laws.ev_add E') (Laws.ev_scl E' k) l _ hlen, hy]
  exact homD_congr l 0 fun c _ => Laws.ev_congr E' E hlow c

theorem ev_map (g : α → α) (E E' : Env) (l : List α)
    (hy : E'.y (Ops.lvl α) = E.y (Ops.lvl α)) (hz : E'.z (Ops.lvl α) = E.z (Ops.lvl α))
    (hd : E'.deg (Ops.lvl α) = E.deg (Ops.lvl α)) (h : ∀ a ∈ l, Ops.ev E' (g a) = Ops.ev E a) :
    Ops.ev E' (l.map g) = Ops.ev E l := by
  rw [ev_list, ev_list, hy, hz, hd, homD_map]
  exact homD_congr l 0 h

theorem ev_padTo (E : Env) (N : ℕ) (l : List α) : Ops.ev E (padTo N l) = Ops.ev E l :=
  homD_padTo (Laws.ev_zero E) N l 0

/-- Horner step for ordinary polynomials -/
theorem ev_cons (E : Env) (hz : ∀ i, E.z i = 1) (c : α) (cs : List α) :
    Ops.ev E (c :: cs) = Ops.ev E c + E.y (Ops.lvl α) * Ops.ev E cs := by
  simp only [ev_list, hz, homD, pow_zero, mul_one, one_pow]
  rw [homD_one_succ]

theorem ev_lshift (E : Env) (hz : ∀ i, E.z i = 1) (l : List α) :
    Ops.ev E (lshift l) = E.y (Ops.lvl α) * Ops.ev E l := by
  simp only [ev_list, hz]
  exact homD_lshift (Laws.ev_zero E) l 0

end onelevel

/-! ### composition `U(X, W, R)` of a table with three polynomials -/

def const3 (c : ℤ) : P3 := [[[c]]]

def comp1 (R : P3) : P1 → P3
  | [] => []
  | c :: cs => Ops.add (const3 c) (Ops.mul R (comp1 R cs))

def comp2 (W R : P3) : P2 → P3
  | [] => []
  | p :: ps => Ops.add (comp1 R p) (Ops.mul W (comp2 W R ps))

def comp3 (X W R : P3) : P3 → P3
  | [] => []
  | p :: ps => Ops.add (comp2 W R p) (Ops.mul X (comp3 X W R ps))

/-- formal derivative in the outer variable: `(c + y q)' = q + y q'` -/
def lder {α : Type} [Ops α] : List α → List α
  | [] => []
  | _ :: cs => ladd cs (lshift (lder cs))

def sub3 (a b : P3) : P3 := Ops.add a (Ops.scl (-1) b)

/-- the variables as polynomials: outer `x`, middle `l`, inner `m` -/
def vX : P3 := [[], [[1]]]
def vL : P3 := [[[], [1]]]
def vM : P3 := [[[0, 1]]]


end AvgPrec
