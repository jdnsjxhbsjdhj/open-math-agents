import OMAStatements.S_mo_89915
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_89915 Finset

variable {R : Type} [CommRing R] {N : ℕ}

/-- The vector field with coefficients a. -/
def V (D : Fin N → Derivation ℤ R R) (a : Fin N → R) : Derivation ℤ R R := ∑ l, a l • D l

lemma V_apply (D : Fin N → Derivation ℤ R R) (a : Fin N → R) (f : R) :
    V D a f = ∑ l, a l * D l f := by
  have e : ∀ s : Finset (Fin N), (∑ l ∈ s, a l • D l) f = ∑ l ∈ s, a l * D l f := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [sum_insert hx, sum_insert hx, Derivation.add_apply, ih]; simp
  exact e univ

lemma V_z (D : Fin N → Derivation ℤ R R) (z a : Fin N → R)
    (hz : ∀ i j, D i (z j) = if i = j then 1 else 0) (j : Fin N) : V D a (z j) = a j := by
  simp [V_apply, hz]

lemma coef_anti (z : Fin N → R) (i j : Fin N) : coef z i j = - coef z j i := by
  unfold coef
  rcases lt_trichotomy i j with h | h | h
  · simp only [h, h.not_gt, if_true, if_false]; ring
  · simp [h]
  · simp only [h, h.not_gt, if_true, if_false]; ring

lemma der_bracket (W : Derivation ℤ R R) (D : Fin N → Derivation ℤ R R) (z : Fin N → R)
    (f g : R) : W (bracket D z f g) = ∑ i, ∑ j, (W (coef z i j) * (D i f * D j g) +
      coef z i j * (W (D i f) * D j g) + coef z i j * (D i f * W (D j g))) := by
  unfold bracket
  simp only [map_sum, Derivation.leibniz, smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma V_comm (D : Fin N → Derivation ℤ R R) (a a' : Fin N → R)
    (hc : ∀ i j f, D i (D j f) = D j (D i f))
    (ha : ∀ i j, D i (a j) = if i = j then a' j else 0) (i : Fin N) (f : R) :
    D i (V D a f) = a' i * D i f + V D a (D i f) := by
  simp only [V_apply, map_sum, Derivation.leibniz, smul_eq_mul, ha, sum_add_distrib, hc i]
  simp [mul_comm, add_comm]

lemma lie (D : Fin N → Derivation ℤ R R) (z a a' : Fin N → R)
    (hc : ∀ i j f, D i (D j f) = D j (D i f))
    (ha : ∀ i j, D i (a j) = if i = j then a' j else 0) (f g : R) :
    V D a (bracket D z f g) - bracket D z (V D a f) g - bracket D z f (V D a g) =
      ∑ i, ∑ j, (V D a (coef z i j) - (a' i + a' j) * coef z i j) * (D i f * D j g) := by
  rw [der_bracket]
  unfold bracket
  simp only [V_comm D a a' hc ha, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma V_coef (D : Fin N → Derivation ℤ R R) (z a : Fin N → R)
    (hz : ∀ i j, D i (z j) = if i = j then 1 else 0) (i j : Fin N) :
    V D a (coef z i j) = if i < j then a i * (z i - z j) + z i * (a i - a j)
      else if j < i then a j * (z i - z j) + z j * (a i - a j) else 0 := by
  unfold coef
  split_ifs <;> simp [Derivation.leibniz, V_z D z a hz] <;> ring

lemma wedge (a b F G : Fin N → R) :
    (∑ i, a i * F i) * (∑ i, b i * G i) - (∑ i, b i * F i) * (∑ i, a i * G i) =
      ∑ i, ∑ j, (a i * b j - b i * a j) * (F i * G j) := by
  simp only [sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma vE_eq (D : Fin N → Derivation ℤ R R) (f : R) : vE D f = V D (fun _ => 1) f := by
  simp [vE, V_apply]
lemma vH_eq (D : Fin N → Derivation ℤ R R) (z : Fin N → R) (f : R) :
    vH D z f = V D z f := by simp [vH, V_apply]
lemma vQ_eq (D : Fin N → Derivation ℤ R R) (z : Fin N → R) (f : R) :
    vQ D z f = V D (fun i => z i ^ 2) f := by simp [vQ, V_apply]

lemma br_eq (D : Fin N → Derivation ℤ R R) (z : Fin N → R) (f g : R) :
    bracket D z f g = ∑ i, D i f * V D (coef z i) g := by
  simp only [bracket, V_apply, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Second order part. -/
def S (D : Fin N → Derivation ℤ R R) (z : Fin N → R) (f g h : R) : R :=
  ∑ i, ∑ j, ∑ k, ∑ l, coef z j k * coef z i l * (D i f * D l (D j g) * D k h)

lemma S_symm (D : Fin N → Derivation ℤ R R) (z : Fin N → R)
    (hc : ∀ i j f, D i (D j f) = D j (D i f)) (f g h : R) : S D z f g h = S D z h g f := by
  unfold S
  have e : ∀ F : Fin N → Fin N → Fin N → Fin N → R,
      ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ i, ∑ j, ∑ k, ∑ l, F k l i j := by
    intro F
    calc _ = ∑ i, ∑ k, ∑ j, ∑ l, F i j k l := sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, F i j k l := sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, F i j k l :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
      _ = _ := sum_congr rfl fun i _ => sum_comm
  rw [e]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  rw [coef_anti z l i, coef_anti z k j, hc j l]
  ring

lemma br_br (D : Fin N → Derivation ℤ R R) (z : Fin N → R) (f g h : R) :
    bracket D z f (bracket D z g h) =
      (∑ i, ∑ j, ∑ k, V D (coef z i) (coef z j k) * (D i f * D j g * D k h)) +
      S D z f g h - S D z f h g := by
  have h2 : S D z f h g = - ∑ i, ∑ j, ∑ k, ∑ l,
      coef z j k * coef z i l * (D i f * D l (D k h) * D j g) := by
    unfold S
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [coef_anti z k j]; ring
  rw [h2, br_eq, sub_neg_eq_add]
  unfold S
  simp only [der_bracket, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [V_apply D _ (D j g), V_apply D _ (D k h), mul_add, mul_add]
  simp only [mul_sum, sum_mul, sum_add_distrib, ← add_assoc]
  congr 1
  · congr 1
    · ring
    · exact sum_congr rfl fun l _ => by ring
  · exact sum_congr rfl fun l _ => by ring

lemma jac_coef (D : Fin N → Derivation ℤ R R) (z : Fin N → R)
    (hz : ∀ i j, D i (z j) = if i = j then 1 else 0) (i j k : Fin N) :
    V D (coef z i) (coef z j k) + V D (coef z j) (coef z k i) + V D (coef z k) (coef z i j)
      = 0 := by
  simp only [V_coef D z _ hz]
  unfold coef
  rcases lt_trichotomy i j with h | h | h <;> rcases lt_trichotomy j k with h' | h' | h' <;>
  rcases lt_trichotomy i k with h'' | h'' | h'' <;>
  first
  | (exfalso; omega)
  | (subst_vars; simp only [*, lt_asymm, not_lt_of_gt, lt_irrefl, if_true, if_false]; ring)

lemma jacobi (D : Fin N → Derivation ℤ R R) (z : Fin N → R)
    (hc : ∀ i j f, D i (D j f) = D j (D i f))
    (hz : ∀ i j, D i (z j) = if i = j then 1 else 0) (f g h : R) :
    bracket D z f (bracket D z g h) + bracket D z g (bracket D z h f) +
      bracket D z h (bracket D z f g) = 0 := by
  have key : (∑ i, ∑ j, ∑ k, V D (coef z i) (coef z j k) * (D i f * D j g * D k h)) +
      (∑ i, ∑ j, ∑ k, V D (coef z i) (coef z j k) * (D i g * D j h * D k f)) +
      (∑ i, ∑ j, ∑ k, V D (coef z i) (coef z j k) * (D i h * D j f * D k g)) = 0 := by
    have e : ∀ F : Fin N → Fin N → Fin N → R,
        ∑ i, ∑ j, ∑ k, F i j k = ∑ i, ∑ j, ∑ k, F j k i := by
      intro F
      calc _ = ∑ i, ∑ k, ∑ j, F i j k := sum_congr rfl fun i _ => sum_comm
        _ = ∑ k, ∑ i, ∑ j, F i j k := sum_comm
    rw [e fun i j k => V D (coef z i) (coef z j k) * (D i g * D j h * D k f),
      e fun i j k => V D (coef z i) (coef z j k) * (D i h * D j f * D k g),
      e fun i j k => V D (coef z j) (coef z k i) * (D j h * D k f * D i g)]
    simp only [← sum_add_distrib]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
    linear_combination (D i f * D j g * D k h) * jac_coef D z hz i j k
  rw [br_br, br_br, br_br, S_symm D z hc h g f, S_symm D z hc f h g, S_symm D z hc g f h]
  linear_combination key

end OMA_Helpers

open OMA.S_mo_89915 OMA_Helpers Finset in
theorem OMA.solution : type_of% @OMA.S_mo_89915.main := by
  intro R _ N D z hc hz
  have hE : ∀ f g, vE D (bracket D z f g) - bracket D z (vE D f) g - bracket D z f (vE D g) =
      vH D z f * vE D g - vE D f * vH D z g := by
    intro f g
    simp only [vE_eq, vH_eq]
    rw [lie D z _ (fun _ => 0) hc (by simp)]
    simp only [V_coef D z _ hz, V_apply]
    rw [wedge]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · simp [h]
    · simp [h, h.not_gt]
  have hH : ∀ f g, vH D z (bracket D z f g) - bracket D z (vH D z f) g -
      bracket D z f (vH D z g) = 0 := by
    intro f g
    simp only [vH_eq]
    rw [lie D z _ (fun _ => 1) hc hz]
    simp only [V_coef D z _ hz]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    unfold coef
    split_ifs <;> ring
  have hQ : ∀ f g, vQ D z (bracket D z f g) - bracket D z (vQ D z f) g -
      bracket D z f (vQ D z g) = vH D z f * vQ D z g - vQ D z f * vH D z g := by
    intro f g
    simp only [vQ_eq, vH_eq]
    rw [lie D z _ (fun i => 2 * z i) hc (by
      intro i j
      rw [pow_two, Derivation.leibniz, hz]
      split_ifs <;> simp [two_mul])]
    simp only [V_coef D z _ hz, V_apply]
    rw [wedge]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold coef
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, if_true]; ring
    · subst h; simp only [lt_irrefl, if_false]; ring
    · simp only [h, h.not_gt, if_true, if_false]; ring
  have h2 : ∀ f g, 2 * bracket D z f g =
      vQ D z f * vE D g - vE D f * vQ D z g + invBracket D z f g := by
    intro f g
    simp only [vQ_eq, vE_eq, V_apply]
    rw [wedge]
    unfold bracket invBracket
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold coef
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, if_true]; ring
    · subst h; simp
    · simp only [h, h.not_gt, if_true, if_false]; ring
  have b0 : ∀ g, bracket D z 0 g = 0 := by intro g; simp [bracket]
  have b0' : ∀ g, bracket D z g 0 = 0 := by intro g; simp [bracket]
  refine ⟨?_, ?_, ?_, jacobi D z hc hz, hE, hH, hQ, h2, ?_⟩
  · intro i j h
    simp [bracket, hz, coef, h]
  · intro f g
    unfold bracket
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [coef_anti z j i]; ring
  · intro f g h
    unfold bracket
    simp only [mul_sum, ← sum_add_distrib, Derivation.leibniz, smul_eq_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · intro f g a1 a2 a3 a4 a5 a6
    have e1 := hE f g
    have e2 := hH f g
    have e3 := hQ f g
    have e4 := h2 f g
    simp only [a1, a2, a3, a4, a5, a6, b0, b0', sub_zero, mul_zero, zero_add] at e1 e2 e3 e4
    exact ⟨e1, e2, e3, e4⟩
