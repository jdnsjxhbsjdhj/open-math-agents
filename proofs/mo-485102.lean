import OMAStatements.S_mo_485102

namespace OMA.S_mo_485102.Sol7
open Polynomial

lemma kne (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : belyiConst a b ≠ 0 := by
  unfold belyiConst
  have h1 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have h2 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h3 : (a + b : ℚ) ≠ 0 := by exact_mod_cast (by omega : a + b ≠ 0)
  positivity

lemma ev (a b : ℕ) (z : ℂ) :
    aeval z (belyiPoly a b) = (belyiConst a b : ℂ) * z ^ a * (1 - z) ^ b := by
  simp [belyiPoly]

lemma evd (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (z : ℂ) :
    aeval z (derivative (belyiPoly a b)) =
      (belyiConst a b : ℂ) * z ^ (a - 1) * (1 - z) ^ (b - 1) * ((a : ℂ) - (a + b : ℂ) * z) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp [belyiPoly, derivative_mul, derivative_pow]
  ring

lemma crit (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (z : ℂ) :
    aeval z (derivative (belyiPoly a b)) = 0 ↔ z = 0 ∨ z = 1 ∨ z = (a : ℂ) / (a + b) := by
  rw [evd a b ha hb]
  have hk : (belyiConst a b : ℂ) ≠ 0 := by exact_mod_cast kne a b ha hb
  have hab : (a + b : ℂ) ≠ 0 := by exact_mod_cast (by omega : a + b ≠ 0)
  simp only [mul_eq_zero, pow_eq_zero_iff', hk, false_or]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (by rw [eq_div_iff hab]; linear_combination -h))
  · rintro (h | h | h)
    · exact Or.inl (Or.inl ⟨h, by omega⟩)
    · exact Or.inl (Or.inr ⟨by rw [h]; ring, by omega⟩)
    · right; rw [h]; field_simp; ring

lemma valhalf (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    aeval ((a : ℂ) / (a + b)) (belyiPoly a b) = 1 := by
  rw [ev]
  have h1 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have h2 : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hab : (a + b : ℂ) ≠ 0 := by exact_mod_cast (by omega : a + b ≠ 0)
  have : (1 : ℂ) - a / (a + b) = b / (a + b) := by field_simp; ring
  rw [this, belyiConst]
  push_cast
  rw [div_pow, div_pow, pow_add]
  field_simp

lemma cv (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (z : ℂ)
    (h : aeval z (derivative (belyiPoly a b)) = 0) :
    aeval z (belyiPoly a b) = 0 ∨ aeval z (belyiPoly a b) = 1 := by
  rcases (crit a b ha hb z).1 h with h | h | h
  · left; rw [ev, h]; simp; omega
  · left; rw [ev, h]; simp; omega
  · right; rw [h]; exact valhalf a b ha hb

lemma ndeg (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : (belyiPoly a b).natDegree = a + b := by
  unfold belyiPoly
  rw [mul_assoc, natDegree_C_mul (kne a b ha hb)]
  have h1 : (1 - X : ℚ[X]) ≠ 0 := by
    intro h; have := congrArg (eval 0) h; simp at this
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h1), natDegree_pow, natDegree_pow,
    natDegree_X]
  have : (1 - X : ℚ[X]).natDegree = 1 := by
    rw [sub_eq_add_neg, add_comm, ← C_1, natDegree_add_C, natDegree_neg, natDegree_X]
  rw [this]; ring

end OMA.S_mo_485102.Sol7

open Polynomial OMA.S_mo_485102 OMA.S_mo_485102.Sol7 in
theorem OMA.solution : type_of% @OMA.S_mo_485102.main := by
  intro a b ha hb
  have hmap : ∀ z : ℂ, eval z (map (algebraMap ℚ ℂ) (belyiPoly a b)) = aeval z (belyiPoly a b) := by
    intro z; rw [eval_map_algebraMap]
  have hmapd : ∀ z : ℂ, eval z (derivative (map (algebraMap ℚ ℂ) (belyiPoly a b))) =
      aeval z (derivative (belyiPoly a b)) := by
    intro z; rw [derivative_map, eval_map_algebraMap]
  refine ⟨ndeg a b ha hb, ?_, ?_, valhalf a b ha hb, evd a b ha hb, crit a b ha hb, cv a b ha hb, ?_⟩
  · rw [ev]; simp; omega
  · rw [ev]; simp; omega
  · intro g hg w hw
    rw [derivative_comp, eval_mul, eval_comp, mul_eq_zero] at hw
    rw [eval_comp, hmap]
    rcases hw with h | h
    · rcases hg w h with h' | h' | h'
      · left; rw [h', ev]; simp; omega
      · left; rw [h', ev]; simp; omega
      · right; rw [h']; exact valhalf a b ha hb
    · rw [hmapd] at h
      exact cv a b ha hb _ h
