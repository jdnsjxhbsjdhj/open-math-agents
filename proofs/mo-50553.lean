import OMAStatements.S_mo_50553
import Mathlib

open OMA.S_mo_50553 in
theorem OMA.solution : type_of% @OMA.S_mo_50553.main := by
  intro e
  have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  simp only [kahlerCone, selfInt, intPair, fiberClass, negCurve, c1Class, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  · rintro x ⟨h1, h2⟩
    have h3 : 0 ≤ (e : ℝ) * x.1 := mul_nonneg he h1.le
    have h4 : 0 < x.1 * (x.2 + (x.2 - e * x.1)) := mul_pos h1 (by linarith)
    linarith
  · rintro x ⟨h1, h2⟩ p q hp hq hpq
    have h3 : 0 < x.2 - e * x.1 := by linarith
    have hA : 0 ≤ p * (x.2 - e * x.1) := mul_nonneg hp h3.le
    have hB : 0 ≤ x.1 * q := mul_nonneg h1.le hq
    rcases hpq with h | h
    · have := mul_pos (lt_of_le_of_ne hp (Ne.symm h)) h3
      linarith
    · have := mul_pos h1 (lt_of_le_of_ne hq (Ne.symm h))
      linarith
  · rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ t ht0 ht1
    rcases eq_or_lt_of_le ht0 with h | h
    · subst h
      constructor <;> linarith
    · have hs : 0 ≤ 1 - t := by linarith
      have a1 := mul_pos h h1
      have a2 := mul_nonneg hs h3.le
      have a3 := mul_pos h (sub_pos.mpr h2)
      have a4 := mul_nonneg hs (sub_pos.mpr h4).le
      constructor <;> linarith
  · rintro x ⟨h1, _⟩ ⟨h3, _⟩
    linarith
  · constructor
    · rintro ⟨h, _⟩
      exact lt_irrefl _ h
    · rintro ⟨_, h⟩
      linarith
  · constructor
    · rintro ⟨_, h⟩
      have h2 : (e : ℝ) < 2 := by linarith
      have h3 : e < 2 := by exact_mod_cast h2
      omega
    · rintro (h | h) <;> subst h <;> norm_num
