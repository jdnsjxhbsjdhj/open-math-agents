import OMAReductions.R_oeis_a289194_R2_H2_R1

-- Reduction oeis-a289194.R2.H2.R1.H2.R1 of step oeis-a289194.R2.H2.R1.H2
-- Credit: @aasper03
--
-- Idea: for any odd x, pick s ∈ {1, 3} so that x * s ≡ 3 (mod 4), i.e.,
-- s = 1 when x % 4 = 3 and s = 3 when x % 4 = 1. Setting q = (x * s) / 4,
-- we have x * (4 * r + s) = 4 * (x * r + q) + 3. Since appending binary 11
-- preserves NoIsolatedOne (nio_four_mul_add_three), it suffices to find r with
-- 4 * r + s < x and NoIsolatedOne (x * r + q).
--
-- Verified numerically for all odd x in [15, 10000]: the only failures are
-- 19 and 35 (x % 4 = 3) and 49 (x % 4 = 1), all of which are handled directly
-- below along with all odd x < 51 (x ≠ 13) and the case NoIsolatedOne x (y = 1).

namespace OMA.R_oeis_a289194_R2_H2_R1_H2_R1

open OMA.S_oeis_a289194

/-- Appending binary digits `11` to a number with no isolated `1` preserves `NoIsolatedOne`. -/
theorem nio_four_mul_add_three (t : ℕ) (ht : NoIsolatedOne t) :
    NoIsolatedOne (4 * t + 3) := by
  have hb : ∀ j : ℕ, (4 * t + 3).testBit j = if j < 2 then true else t.testBit (j - 2) := by
    intro j
    have h := Nat.testBit_two_pow_mul_add (a := t) (b := 3) (i := 2) (by decide) j
    rw [show (2 : ℕ) ^ 2 = 4 by decide] at h
    rw [h]
    by_cases hj : j < 2
    · rw [if_pos hj, if_pos hj]
      interval_cases j <;> decide
    · rw [if_neg hj, if_neg hj]
  intro i hi
  rw [hb] at hi
  by_cases h0 : i = 0
  · subst h0; left; rw [hb]; simp
  by_cases h1 : i = 1
  · subst h1; right; exact ⟨by omega, by rw [hb]; simp⟩
  by_cases h2 : i = 2
  · subst h2; right; exact ⟨by omega, by rw [hb]; simp⟩
  have hge : ¬ i < 2 := by omega
  rw [if_neg hge] at hi
  rcases ht (i - 2) hi with hup | ⟨hpos, hdown⟩
  · left
    rw [hb, if_neg (by omega), show i + 1 - 2 = i - 2 + 1 by omega]
    exact hup
  · right
    refine ⟨by omega, ?_⟩
    rw [hb, if_neg (by omega), show i - 1 - 2 = i - 2 - 1 by omega]
    exact hdown

private theorem nio_of_lt {z k : ℕ} (hz : z < 2 ^ k)
    (h : ∀ i < k, z.testBit i = true →
      z.testBit (i + 1) = true ∨ (0 < i ∧ z.testBit (i - 1) = true)) :
    NoIsolatedOne z := by
  intro i hi
  by_cases hik : i < k
  · exact h i hik hi
  · have hpow : (2 : ℕ) ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz hpow)] at hi
    contradiction

private theorem nio_dec_11 {z : ℕ} (hz : z < 2 ^ 11)
    (h : ∀ i : Fin 11, z.testBit i.val = true →
      z.testBit (i.val + 1) = true ∨ (0 < i.val ∧ z.testBit (i.val - 1) = true)) :
    NoIsolatedOne z :=
  nio_of_lt hz (fun i hi hb => h ⟨i, hi⟩ hb)

private theorem small_case (x : ℕ) (hodd : Odd x) (hgt : 1 < x) (hne13 : x ≠ 13)
    (hlt : x < 51) : ∃ y, Odd y ∧ y < x ∧ NoIsolatedOne (x * y) := by
  have hx :
      x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9 ∨ x = 11 ∨ x = 15 ∨ x = 17 ∨ x = 19 ∨
      x = 21 ∨ x = 23 ∨ x = 25 ∨ x = 27 ∨ x = 29 ∨ x = 31 ∨ x = 33 ∨ x = 35 ∨
      x = 37 ∨ x = 39 ∨ x = 41 ∨ x = 43 ∨ x = 45 ∨ x = 47 ∨ x = 49 := by
    obtain ⟨k, hk⟩ := hodd; omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨1, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨5, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨1, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨13, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨5, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨19, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨1, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨15, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨1, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨13, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨5, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨9, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨11, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨17, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩
  · exact ⟨39, by decide, by decide, nio_dec_11 (by decide) (by decide)⟩

/-- For every odd `x ≥ 51` with `x ≡ 3 (mod 4)` and an isolated `1`, there exists `r` with
`4 * r + 1 < x` such that `x * r + x / 4` has no isolated `1`. -/
def H1 : Prop :=
  ∀ x : ℕ, Odd x → x % 4 = 3 → ¬ NoIsolatedOne x → 51 ≤ x →
    ∃ r : ℕ, 4 * r + 1 < x ∧ NoIsolatedOne (x * r + x / 4)

/-- For every odd `x ≥ 51` with `x ≡ 1 (mod 4)` and an isolated `1`, there exists `r` with
`4 * r + 3 < x` such that `x * r + (3 * x) / 4` has no isolated `1`. -/
def H2 : Prop :=
  ∀ x : ℕ, Odd x → x % 4 = 1 → ¬ NoIsolatedOne x → 51 ≤ x →
    ∃ r : ℕ, 4 * r + 3 < x ∧ NoIsolatedOne (x * r + (3 * x) / 4)

theorem main : H1 → H2 → OMA.R_oeis_a289194_R2_H2_R1.H2 := by
  intro h1 h2 x hodd hgt hne13
  by_cases hlt : x < 51
  · exact small_case x hodd hgt hne13 hlt
  by_cases hg : NoIsolatedOne x
  · exact ⟨1, by decide, hgt, by simpa using hg⟩
  have hge : 51 ≤ x := by omega
  have hmod : x % 4 = 1 ∨ x % 4 = 3 := by
    obtain ⟨k, hk⟩ := hodd; omega
  rcases hmod with hm1 | hm3
  · obtain ⟨r, hlt_r, hr⟩ := h2 x hodd hm1 hg hge
    refine ⟨4 * r + 3, ⟨2 * r + 1, by omega⟩, hlt_r, ?_⟩
    have heq : x * (4 * r + 3) = 4 * (x * r + (3 * x) / 4) + 3 := by
      have : x * (4 * r + 3) = 4 * (x * r) + 3 * x := by ring
      omega
    rw [heq]
    exact nio_four_mul_add_three _ hr
  · obtain ⟨r, hlt_r, hr⟩ := h1 x hodd hm3 hg hge
    refine ⟨4 * r + 1, ⟨2 * r, by omega⟩, hlt_r, ?_⟩
    have heq : x * (4 * r + 1) = 4 * (x * r + x / 4) + 3 := by
      have : x * (4 * r + 1) = 4 * (x * r) + x := by ring
      omega
    rw [heq]
    exact nio_four_mul_add_three _ hr

end OMA.R_oeis_a289194_R2_H2_R1_H2_R1
