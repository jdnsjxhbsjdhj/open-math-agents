import OMAStatements.S_mo_165568
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_165568.main := by
  intro r m M hm hs hn hf
  have key : ∀ c : Fin r → ℝ, (∑ i : Fin r, ∑ j : Fin r, c i * M i j * c j) = -(1 / 2 : ℝ) * ∑ i : Fin r, ∑ j : Fin r, M i j * m i * m j * (c i / m i - c j / m j) ^ 2 := by
    intro c
    have h1 : ∑ i : Fin r, ∑ j : Fin r, c i ^ 2 / m i * (M i j * m j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, hf i, mul_zero]
    have h2 : ∑ i : Fin r, ∑ j : Fin r, c j ^ 2 / m j * (M j i * m i) = 0 := by
      rw [Finset.sum_comm]
      exact h1
    have h3 : ∑ i : Fin r, ∑ j : Fin r, M i j * m i * m j * (c i / m i - c j / m j) ^ 2
        = ∑ i : Fin r, ∑ j : Fin r, c i ^ 2 / m i * (M i j * m j)
        + ∑ i : Fin r, ∑ j : Fin r, c j ^ 2 / m j * (M j i * m i)
        - 2 * ∑ i : Fin r, ∑ j : Fin r, c i * M i j * c j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi := (hm i).ne'
      have hj := (hm j).ne'
      rw [hs j i]
      field_simp
      ring
    rw [h3, h1, h2]
    ring
  have nn : ∀ c : Fin r → ℝ, ∀ i j, 0 ≤ M i j * m i * m j * (c i / m i - c j / m j) ^ 2 := by
    intro c i j
    by_cases h : i = j
    · subst h
      simp
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hn i j h) (hm i).le) (hm j).le) (sq_nonneg _)
  refine ⟨key, fun c => ?_, fun hp c => ⟨fun h i j => ?_, fun h => ?_⟩⟩
  · rw [key c]
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => nn c i j
    linarith
  · by_cases hij : i = j
    · rw [hij]
    · rw [key c] at h
      have h0 : ∑ i : Fin r, ∑ j : Fin r, M i j * m i * m j * (c i / m i - c j / m j) ^ 2 = 0 := by
        linarith
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => nn c i j).1 h0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nn c i j).1 h1 j (Finset.mem_univ j)
      have hpos := mul_pos (mul_pos (hp i j hij) (hm i)) (hm j)
      have h4 := (mul_eq_zero.1 h2).resolve_left hpos.ne'
      exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h4)
  · rw [key c]
    have h0 : ∑ i : Fin r, ∑ j : Fin r, M i j * m i * m j * (c i / m i - c j / m j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [h i j]
      simp
    rw [h0, mul_zero]
