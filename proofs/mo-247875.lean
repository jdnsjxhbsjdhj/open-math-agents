import OMAStatements.S_mo_247875
import Mathlib

open OMA.S_mo_247875 in
theorem OMA.solution : type_of% @OMA.S_mo_247875.main := by
  have hs : ∀ n, 0 < n → s n ≠ 0 := by
    intro n hn
    unfold s
    split_ifs with h
    · have : 1 ≤ n / 2 := by omega
      have : (1:ℚ) ≤ ((n/2 : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    · norm_num
  refine ⟨⟨⟨(0,1), by simp, rfl⟩, fun a ha => ⟨(0,1), by simp, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [times, ha]
  · intro i j
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i <;>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j <;>
    simp only [structureCoeff, s] <;> split_ifs <;> (try omega) <;>
    first | linarith | (rw [show (2*k+1+1+(2*m+1+1))/2 = (k+1)+(m+1) by omega,
      show (2*k+1+1)/2 = k+1 by omega, show (2*m+1+1)/2 = m+1 by omega]; push_cast; ring)
  · intro n a b
    simp [diff, times]; ring
  · intro n a
    simp [diff]
  · intro n a
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [if_true]
      constructor
      · intro h; exact ⟨(a.2, 0), by simp [diff, s]; ext <;> simp [h]⟩
      · rintro ⟨b, rfl⟩; rfl
    · rw [if_neg (by omega)]
      constructor
      · intro h
        have h1 : s n * a.1 = 0 := by simpa [diff] using congrArg Prod.snd h
        have ha : a.1 = 0 := by
          rcases mul_eq_zero.mp h1 with h2 | h2
          · exact absurd h2 (hs n hn)
          · exact h2
        refine ⟨(a.2 / s (n+1), 0), ?_⟩
        ext
        · simp [diff, ha]
        · simp [diff]; field_simp [hs (n+1) (by omega)]
      · rintro ⟨b, rfl⟩; simp [diff]
  · intro p t
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      obtain ⟨h1, h2, ht⟩ := hc
      rcases Nat.lt_or_ge p 3 with hp | hp
      · have hp0 : p = 0 := by omega
        subst hp0
        have := h 0 0
        simp [structureCoeff] at this
        apply ht; linarith
      · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' p
        · have := h 2 (2*k-2)
          simp only [structureCoeff] at this
          split_ifs at this <;> first | omega | exact ht (by simpa using this)
        · have := h 1 (2*k)
          simp only [structureCoeff] at this
          split_ifs at this <;> first | omega | exact ht (by simpa using this)
    · intro hp i j
      rcases hp with rfl | rfl | rfl
      · simp only [structureCoeff]; split_ifs <;> first | omega | simp
      · simp only [structureCoeff]; split_ifs <;> first | omega | simp
      · simp
  · intro p t a
    simp [evalAt, diff]
