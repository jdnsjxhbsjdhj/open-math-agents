import OMAStatements.S_mo_204676

open OMA.S_mo_204676

theorem OMA.solution : type_of% @OMA.S_mo_204676.main := by
  intro R _ eta nu sigma h1 h2 h3 h4 h5
  have mono : ∀ b c d : ℕ, 23 < b + 3 * c + 7 * d → eta ^ b * nu ^ c * sigma ^ d = 0 := by
    intro b c d h
    have he4 : eta ^ 4 = 0 := by
      rw [pow_succ, h3, mul_assoc, mul_comm nu eta, h1, mul_zero]
    have he3s : eta ^ 3 * sigma = 0 := by rw [h3, mul_assoc, h2, mul_zero]
    have zero_of : ∀ (x : R) (k m : ℕ), x ^ k = 0 → k ≤ m → x ^ m = 0 :=
      fun x k m hx hk => pow_eq_zero_of_le hk hx
    by_cases hd : 4 ≤ d
    · rw [zero_of sigma 4 d h5 hd, mul_zero]
    by_cases hc : 4 ≤ c
    · rw [zero_of nu 4 c h4 hc, mul_zero, zero_mul]
    by_cases hb : 4 ≤ b
    · rw [zero_of eta 4 b he4 hb, zero_mul, zero_mul]
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · have hb3 : b = 3 := by omega
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [hb3, hc0, pow_zero, mul_one, pow_succ' sigma, ← mul_assoc, he3s, zero_mul]
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have : nu ^ (c' + 1) * sigma ^ (d' + 1) = (nu * sigma) * (nu ^ c' * sigma ^ d') := by ring
        rw [mul_assoc, this, h2, zero_mul, mul_zero]
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have : eta ^ (b' + 1) * nu ^ (c' + 1) = (eta * nu) * (eta ^ b' * nu ^ c') := by ring
        rw [this, h1, zero_mul, zero_mul]
  refine ⟨mono, ?_⟩
  intro s k N hN hs
  refine Finset.sum_eq_zero (fun m hm => ?_)
  rw [mono _ _ _ (by rw [hs m hm]; exact hN), mul_zero]
