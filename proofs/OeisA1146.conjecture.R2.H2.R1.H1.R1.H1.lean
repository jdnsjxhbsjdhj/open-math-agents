import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1_H1_R1

-- Step OeisA1146.conjecture.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA1146.conjecture.R2.H2.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ k t : ℕ, k ≤ 300 → 7 ≤ t → 1 < k →     orderOf (2 : ZMod (k - 1)) = 2 ^ t →     2 ^ t ∣ k →     255 ∣ k - 1 →     ¬ 257 ∣ k - 1 →     k - 1 ∣ 2 ^ 2 ^ t - 1 →     k - 1 < 2 ^ 2 ^ t - 1 →     (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →     orderOf (2 : ZMod (k + 1)) ∣ k →     orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →     False

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro k t hkLe ht hkGt _ _ hkDvd _ _ _ hq _ _
  have hkExact : k = 256 := by
    obtain ⟨m, hm⟩ := hkDvd
    omega
  obtain ⟨q, hqPrime, hqDvdK, _, hqDvd⟩ := hq
  have hqLe : q ≤ k - 1 := Nat.le_of_dvd (by omega) hqDvdK
  have hqGt : 1 < q := hqPrime.one_lt
  have hpowLe : (2 : ℕ) ^ 8 ≤ 2 ^ (t + 1) :=
    pow_le_pow_right₀ (by decide) (by omega)
  have hpowDvdLe : 2 ^ (t + 1) ≤ q - 1 := Nat.le_of_dvd (by omega) hqDvd
  change 256 ≤ 2 ^ (t + 1) at hpowLe
  omega

