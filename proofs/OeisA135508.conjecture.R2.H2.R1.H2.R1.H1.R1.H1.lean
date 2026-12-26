import OMAReductions.R_OeisA135508_conjecture_R2_H2_R1_H2_R1_H1_R1

-- Step OeisA135508.conjecture.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA135508.conjecture.R2.H2.R1.H2.R1.H1.R1
-- Credit: @huurou

-- q = 3*i + 1 の範囲を分け、素数qごとに最初の互いに素条件に反するsを示す。
set_option maxHeartbeats 1000000 in
private theorem witnessExists (q : ℕ) (hUpper : q ≤ 300) (hPrime : q.Prime)
    (hLower : 23 ≤ q) (hMod : q % 3 = 1) :
    ∃ s : ℕ, s.Prime ∧ 7 ≤ s ∧ s ≤ q ^ 2 ∧
      q ∣ s + 2 ∧ ¬ Nat.Coprime 60 (s - 2) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, q = 3 * i + 1 := ⟨q / 3, by omega⟩
  have hiLower : 8 ≤ i := by omega
  have hiUpper : i ≤ 99 := by omega
  interval_cases i <;> norm_num at hPrime
  · exact ⟨29, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨257, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨41, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨59, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨467, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨71, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨1499, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨677, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨101, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨107, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨887, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨137, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨149, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨1097, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨4073, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨179, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨191, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨197, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨2741, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨1559, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨227, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨239, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨269, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨5261, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩
  · exact ⟨281, by norm_num [Nat.coprime_iff_gcd_eq_one]⟩

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro q r hUpper hPrime _ hLower hOrder _ hMod _ _ _ hTests
  obtain ⟨s, hs, hlo, hhi, hd, hn⟩ := witnessExists q hUpper hPrime hLower hMod
  have hBound : q ^ 2 ≤ q * r := by
    rw [pow_two]
    exact Nat.mul_le_mul_left q (Nat.le_of_lt hOrder)
  exact hn (hTests s hs hlo (hhi.trans hBound) (Or.inl hd)).1
