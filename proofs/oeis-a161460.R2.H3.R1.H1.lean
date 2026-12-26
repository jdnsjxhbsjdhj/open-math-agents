import OMAReductions.R_oeis_a161460_R2_H3_R1

-- Step oeis-a161460.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a161460.R2.H3.R1
-- Credit: @survexman
-- H1 := ∀ k : ℕ, 0 < k → k ≤ 300 → ¬ IsSquare k → Nat.Prime (k + 1) → 8 < (Nat.divisors k).card →     ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime (m + 1) ∧       (Nat.divisors m).card = (Nat.divisors k).card
-- Proof: a kernel check lists the k ≤ 300 with k + 1 prime and more than 8 divisors; each gets an explicit
-- witness m with m + 1 prime and the same number of divisors.

theorem OMA.solution : OMA.R_oeis_a161460_R2_H3_R1.H1 := by
  intro k _ hk _ hp hd
  have key : ∀ k, k < 301 → (∀ m, m < k + 1 → m ∣ k + 1 → m = 1) → 8 < (Nat.divisors k).card →
      k ∈ ({36, 60, 72, 96, 100, 108, 112, 126, 150, 156, 162, 180, 192, 196, 198, 210, 228,
        240, 256, 270, 276, 280} : Finset ℕ) := by
    decide +kernel
  have hm := key k (by omega) (Nat.prime_def_lt.1 hp).2 hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨100, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨72, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨162, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨112, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨396, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨448, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨270, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨336, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨210, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨210, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
