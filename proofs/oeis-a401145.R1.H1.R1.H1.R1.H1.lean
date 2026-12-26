import OMAReductions.R_oeis_a401145_R1_H1_R1_H1_R1

-- Step oeis-a401145.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a401145.R1.H1.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ n : ℕ, 3 ≤ n → n ≤ 303 → Odd n → n % 4 = 1 →     ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x)

theorem OMA.solution : OMA.R_oeis_a401145_R1_H1_R1_H1_R1.H1 := by
  have key : ∀ n a b : ℕ, a ≠ b → 0 < a → 0 < b → a + b = n → Nat.Prime (n + a * b) →
      ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x) := by
    intro n a b hab ha hb hs hp
    refine ⟨{a, b}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.sum_pair hab, hs]
    · rw [Finset.prod_pair hab]; exact hp
  intro n h3 h303 _ h4
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 75 := by omega
  interval_cases k
  · exact key _ 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 4 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 6 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 5 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 68 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 70 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 75 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 87 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 4 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 96 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 9 92 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 6 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 110 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 116 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 120 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 122 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 130 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 5 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 140 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 143 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 147 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 10 143 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 156 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 159 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 168 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 170 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 176 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 5 176 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 6 179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 187 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 14 179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 195 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 200 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 204 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 206 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 4 209 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 216 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 219 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 224 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 228 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 5 228 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 7 230 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 239 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 242 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 247 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 4 249 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 254 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 260 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 262 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 6 263 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 5 268 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 275 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 2 279 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 284 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 288 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 3 290 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 296 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 1 300 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
