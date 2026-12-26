import OMAReductions.R_oeis_a083414_R1

namespace OMA.R_oeis_a083414_R1_H2_R1

/-- Eliminates `k = n` by coprimality and resolves every prime column `k` universally via `i = 0`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → k ≤ n → Nat.Coprime k n →
    k < n ∧ (Nat.Prime k → ∃ i : ℕ, i < n ∧ Nat.Prime (i * n + k))

/-- Column-prime existence for `n > 30` restricted to non-prime columns `1 ≤ k < n` with `1 ≤ i < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n → ∀ k : ℕ, 1 ≤ k → k < n → ¬ Nat.Prime k → Nat.Coprime k n →
    ∃ i : ℕ, 1 ≤ i ∧ i < n ∧ Nat.Prime (i * n + k)

theorem main : H1 → H2 → OMA.R_oeis_a083414_R1.H2 := by
  intro h1 h2 n hn _ k hk1 hkn hcop
  obtain ⟨hklt, hprime_col⟩ := h1 n k (by omega) hkn hcop
  by_cases hpk : Nat.Prime k
  · exact hprime_col hpk
  · obtain ⟨i, _, hilt, hp⟩ := h2 n hn k hk1 hklt hpk hcop
    exact ⟨i, hilt, hp⟩

end OMA.R_oeis_a083414_R1_H2_R1
