import OMAReductions.R_oeis_a055190_R1

namespace OMA.R_oeis_a055190_R1_H2_R1

open OMA.S_oeis_a055190

/-- Discrete intermediate-value crossing theorem for the seed-`4` method-A sequence. -/
def H1 : Prop :=
  ∀ (m K v : ℕ), 2 ≤ m → v ∈ written K →
    ∃ k : ℕ, (written k).count v < m ∧ m ≤ (written (k + 1)).count v

/-- Non-overshoot at the guaranteed crossing stage for at least one candidate `1 ≤ v < m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 145 < m → (∃ K : ℕ, ∀ j : ℕ, 1 ≤ j → j < m → j ∈ written K) →
    ∃ v : ℕ, 1 ≤ v ∧ v < m ∧
      ∀ k : ℕ, (written k).count v < m → m ≤ (written (k + 1)).count v →
        (written (k + 1)).count v = m

theorem main : H1 → H2 → OMA.R_oeis_a055190_R1.H2 := by
  intro h1 h2 m hm hK_ex
  obtain ⟨v, hv_pos, hv_lt, hno_over⟩ := h2 m hm hK_ex
  obtain ⟨K, hK⟩ := hK_ex
  obtain ⟨k, hk_lt, hk_ge⟩ := h1 m K v (by omega) (hK v hv_pos hv_lt)
  exact ⟨k + 1, v, hno_over k hk_lt hk_ge⟩

end OMA.R_oeis_a055190_R1_H2_R1
