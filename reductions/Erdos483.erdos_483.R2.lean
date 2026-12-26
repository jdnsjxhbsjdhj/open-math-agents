import FormalConjectures.ErdosProblems.«483»

/-!
Unconditionally discharges `k = 1` via `Erdos483.forces_one_two` (`N = 2 < 3`), and splits
`k ≥ 2` across even (`H1`) and odd (`H2`) numbers of colors with base `max 3 (max C₁ C₂)`.
-/

namespace OMA.R_Erdos483_erdos_483_R2

open Erdos483

/-- Even color counts `k ≥ 2`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → Even k →
    ∃ N : ℕ, (N : ℝ) < C ^ k ∧ Forces k N

/-- Odd color counts `k ≥ 3`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k → Odd k →
    ∃ N : ℕ, (N : ℝ) < C ^ k ∧ Forces k N

theorem main : H1 → H2 → type_of% @Erdos483.erdos_483 := by
  intro h1 h2
  obtain ⟨C1, hC1, h1'⟩ := h1
  obtain ⟨C2, hC2, h2'⟩ := h2
  set C : ℝ := max 3 (max C1 C2)
  have hC3 : (3 : ℝ) ≤ C := le_max_left _ _
  refine ⟨C, by linarith, fun k hk => ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨2, ?_, Erdos483.forces_one_two⟩
    rw [pow_one]
    norm_num
    linarith
  · rcases Nat.even_or_odd k with hev | hodd
    · have ⟨_m_eo, _hm_eo⟩ := hev
      obtain ⟨N, hN, hF⟩ := h1' k (by omega) hev
      have hC1le : C1 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
      have hpow : C1 ^ k ≤ C ^ k := pow_le_pow_left₀ hC1.le hC1le k
      exact ⟨N, lt_of_lt_of_le hN hpow, hF⟩
    · have ⟨_m_eo, _hm_eo⟩ := hodd
      obtain ⟨N, hN, hF⟩ := h2' k (by omega) hodd
      have hC2le : C2 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
      have hpow : C2 ^ k ≤ C ^ k := pow_le_pow_left₀ hC2.le hC2le k
      exact ⟨N, lt_of_lt_of_le hN hpow, hF⟩

end OMA.R_Erdos483_erdos_483_R2
