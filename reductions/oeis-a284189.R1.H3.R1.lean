import OMAReductions.R_oeis_a284189_R1

/-!
Split H3 at n₀ = 300.
-/

namespace OMA.R_oeis_a284189_R1_H3_R1

open OMA.S_oeis_a284189

def H1 : Prop :=
  ∀ n₀ k₀ : ℕ, n₀ ≤ 300 → 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
    ∃! t : ℕ, (pos t).2 = k₀ ∧ p ∣ val t

def H2 : Prop :=
  ∀ n₀ k₀ : ℕ, 300 < n₀ → 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
    ∃! t : ℕ, (pos t).2 = k₀ ∧ p ∣ val t

theorem main : H1 → H2 → OMA.R_oeis_a284189_R1.H3 := by
  intro h1 h2 n₀ k₀
  by_cases hle : n₀ ≤ 300
  · exact h1 n₀ k₀ hle
  · exact h2 n₀ k₀ (by omega)

end OMA.R_oeis_a284189_R1_H3_R1
