import OMAReductions.R_oeis_a284189_R1

/-!
Split H2 at n₀ = 300.
-/

namespace OMA.R_oeis_a284189_R1_H2_R1

open OMA.S_oeis_a284189

def H1 : Prop :=
  ∀ n₀ k₀ : ℕ, n₀ ≤ 300 → 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
    ∃! t : ℕ, (pos t).1 = n₀ ∧ p ∣ val t

def H2 : Prop :=
  ∀ n₀ k₀ : ℕ, 300 < n₀ → 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
    ∃! t : ℕ, (pos t).1 = n₀ ∧ p ∣ val t

theorem main : H1 → H2 → OMA.R_oeis_a284189_R1.H2 := by
  intro h1 h2 n₀ k₀
  by_cases hle : n₀ ≤ 300
  · exact h1 n₀ k₀ hle
  · exact h2 n₀ k₀ (by omega)

end OMA.R_oeis_a284189_R1_H2_R1
