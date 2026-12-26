import OMAReductions.R_oeis_a244254_R1_H1_R1

/-!
Split H1 at L = 300.
-/

namespace OMA.R_oeis_a244254_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 300 → ∃ k ≥ L, ∀ a < k.factorial,
    k.factorial.Coprime a → k.factorial.Coprime (a + 10) →
    ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ x.Prime ∧ (x + 10).Prime

def H2 : Prop :=
  ∀ L : ℕ, 300 < L → ∃ k ≥ L, ∀ a < k.factorial,
    k.factorial.Coprime a → k.factorial.Coprime (a + 10) →
    ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ x.Prime ∧ (x + 10).Prime

theorem main : H1 → H2 → OMA.R_oeis_a244254_R1_H1_R1.H1 := by
  intro h1 h2 L
  by_cases hle : L ≤ 300
  · exact h1 L hle
  · exact h2 L (by omega)

end OMA.R_oeis_a244254_R1_H1_R1_H1_R1
