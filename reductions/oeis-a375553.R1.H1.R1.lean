import OMAReductions.R_oeis_a375553_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_oeis_a375553_R1_H1_R1

open OMA.S_oeis_a375553

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q.Prime → q ≠ 2 → q ≠ 5 → ∀ M a N : ℕ, 0 < M → a.Coprime M →
    (concat (a + q) q).Coprime M →
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≡ a [MOD M] ∧ (concat (p + q) q).Prime

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q.Prime → q ≠ 2 → q ≠ 5 → ∀ M a N : ℕ, 0 < M → a.Coprime M →
    (concat (a + q) q).Coprime M →
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≡ a [MOD M] ∧ (concat (p + q) q).Prime

theorem main : H1 → H2 → OMA.R_oeis_a375553_R1.H1 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_oeis_a375553_R1_H1_R1
