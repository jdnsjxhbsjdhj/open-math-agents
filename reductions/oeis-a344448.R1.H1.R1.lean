import OMAReductions.R_oeis_a344448_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a344448_R1_H1_R1

open OMA.S_oeis_a344448

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → Set.Infinite
    {p : ℕ | p.Prime ∧ p % 3 = 2 ∧
      ∀ q : ℕ, q.Prime → q ≡ 1 [MOD 3 ^ (k + 1)] →
        q ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 →
        p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q ^ 3}

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Set.Infinite
    {p : ℕ | p.Prime ∧ p % 3 = 2 ∧
      ∀ q : ℕ, q.Prime → q ≡ 1 [MOD 3 ^ (k + 1)] →
        q ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 →
        p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q ^ 3}

theorem main : H1 → H2 → OMA.R_oeis_a344448_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a344448_R1_H1_R1
