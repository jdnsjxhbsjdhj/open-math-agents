import OMAReductions.R_oeis_a342965_R1

/-!
Split tail 10 ≤ k at k = 310.
-/

namespace OMA.R_oeis_a342965_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k → k ≤ 310 → (k % 4 = 0 ∨ k % 4 = 3) →
    ∃ (σ : Equiv.Perm (Fin (k + 1))) (r : ℕ),
      (∑ t : Fin k, ((σ t.castSucc : ℕ) + 1) ^ ((σ t.succ : ℕ) + 1)) +
        ((σ (Fin.last k) : ℕ) + 1) ^ (k + 2) +
        (k + 2) ^ ((σ 0 : ℕ) + 1) = (2 * r + 1) * (2 * r + 1)

def H2 : Prop :=
  ∀ k : ℕ, 310 < k → (k % 4 = 0 ∨ k % 4 = 3) →
    ∃ (σ : Equiv.Perm (Fin (k + 1))) (r : ℕ),
      (∑ t : Fin k, ((σ t.castSucc : ℕ) + 1) ^ ((σ t.succ : ℕ) + 1)) +
        ((σ (Fin.last k) : ℕ) + 1) ^ (k + 2) +
        (k + 2) ^ ((σ 0 : ℕ) + 1) = (2 * r + 1) * (2 * r + 1)

theorem main : H1 → H2 → OMA.R_oeis_a342965_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 310
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a342965_R1_H2_R1
