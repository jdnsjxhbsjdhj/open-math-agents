import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) → Squarefree n →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p * r) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ n = p * q * r) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n + 1 →
      ∃ e ∈ (n).divisors, 1 < e ∧ ℓ ^ (n + 1).factorization ℓ ∣ e - 1) →
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1

/-- A clash `Q ∣ d + 1`, `Q ∣ d e + 1` forces `Q ∣ e - 1`. -/

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) → Squarefree n →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p * r) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ n = p * q * r) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n + 1 →
      ∃ e ∈ (n).divisors, 1 < e ∧ ℓ ^ (n + 1).factorization ℓ ∣ e - 1) →
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1

/-- A clash `Q ∣ d + 1`, `Q ∣ d e + 1` forces `Q ∣ e - 1`. -/

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1
