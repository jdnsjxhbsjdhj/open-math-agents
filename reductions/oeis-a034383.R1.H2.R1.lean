import OMAReductions.R_oeis_a034383_R1

namespace OMA.R_oeis_a034383_R1_H2_R1

/-- Finite-prefix absorption for polynomial-exponent upper bounds over `n ≥ 2`. -/
def H1 : Prop :=
  ∀ (g e : ℕ → ℕ),
    (∃ N₀ K₀ : ℕ, ∀ n : ℕ, max 2 N₀ ≤ n → g n ^ 10 ≤ n ^ (e n ^ 2 + K₀)) →
    ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → g n ^ 10 ≤ n ^ (e n ^ 2 + K)

/-- Asymptotic Pyber upper bound for orders `n ≥ max 2 N₀`. -/
def H2 : Prop :=
  let g := fun n : ℕ =>
    Nat.card (Quot (fun A B : Group (Fin n) =>
      ∃ e : Equiv.Perm (Fin n), ∀ x y, e (A.mul x y) = B.mul (e x) (e y)))
  ∃ N₀ K₀ : ℕ, ∀ n : ℕ, max 2 N₀ ≤ n →
    g n ^ 10 ≤ n ^ ((n.primeFactors.sup n.factorization) ^ 2 + K₀)

theorem main : H1 → H2 → OMA.R_oeis_a034383_R1.H2 := by
  intro h1 h2
  exact h1 _ (fun n => n.primeFactors.sup n.factorization) h2

end OMA.R_oeis_a034383_R1_H2_R1
