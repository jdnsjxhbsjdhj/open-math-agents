import OMAReductions.R_mo_476702_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_476702_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → ∀ n : ℕ, 3 < n → 2 * p ≤ n →
    p ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial →
    (∀ q : ℕ, q.Prime → q ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial → q ≤ p) →
    (∑ k ∈ Finset.Icc 1 (2 * p - 1), k.factorial).factorization p = 1

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → ∀ n : ℕ, 3 < n → 2 * p ≤ n →
    p ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial →
    (∀ q : ℕ, q.Prime → q ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial → q ≤ p) →
    (∑ k ∈ Finset.Icc 1 (2 * p - 1), k.factorial).factorization p = 1

theorem main : H1 → H2 → OMA.R_mo_476702_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_mo_476702_R1_H2_R1
