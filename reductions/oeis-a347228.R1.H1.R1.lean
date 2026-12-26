import OMAReductions.R_oeis_a347228_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a347228_R1_H1_R1

open OMA.S_oeis_a347228

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime → p ≠ q → ∀ x : ℕ → ℕ → ℤ,
    x 0 0 = 1 →
    (∀ k, x (k+2) 0 = ((p+1:ℤ)^2-1)*(-(p+1:ℤ))^k) →
    (∀ k, x 0 (k+2) = ((q+1:ℤ)^2-1)*(-(q+1:ℤ))^k) →
    (∀ k, x 1 k = -(p+1:ℤ)*x 0 k) →
    (∀ k, x k 1 = -(q+1:ℤ)*x k 0) →
    (∀ i j : ℕ, 2 ≤ i → 2 ≤ j →
      ∑ r ∈ Finset.range (i+1), ∑ s ∈ Finset.range (j+1),
        (a344695 (p^(i-r)*q^(j-s)):ℤ)*x r s = 0) →
    ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → x i j ≠ 0

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime → p ≠ q → ∀ x : ℕ → ℕ → ℤ,
    x 0 0 = 1 →
    (∀ k, x (k+2) 0 = ((p+1:ℤ)^2-1)*(-(p+1:ℤ))^k) →
    (∀ k, x 0 (k+2) = ((q+1:ℤ)^2-1)*(-(q+1:ℤ))^k) →
    (∀ k, x 1 k = -(p+1:ℤ)*x 0 k) →
    (∀ k, x k 1 = -(q+1:ℤ)*x k 0) →
    (∀ i j : ℕ, 2 ≤ i → 2 ≤ j →
      ∑ r ∈ Finset.range (i+1), ∑ s ∈ Finset.range (j+1),
        (a344695 (p^(i-r)*q^(j-s)):ℤ)*x r s = 0) →
    ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → x i j ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a347228_R1.H1 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_oeis_a347228_R1_H1_R1
