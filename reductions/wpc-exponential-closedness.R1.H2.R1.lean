import OMAReductions.R_wpc_exponential_closedness_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wpc_exponential_closedness_R1_H2_R1

open OMA.S_wpc_exponential_closedness
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 2 ≤ n → ∀ I : Ideal (PolyRing n),
    I ≠ ⊥ →
    I.IsPrime →
    (∏ i : Fin n, MvPolynomial.X (Sum.inr i)) ∉ I →
    (∀ (i : Fin n) (c : ℂ), MvPolynomial.X (Sum.inl i) - MvPolynomial.C c ∉ I) →
    (∀ (i : Fin n) (c : ℂ), MvPolynomial.X (Sum.inr i) - MvPolynomial.C c ∉ I) →
    IsAdditivelyFree I →
    IsMultiplicativelyFree I →
    IsRotund I →
    ∃ z : Fin n → ℂ,
      ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 2 ≤ n → ∀ I : Ideal (PolyRing n),
    I ≠ ⊥ →
    I.IsPrime →
    (∏ i : Fin n, MvPolynomial.X (Sum.inr i)) ∉ I →
    (∀ (i : Fin n) (c : ℂ), MvPolynomial.X (Sum.inl i) - MvPolynomial.C c ∉ I) →
    (∀ (i : Fin n) (c : ℂ), MvPolynomial.X (Sum.inr i) - MvPolynomial.C c ∉ I) →
    IsAdditivelyFree I →
    IsMultiplicativelyFree I →
    IsRotund I →
    ∃ z : Fin n → ℂ,
      ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

theorem main : H1 → H2 → OMA.R_wpc_exponential_closedness_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_wpc_exponential_closedness_R1_H2_R1
