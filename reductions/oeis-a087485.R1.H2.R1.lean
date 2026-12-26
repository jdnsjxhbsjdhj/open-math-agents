import OMAReductions.R_oeis_a087485_R1

namespace OMA.R_oeis_a087485_R1_H2_R1

open OMA.S_oeis_a087485

/-- Eliminates the signed factor-pair quantifiers `∃ u v : ℤ` and derives `0 < D * q - sigma x` from `p < q` and `0 < D`. -/
def H1 : Prop :=
  ∀ x p q : ℕ,
    0 < 2 * (x : ℤ) - sigma x → p < q → (sigma x : ℤ) < (2 * (x : ℤ) - sigma x) * p →
    ((2 * (x : ℤ) - sigma x) * p - sigma x) * ((2 * (x : ℤ) - sigma x) * q - sigma x) =
      2 * (x : ℤ) * sigma x + 6 * (2 * (x : ℤ) - sigma x) →
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧
      u * v = 2 * (x : ℤ) * sigma x + 6 * (2 * (x : ℤ) - sigma x) ∧
      u + sigma x = (2 * (x : ℤ) - sigma x) * p ∧ v + sigma x = (2 * (x : ℤ) - sigma x) * q

/-- Quantifier-reduced odd-core certificate in `(x, p, q)` alone. -/
def H2 : Prop :=
  ∃ x p q : ℕ,
    let D := 2 * (x : ℤ) - sigma x
    0 < x ∧ Odd x ∧ x.Coprime 5 ∧ 0 < D ∧
    5 < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ x.Coprime p ∧ x.Coprime q ∧
    (sigma x : ℤ) < D * p ∧
    (D * p - sigma x) * (D * q - sigma x) = 2 * (x : ℤ) * sigma x + 6 * D

theorem main : H1 → H2 → OMA.R_oeis_a087485_R1.H2 := by
  rintro h1 ⟨x, p, q, hx, hodd, hcop5, hD, hp5, hpq, hpp, hpq_pr, hcp, hcq, hlt, hmul⟩
  obtain ⟨u, v, hu, hv, huv, hcu, hcv⟩ := h1 x p q hD hpq hlt hmul
  exact ⟨x, p, q, u, v, hx, hodd, hcop5, hD, hp5, hpq, hpp, hpq_pr, hcp, hcq, hu, hv, huv, hcu, hcv⟩

end OMA.R_oeis_a087485_R1_H2_R1
