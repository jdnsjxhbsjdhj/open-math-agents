import Mathlib

/- Injectivity of the l-adic regulator map on S-units for Spec Z[1/N] in bidegree (1,1): distinct primes in a finite set S are multiplicatively independent in Q, so the p-adic valuation map identifies S-units mod torsion tensored with Q with Q^S, and its base change to Q_l is injective. Higher bidegrees (i,j) and general smooth quasi-projective schemes remain open. -/
namespace OMA.S_mo_297612

theorem main :
    ∀ (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
      (l : ℕ) [Fact (Nat.Prime l)],
      (∀ e : S → ℤ, (∏ p : S, ((p.1 : ℚ) ^ (e p))) = 1 → e = 0) ∧
      Function.Injective (fun v : S → ℚ => fun p : S => (algebraMap ℚ ℚ_[l]) (v p)) ∧
      Function.Injective
        ((LinearMap.id : (S → ℚ) →ₗ[ℚ] (S → ℚ)).baseChange ℚ_[l]) := by
  sorry

end OMA.S_mo_297612
