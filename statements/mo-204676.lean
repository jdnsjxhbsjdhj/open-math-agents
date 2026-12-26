import Mathlib

/- Obstruction to generating the 2-primary stable stems from the Hopf classes by primary operations alone.
   In any commutative ring whose elements eta (stem 1), nu (stem 3), sigma (stem 7) satisfy the classical
   Toda relations eta nu = 0, nu sigma = 0, eta^3 = 4 nu, nu^4 = 0, sigma^4 = 0, every integer multiple of a
   monomial of stem above 23 vanishes, hence so does every finite sum of such terms. So addition and
   composition products give nothing beyond stem 23, and higher operations such as Toda brackets are needed.
   The relations are hypotheses taken from the literature, graded signs are not modelled, and nothing is
   proved about the homotopy groups themselves or about Cohen bracket generation. -/
namespace OMA.S_mo_204676

theorem main : ∀ (R : Type) [CommRing R] (eta nu sigma : R),
    eta * nu = 0 → nu * sigma = 0 → eta ^ 3 = 4 * nu → nu ^ 4 = 0 → sigma ^ 4 = 0 →
    (∀ b c d : ℕ, 23 < b + 3 * c + 7 * d → eta ^ b * nu ^ c * sigma ^ d = 0) ∧
    (∀ (s : Finset (ℕ × ℕ × ℕ)) (k : ℕ × ℕ × ℕ → ℤ) (N : ℕ), 23 < N →
      (∀ m ∈ s, m.1 + 3 * m.2.1 + 7 * m.2.2 = N) →
      ∑ m ∈ s, (k m : R) * (eta ^ m.1 * nu ^ m.2.1 * sigma ^ m.2.2) = 0) := by
  sorry

end OMA.S_mo_204676
