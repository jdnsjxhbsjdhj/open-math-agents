import Mathlib

/- Elliptic-curve quadratic twist multiplicity over ℚ relevant to counting
isomorphism classes of elliptic curves with prescribed bad reduction. For a
short Weierstrass curve y^2 = x^3 + A x + B over ℚ with A, B ≠ 0 and nonzero
discriminant Δ = -16(4A^3 + 27B^2): admissible scaling (u^4 A, u^6 B) preserves
the j-invariant and scales Δ by u^12; the quadratic twist (d^2 A, d^3 B)
preserves j, scales Δ by d^6, and is ℚ-isomorphic to (d'^2 A, d'^3 B) iff
d'/d is a square in ℚ; and any finite set S of distinct primes produces
2^|S| pairwise non-ℚ-isomorphic twists with the same j-invariant. Does not
prove a uniform lower bound in the exact conductor N itself. -/
namespace OMA.S_mo_350291

def disc (A B : ℚ) : ℚ := -16 * (4 * A ^ 3 + 27 * B ^ 2)

def jInv (A B : ℚ) : ℚ := -1728 * (4 * A) ^ 3 / disc A B

def isIso (A B A' B' : ℚ) : Prop :=
  ∃ u : ℚ, u ≠ 0 ∧ A' = u ^ 4 * A ∧ B' = u ^ 6 * B

theorem main :
    (∀ (A B u : ℚ), u ≠ 0 →
      disc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * disc A B ∧
      jInv (u ^ 4 * A) (u ^ 6 * B) = jInv A B) ∧
    (∀ (A B d : ℚ), d ≠ 0 →
      disc (d ^ 2 * A) (d ^ 3 * B) = d ^ 6 * disc A B ∧
      jInv (d ^ 2 * A) (d ^ 3 * B) = jInv A B) ∧
    (∀ (A B d₁ d₂ : ℚ), A ≠ 0 → B ≠ 0 → d₁ ≠ 0 → d₂ ≠ 0 →
      (isIso (d₁ ^ 2 * A) (d₁ ^ 3 * B) (d₂ ^ 2 * A) (d₂ ^ 3 * B) ↔
        ∃ v : ℚ, v ≠ 0 ∧ d₂ / d₁ = v ^ 2)) ∧
    (∀ (A B : ℚ) (S : Finset ℕ), A ≠ 0 → B ≠ 0 → (∀ p ∈ S, Nat.Prime p) →
      ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset,
        isIso (((∏ p ∈ T₁, p : ℕ) : ℚ) ^ 2 * A) (((∏ p ∈ T₁, p : ℕ) : ℚ) ^ 3 * B)
              (((∏ p ∈ T₂, p : ℕ) : ℚ) ^ 2 * A) (((∏ p ∈ T₂, p : ℕ) : ℚ) ^ 3 * B) →
        T₁ = T₂) := by
  sorry

end OMA.S_mo_350291
