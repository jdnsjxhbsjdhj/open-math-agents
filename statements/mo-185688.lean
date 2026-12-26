import Mathlib

/-! The mechanism behind the lemmas in Martens and Weil style proofs of Torelli. A curve is recorded
by the data used in such proofs: the group Pic of divisor classes, the degree, the class P x of a point,
the dimension h D of the space of sections, the canonical class K and the genus g, subject to
Riemann Roch and the elementary facts about vanishing at points. -/

namespace OMA.S_mo_185688

/-- Classes of degree s with a nonzero section: the image of the s th symmetric power. -/
def W {Pic : Type} [AddCommGroup Pic] (deg : Pic →+ ℤ) (h : Pic → ℕ) (s : ℤ) : Set Pic :=
  {D | deg D = s ∧ 1 ≤ h D}

theorem main :
    (∀ (K X : Type) [Field K] [Nonempty X] (V : Submodule K (X → K)) [FiniteDimensional K V] (r : ℕ),
      (∀ q : Fin r → X, ∃ f ∈ V, f ≠ 0 ∧ ∀ i, f (q i) = 0) ↔ r + 1 ≤ Module.finrank K V) ∧
    (∀ (Pic X : Type) [AddCommGroup Pic] [Nonempty X] (deg : Pic →+ ℤ) (P : X → Pic)
        (h : Pic → ℕ) (K : Pic) (g : ℤ),
      (∀ x, deg (P x) = 1) →
      (∀ D, (h D : ℤ) - h (K - D) = deg D + 1 - g) →
      (∀ D, 1 ≤ h D ↔ ∃ (r : ℕ) (q : Fin r → X), D = ∑ i, P (q i)) →
      (∀ D x, h D ≤ h (D + P x) ∧ h (D + P x) ≤ h D + 1) →
      (∀ D x y, x ≠ y → h (D + P y) = h D → h (D + P y - P x) = h (D - P x)) →
      (∀ D (r : ℕ), r + 1 ≤ h D ↔ ∀ q : Fin r → X, 1 ≤ h (D - ∑ i, P (q i))) →
      (∀ (r : ℕ), (r : ℤ) ≤ g - 1 → ∀ a b : Pic,
        ((∀ D ∈ W deg h r, D + a - b ∈ W deg h (g - 1)) ↔ a - b ∈ W deg h (g - 1 - r))) ∧
      (2 ≤ g → ∀ x y : X, x ≠ y → ∀ D : Pic,
        (D ∈ W deg h (g - 1) ∧ D - (P x - P y) ∈ W deg h (g - 1)) ↔
          (D - P x ∈ W deg h (g - 2) ∨ K - P y - D ∈ W deg h (g - 2)))) := by
  sorry

end OMA.S_mo_185688
