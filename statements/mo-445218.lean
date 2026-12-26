import Mathlib

/-!
# Field automorphisms of the p-adic complex numbers do not respect the norm

Source: https://mathoverflow.net/questions/445218

The post observes that topological invariants of Berkovich analytifications over ℂ_p cannot be compared with
purely algebraic invariants the way they can over ℂ: an elliptic curve over ℂ_p has contractible analytification
when its j-invariant is integral and a circle otherwise, but for two transcendental j-invariants there is a
field automorphism of ℂ_p sending one to the other, and one may be integral while the other is not. It then asks
(1) for a comparison that takes the reduction into account and (2) for a topological space containing X(ℂ_p)
for which the comparison theorems known over ℂ hold.

main formalizes the obstruction used in the post and one answer to (2), for every prime p.

(a) Any two elements of ℂ_p that are transcendental over ℚ are exchanged by a field automorphism of ℂ_p.
(b) There are transcendental elements of norm at most 1 and transcendental elements of norm greater than 1.
(c) Hence every transcendental j has a conjugate of norm at most 1 and a conjugate of norm greater than 1
    under field automorphisms: integrality of a transcendental j-invariant, so the reduction type, is never
    preserved by all field automorphisms of ℂ_p.
(d) ℂ_p is isomorphic to ℂ as a field. Through such an isomorphism the set X(ℂ_p) of a variety X over ℂ_p
    becomes the set of complex points of a complex variety and so carries a topology for which the classical
    comparison theorems hold; by (c) no such topology is compatible with the p-adic one or independent of
    the chosen isomorphism.

Scope: elliptic curves, j-invariants, Berkovich spaces and their homotopy types do not occur in the Lean
statement; only the field-theoretic facts (a) to (d) are stated. Question (1) of the post is not formalized.
-/

namespace OMA.S_mo_445218

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      -- (a) transcendental elements are conjugate under field automorphisms
      (∀ j₁ j₂ : ℂ_[p], Transcendental ℚ j₁ → Transcendental ℚ j₂ →
        ∃ σ : ℂ_[p] ≃+* ℂ_[p], σ j₁ = j₂) ∧
      -- (b) there are transcendental elements inside and outside the closed unit disc
      (∃ j₁ j₂ : ℂ_[p], Transcendental ℚ j₁ ∧ Transcendental ℚ j₂ ∧ ‖j₁‖ ≤ 1 ∧ 1 < ‖j₂‖) ∧
      -- (c) integrality of a transcendental element is never invariant under field automorphisms
      (∀ j : ℂ_[p], Transcendental ℚ j →
        (∃ σ : ℂ_[p] ≃+* ℂ_[p], ‖σ j‖ ≤ 1) ∧ (∃ σ : ℂ_[p] ≃+* ℂ_[p], 1 < ‖σ j‖)) ∧
      -- (d) the fields ℂ_p and ℂ are isomorphic
      Nonempty (ℂ_[p] ≃+* ℂ) := by
  sorry

end OMA.S_mo_445218
