import Mathlib

/- Cotangent complexes of Artin stacks: projective system or single object?

   Laumon-Moret-Bailly and Olsson define the cotangent complex as a projective system (K_n) in the derived
   category, where K_n has cohomology only in degrees >= -n and K_(n+1) -> K_n is an isomorphism on
   cohomology in degrees >= -n, so that K_n plays the role of the truncation in degrees >= -n. The question
   is whether one may equally regard it as one object of the derived category, and whether a limit is taken.

   The theorem answers this for complexes of modules over an arbitrary ring, without boundedness:
   1. every such system has a limit L: a complex with maps p_n to K_n, compatible up to homotopy with the
      transition maps, which are isomorphisms on cohomology in degrees >= -n. So the system is
      the system of truncations of the single object L;
   2. L is unique: if M is another complex with homotopy compatible maps q_n of the same kind, there is a map
      f : M -> L with f p_n = q_n for all n, and every such f is a quasi-isomorphism.
   So the two definitions carry the same information, and the passage from the system to the object is
   the homotopy limit.

   Scope: modules over a ring, that is, the situation on one affine chart, with the system given by actual
   maps of complexes. On the lisse-etale site the same argument needs that countable products are exact on
   the sheaves considered (as for quasi-coherent cohomology over a chart), which is not proved here. -/
namespace OMA.S_mo_365414

open CategoryTheory

theorem main : ∀ (R : Type) [Ring R] (K : ℕ → CochainComplex (ModuleCat.{0} R) ℤ)
    (π : ∀ n, K (n + 1) ⟶ K n),
    (∀ (n : ℕ) (i : ℤ), i < -(n : ℤ) → (K n).ExactAt i) →
    (∀ (n : ℕ) (i : ℤ), -(n : ℤ) ≤ i → QuasiIsoAt (π n) i) →
    ∃ (L : CochainComplex (ModuleCat.{0} R) ℤ) (p : ∀ n, L ⟶ K n),
      (∀ n, Nonempty (Homotopy (p (n + 1) ≫ π n) (p n))) ∧
      (∀ (n : ℕ) (i : ℤ), -(n : ℤ) ≤ i → QuasiIsoAt (p n) i) ∧
      ∀ (M : CochainComplex (ModuleCat.{0} R) ℤ) (q : ∀ n, M ⟶ K n),
        (∀ n, Nonempty (Homotopy (q (n + 1) ≫ π n) (q n))) →
        (∀ (n : ℕ) (i : ℤ), -(n : ℤ) ≤ i → QuasiIsoAt (q n) i) →
        (∃ f : M ⟶ L, ∀ n, f ≫ p n = q n) ∧
        ∀ f : M ⟶ L, (∀ n, Nonempty (Homotopy (f ≫ p n) (q n))) → QuasiIso f := by
  sorry

end OMA.S_mo_365414
