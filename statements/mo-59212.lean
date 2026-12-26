import Mathlib

namespace OMA.S_mo_59212

/- The group ring of the group of order two with coefficients in R. For R = Z this is the representation ring, that is K_0 of the classifying stack B(Z/2). -/
abbrev K (R : Type) [CommRing R] := AddMonoidAlgebra R (ZMod 2)

/- The class of the nontrivial character. -/
noncomputable def t (R : Type) [CommRing R] : K R := AddMonoidAlgebra.single 1 1

theorem main :
    (t ℚ * t ℚ = 1 ∧
      (∃ rank : K ℚ →ₐ[ℚ] ℚ, rank (t ℚ - 1) = 0) ∧
      (∀ n : ℕ, (t ℚ - 1) ^ (n + 1) ≠ 0) ∧
      (∃ e : K ℚ, e * e = e ∧ e ≠ 0 ∧ e ≠ 1)) ∧
    (∀ (k G V W : Type) [CommRing k] [Group G] [Fintype G] [Invertible (Fintype.card G : k)]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (ρ : Representation k G V) (σ : Representation k G W) (f : V →ₗ[k] W),
      (∀ g v, f (ρ g v) = σ g (f v)) → Function.Surjective f →
        ∀ w : W, (∀ g, σ g w = w) → ∃ v : V, (∀ g, ρ g v = v) ∧ f v = w) ∧
    (∃ f : ZMod 2 × ZMod 2 →+ ZMod 2, Function.Surjective f ∧ (∀ v, f v.swap = f v) ∧
      ∀ v : ZMod 2 × ZMod 2, v.swap = v → f v = 0) := by
  sorry

end OMA.S_mo_59212
