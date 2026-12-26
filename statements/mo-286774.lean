import Mathlib

/-!
# A Hodge class on one fibre need not extend to a flat section: the family of squares of elliptic curves

Source: https://mathoverflow.net/questions/286774
Credit: @Kay0k1

The post argues as follows.  Every smooth projective X is a fibre of a family over a connected base that has another fibre
defined over ℚ.  By Principle B of Deligne, a flat section that is an absolute Hodge class at one point is so at all points.
So, if Hodge classes are absolute on varieties over ℚ, they are absolute on X.  This uses that a Hodge class on the fibre X is
the value of a flat section, and that this section is a Hodge class on the other fibre.  main shows that both can fail.

* The family has the fibre E_τ × E_τ, where E_τ = ℂ / (ℤ τ + ℤ), over τ in the upper half plane ℍ, or over a quotient of ℍ.
* The part H¹ ⊗ H¹ of H² of the fibre, up to a Tate twist, is the space of rational endomorphisms M of H₁(E_τ).  In the basis
  τ, 1 of the lattice it is the space of rational 2 × 2 matrices.  A flat section over ℍ is a constant matrix.
* M is a Hodge class if it preserves the Hodge filtration, the line spanned by the vector (τ, 1).
* An element γ of SL(2, ℤ) identifies the fibres at τ and γ τ and acts on classes by conjugation.  So the flat sections over
  the quotient of ℍ by a subgroup Γ are the matrices fixed by conjugation with all elements of Γ.
-/

namespace OMA.S_mo_286774

open UpperHalfPlane Matrix

/-- The vector that spans the Hodge filtration of the fibre at τ. -/
noncomputable def period (τ : ℍ) : Fin 2 → ℂ := ![(τ : ℂ), 1]

/-- The rational class M is a Hodge class on the fibre at τ. -/
def IsHodge (M : Matrix (Fin 2) (Fin 2) ℚ) (τ : ℍ) : Prop :=
  ∃ c : ℂ, (M.map (algebraMap ℚ ℂ)) *ᵥ period τ = c • period τ

/-- The action of SL(2, ℤ) on rational classes. -/
def act (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) * M *
    ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)

/-- M is a flat section over the quotient of ℍ by Γ. -/
def IsFlat (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (M : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  ∀ γ ∈ Γ, act γ M = M

theorem main :
    -- the identification of the fibres at τ and γ τ respects Hodge classes
    (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Matrix (Fin 2) (Fin 2) ℚ) (τ : ℍ),
      IsHodge M τ ↔ IsHodge (act γ M) (γ • τ)) ∧
    -- a class that is not a multiple of the identity is a Hodge class on at most one fibre over ℍ
    (∀ M : Matrix (Fin 2) (Fin 2) ℚ, (∀ q : ℚ, M ≠ q • (1 : Matrix (Fin 2) (Fin 2) ℚ)) →
      ∀ τ σ : ℍ, IsHodge M τ → IsHodge M σ → τ = σ) ∧
    -- after any finite cover of the modular curve, the flat sections are the multiples of the identity
    (∀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ), Γ.FiniteIndex →
      ∀ M : Matrix (Fin 2) (Fin 2) ℚ, IsFlat Γ M ↔ ∃ q : ℚ, M = q • (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∧
    -- on the fibre at i there is a Hodge class which is not a value of such a flat section
    (∃ M : Matrix (Fin 2) (Fin 2) ℚ, IsHodge M UpperHalfPlane.I ∧
      ∀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ), Γ.FiniteIndex → ¬ IsFlat Γ M) := by
  sorry

end OMA.S_mo_286774
