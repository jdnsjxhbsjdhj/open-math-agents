import Mathlib

/-! MathOverflow 119218: extensions of G by a module A and equivariant data.
Scope: algebraic (homotopy group level) model. From a normalized 2-cocycle c one builds a G action on
A times the augmentation ideal of the integral group ring, giving an equivariant short exact sequence,
and it has an equivariant additive splitting exactly when c is a coboundary. No spectra, no
equivariant stable homotopy theory is formalized. -/

namespace OMA.S_mo_119218

noncomputable def aug (G : Type) : AddSubgroup (G →₀ ℤ) :=
  (Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ))).toAddMonoidHom.ker

noncomputable def act {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (c : G → G → A) (g : G) (p : A × (G →₀ ℤ)) : A × (G →₀ ℤ) :=
  (g • p.1 + Finsupp.linearCombination ℤ (c g) p.2, Finsupp.mapDomain (fun h => g * h) p.2)

theorem main : ∀ (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] (c : G → G → A),
    (∀ g h k, g • c h k - c (g * h) k + c g (h * k) - c g h = 0) →
    (∀ g, c g 1 = 0) → (∀ h, c 1 h = 0) →
    (∀ (g : G), ∀ ξ ∈ aug G, Finsupp.mapDomain (fun h => g * h) ξ ∈ aug G) ∧
    (∀ p : A × (G →₀ ℤ), p.2 ∈ aug G →
      act c 1 p = p ∧ ∀ g h : G, act c (g * h) p = act c g (act c h p)) ∧
    (∀ (g : G) (p q : A × (G →₀ ℤ)), act c g (p + q) = act c g p + act c g q) ∧
    ((∃ φ : (G →₀ ℤ) →+ A, ∀ (g : G), ∀ ξ ∈ aug G,
        act c g (φ ξ, ξ) =
          (φ (Finsupp.mapDomain (fun h => g * h) ξ), Finsupp.mapDomain (fun h => g * h) ξ)) ↔
      ∃ f : G → A, f 1 = 0 ∧ ∀ g h, c g h = g • f h - f (g * h) + f g) := by
  sorry

end OMA.S_mo_119218
