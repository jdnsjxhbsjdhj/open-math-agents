import Mathlib

namespace OMA.S_mo_346575

-- Finite group p = 2 Parseval identity for the algebraic crossed product. The state applied to the identity coefficient of x* y is the sum of coefficient pairings. We use only linearity and invariance. No general p completion or identification is asserted.
noncomputable def conv {G A : Type} [Group G] [Fintype G] [Ring A]
    (α : G → A → A) (x y : G → A) (k : G) :=
  ∑ g : G, x g * α g (y (g⁻¹ * k))

def adj {G A : Type} [Group G] [Star A] (α : G → A → A) (x : G → A) (g : G) :=
  α g (star (x g⁻¹))

theorem main : ∀ {G A : Type} [Group G] [Fintype G] [Ring A] [Star A]
    (α : G → A → A) (φ : A →+ ℂ) (x y : G → A),
    (∀ g a b, α g (a*b) = α g a * α g b) →
    (∀ g a, φ (α g a) = φ a) →
    φ (conv α (adj α x) y 1) = ∑ g : G, φ (star (x g) * y g) := by sorry

end OMA.S_mo_346575
