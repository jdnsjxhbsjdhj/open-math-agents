import Mathlib

/- Orbifold first Chern classes over the classifying orbifold of a finite group, with integer coefficients. Every integer two cocycle is the coboundary of a rational cochain, a character modulo integers; it vanishes integrally exactly when that cochain is integral, the cochain is unique for each cocycle, and every such cochain produces a cocycle. So integral classes are characters into the rationals mod integers, although all rational classes vanish. Scope: point orbifolds with trivial coefficients and degree two; no general orbifold and no higher Chern classes. -/
namespace OMA.S_mo_236643

def IsCocycle (G : Type) [Group G] (c : G → G → ℤ) : Prop :=
  ∀ g h k, c h k - c (g * h) k + c g (h * k) - c g h = 0

def Transgresses (G : Type) [Group G] (c : G → G → ℤ) (f : G → ℚ) : Prop :=
  ∀ g h, (c g h : ℚ) = f g + f h - f (g * h)

theorem main : ∀ (G : Type) [Group G] [Fintype G],
    (∀ c : G → G → ℤ, IsCocycle G c → ∃! f : G → ℚ, Transgresses G c f) ∧
    (∀ (c : G → G → ℤ) (f : G → ℚ), Transgresses G c f →
      IsCocycle G c ∧
      ((∃ b : G → ℤ, ∀ g h, c g h = b g + b h - b (g * h)) ↔ ∀ g, ∃ n : ℤ, f g = n)) ∧
    (∀ f : G → ℚ, (∀ g h, ∃ n : ℤ, f g + f h - f (g * h) = n) →
      ∃ c : G → G → ℤ, Transgresses G c f) := by
  sorry

end OMA.S_mo_236643
