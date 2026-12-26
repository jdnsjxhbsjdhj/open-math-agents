import Mathlib

namespace OMA.S_mo_419296

/- For a surjection of groups modelling filling a link complement, a crossed homomorphism with coefficients pulled back from the filled group descends uniquely exactly when it vanishes on the kernel. This is the cocycle form of an unramified local condition. No topological realization or Selmer comparison is asserted. -/

theorem main : ∀ (G H A : Type) [Group G] [Group H] [AddCommGroup A]
    (π : G →* H) (ρ : H →* AddMonoid.End A) (z : G → A),
    Function.Surjective π →
    (∀ g h, z (g*h) = z g + ρ (π g) (z h)) →
    ((∀ g, π g = 1 → z g = 0) ↔
      ∃! w : H → A, (∀ h k, w (h*k) = w h + ρ h (w k)) ∧ ∀ g, w (π g) = z g) := by sorry

end OMA.S_mo_419296
