import Mathlib

namespace OMA.S_mo_146080

-- Integral lifting criterion for an ordinary filtration. In the quotient lattice, a rational coboundary with p-power denominator is integral if there are no fixed vectors modulo p and multiplication by p is injective. The regulator and these arithmetic hypotheses are external.

def NoFixedMod (G M : Type) [AddCommGroup M] (p : ℕ) (ρ : G → M →+ M) : Prop :=
  ∀ x, (∀ g, ∃ y, ρ g x - x = p • y) → ∃ z, x = p • z

theorem main : ∀ (G M : Type) [AddCommGroup M] (p : ℕ) (ρ : G → M →+ M)
    (_inj : Function.Injective (fun x : M => p • x))
    (_fixed : NoFixedMod G M p ρ) (c : G → M) (n : ℕ),
    (∃ x, ∀ g, ρ g x - x = (p^n) • c g) →
    ∃ z, ∀ g, ρ g z - z = c g := by
  sorry

end OMA.S_mo_146080
