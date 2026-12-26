import Mathlib

/-!
Source: https://mathoverflow.net/questions/450344
Credit: @Kay0k1

Algebraic reduction of cocycle rigidity on a transitive action. For a
prescribed homomorphism, a transfer exists exactly when its restriction
to a point stabilizer agrees up to one conjugation with the cocycle there.
The construction transports the conjugator along a choice of representatives.
This is pointwise, not a measurable extension theorem or full Zimmer rigidity.
-/

namespace OMA.S_mo_450344

def Cocycle {G H X : Type} [Group G] [Group H] [MulAction G X]
    (a : G → X → H) : Prop :=
  ∀ g h x, a (g * h) x = a g (h • x) * a h x

theorem main :
    ∀ (G H X : Type) [Group G] [Group H] [MulAction G X]
      (x : X), (∀ y : X, ∃ g : G, g • x = y) →
      ∀ (a : G → X → H), Cocycle a → ∀ ρ : G →* H,
      (∃ b : X → H, ∀ g y, a g y = b (g • y) * ρ g * (b y)⁻¹) ↔
      ∃ c : H, ∀ g : G, g • x = x → a g x = c * ρ g * c⁻¹ := by
  sorry

end OMA.S_mo_450344
