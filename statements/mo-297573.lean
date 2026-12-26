import Mathlib

/-!
# Cap product with 2-handles from their attaching words (Fox calculus), and why it is correct

Source: https://mathoverflow.net/questions/297573

The post asks for an algorithm computing the cap product from a handle decomposition. We treat a
decomposition with one 0-handle, 1-handles indexed by a type and 2-handles attached along words in
the 1-handles, so that G, the quotient of the free group by the attaching words, is the fundamental
group. For a cellular 1-cochain alpha, capW alpha w is the Fox calculus chain: the sum over the
1-handles x of alpha applied to the Fox derivative of w by x, times x. main states that this is well
defined on the free group, computes the standard torus 2-cell, satisfies the product rule whose
defect is the cup product cocycle (g, h) -> a(g) b(h), is additive and conjugation invariant on the
relation subgroup after pairing with a cochain of G, and represents the cup product class of G:
for every set section s of the quotient map the cup product cocycle differs from the pairing with
the cap of the relator s(x) s(y) s(xy)^(-1) by an explicit coboundary.
-/

namespace OMA.S_mo_297573

/-- Sign of a letter: true is a 1-handle, false its inverse. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- Class of a word in the cellular 1-chains, the free abelian group on the 1-handles. -/
noncomputable def ab {ι : Type} : List (ι × Bool) → (ι →₀ ℤ)
  | [] => 0
  | (x, s) :: t => Finsupp.single x (sgn s) + ab t

/-- Value of a cellular 1-cochain on a word. -/
def ev {ι : Type} (α : ι → ℤ) : List (ι × Bool) → ℤ
  | [] => 0
  | (x, s) :: t => sgn s * α x + ev α t

/-- Cap product of the 1-cochain with the 2-handle attached along the word, as a cellular 1-chain:
each letter contributes its 1-handle with coefficient the value of the cochain on the part of the
word before it (for an inverse letter: minus the value on the part up to and including it). -/
noncomputable def capW {ι : Type} (α : ι → ℤ) : List (ι × Bool) → (ι →₀ ℤ)
  | [] => 0
  | (x, s) :: t => Finsupp.single x (if s then 0 else α x) + (sgn s * α x) • ab t + capW α t

/-- Evaluation of a cellular 1-cochain on a cellular 1-chain. -/
noncomputable def pair {ι : Type} (β : ι → ℤ) (c : ι →₀ ℤ) : ℤ :=
  Finsupp.linearCombination ℤ β c

theorem main : ∀ (ι : Type) (α : ι → ℤ),
    ∃ C : FreeGroup ι → (ι →₀ ℤ),
      (∀ L : List (ι × Bool), C (FreeGroup.mk L) = capW α L) ∧
      (∀ x y : ι, C (FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹) =
          Finsupp.single y (α x) - Finsupp.single x (α y)) ∧
      ∀ (G : Type) [Group G] (π : FreeGroup ι →* G) (a b : G → ℤ) (β : ι → ℤ),
        (∀ x y : G, a (x * y) = a x + a y) → (∀ x y : G, b (x * y) = b x + b y) →
        (∀ i, a (π (FreeGroup.of i)) = α i) → (∀ i, b (π (FreeGroup.of i)) = β i) →
        (∀ u v : FreeGroup ι,
            pair β (C (u * v)) = pair β (C u) + pair β (C v) + a (π u) * b (π v)) ∧
        (∀ r r2 : FreeGroup ι, π r = 1 → π r2 = 1 →
            pair β (C (r * r2)) = pair β (C r) + pair β (C r2)) ∧
        (∀ g r : FreeGroup ι, π r = 1 → pair β (C (g * r * g⁻¹)) = pair β (C r)) ∧
        (∀ s : G → FreeGroup ι, (∀ x, π (s x) = x) → ∀ x y : G,
            a x * b y = pair β (C (s x * s y * (s (x * y))⁻¹)) +
              (pair β (C (s (x * y))) - pair β (C (s x)) - pair β (C (s y)))) := by
  sorry

end OMA.S_mo_297573
