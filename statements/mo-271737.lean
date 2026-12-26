import Mathlib

/-!
# Parabolic–Levi Correspondence and Lusztig's Map `f₂ : π_P⁻¹(C₁) ∩ C → C₁`

Source: https://mathoverflow.net/q/271737
Claim lives in the question body of MathOverflow #271737 (discussing
Proposition 6.3 of Lusztig's *Intersection cohomology complexes on a reductive
group*, Invent. Math. 75): for parabolic subgroups `P ⊇ P̃`, unipotent radicals
`U ◁ P`, `Ũ ◁ P̃`, quotient projections `π_P : P → P/U`, conjugacy classes
`C ⊆ G` and `C₁ ⊆ P/U`, and the map `f₂ : π_P⁻¹(C₁) ∩ C → C₁`.

Conventions mapped to Mathlib:
- Quotient groups `P ⧸ U` and `QuotientGroup.mk'`.
- Levi complement `L ≤ P` with `L ⊓ U = ⊥` and `L ⊔ U = ⊤`.
- Conjugacy classes `ConjClasses` / `IsConj` (`∃ p, p * x * p⁻¹ = y`).
- Centralizer `Subgroup.centralizer {x}`.

We prove:
1. If `U ◁ P` and `L ≤ P` is a Levi complement (`L ⊓ U = ⊥`, `L ⊔ U = ⊤`),
   then `π_P` restricts to a group isomorphism `L ≃* P ⧸ U`.
2. For any `G`-conjugacy class `C` and `(P ⧸ U)`-conjugacy class `C₁`, the
   correspondence locus `F = {p : P | (p : G) ∈ C ∧ π_P p ∈ C₁}` is
   `P`-conjugation invariant, `f₂ : F → C₁` is `P`-equivariant, and all fibers
   of `f₂` are in bijection (so `f₂` is surjective whenever `F` is nonempty).
3. For nested parabolics `P̃ ≤ P` with `U ≤ Ũ`, `U ◁ P̃` and the third
   isomorphism identifies `(P̃ / U) / (Ũ / U) ≃* P̃ / Ũ`.
4. For any lift `x ∈ F` of `g₁ ∈ C₁`, `π_P` maps the centralizer `Z_P(x)`
   into `Z_{P/U}(g₁)`.

Not stated here: intersection cohomology complexes, perverse sheaves, or the
uniqueness of Lusztig's cuspidal support triple `(L, C₁, ℰ₁)`.

Credit: @yhay81
-/

namespace OMA.S_mo_271737

universe u

/-- Lusztig correspondence locus `π_P⁻¹(C₁) ∩ C` inside `P`. -/
def lusztigFiber {G : Type u} [Group G] (P : Subgroup G) (U : Subgroup P) [U.Normal]
    (C : Set G) (C₁ : Set (P ⧸ U)) : Set P :=
  {p : P | (p : G) ∈ C ∧ QuotientGroup.mk' U p ∈ C₁}

/-- Map `f₂ : π_P⁻¹(C₁) ∩ C → C₁` induced by `π_P`. -/
def f2 {G : Type u} [Group G] (P : Subgroup G) (U : Subgroup P) [U.Normal]
    (C : Set G) (C₁ : Set (P ⧸ U)) (x : lusztigFiber P U C C₁) : C₁ :=
  ⟨QuotientGroup.mk' U x.1, x.2.2⟩

theorem main : (∀ (G : Type u) [Group G] (P : Subgroup G) (U L : Subgroup P) [U.Normal], L ⊓ U = ⊥ → L ⊔ U = ⊤ → Nonempty (L ≃* (P ⧸ U))) ∧ (∀ (G : Type u) [Group G] (P : Subgroup G) (U : Subgroup P) [U.Normal] (x0 : G) (y0 : P ⧸ U), let C : Set G := {x | ∃ g : G, g * x0 * g⁻¹ = x}; let C₁ : Set (P ⧸ U) := {y | ∃ q : P ⧸ U, q * y0 * q⁻¹ = y}; (∀ (p : P) (x : lusztigFiber P U C C₁), p * x.1 * p⁻¹ ∈ lusztigFiber P U C C₁ ∧ QuotientGroup.mk' U (p * x.1 * p⁻¹) = QuotientGroup.mk' U p * (f2 P U C C₁ x).1 * (QuotientGroup.mk' U p)⁻¹) ∧ ((lusztigFiber P U C C₁).Nonempty → Function.Surjective (f2 P U C C₁) ∧ ∀ y1 y2 : C₁, Nonempty ({x : lusztigFiber P U C C₁ // f2 P U C C₁ x = y1} ≃ {x : lusztigFiber P U C C₁ // f2 P U C C₁ x = y2}))) ∧ (∀ (G : Type u) [Group G] (Ptilde : Subgroup G) (U Utilde : Subgroup Ptilde) [U.Normal] [Utilde.Normal], U ≤ Utilde → Nonempty (((Ptilde ⧸ U) ⧸ Utilde.map (QuotientGroup.mk' U)) ≃* (Ptilde ⧸ Utilde))) ∧ (∀ (G : Type u) [Group G] (P : Subgroup G) (U : Subgroup P) [U.Normal] (x : P) (p : P), p ∈ Subgroup.centralizer ({x} : Set P) → QuotientGroup.mk' U p ∈ Subgroup.centralizer ({QuotientGroup.mk' U x} : Set (P ⧸ U))) := by sorry

end OMA.S_mo_271737
