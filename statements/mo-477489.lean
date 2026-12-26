import Mathlib

/-!
# Class-Group Action, Squaring Map, and `2`-Torsion on Connected Components

Source: https://mathoverflow.net/questions/477489 (question body on connected
components of a Hilbert modular surface indexed by `Cl(F)` and the isogeny map
`A ↦ A / A[𝔠]` shifting determinant class by `𝔠^{-2}`).

This statement formalizes three exact finite-abelian-group pillars (applicable
to `C = Cl(F)`):
1. **Orbit characterization under the squaring map:** for any commutative group
   `C`, letting `sq : C →* C` be `c ↦ c ^ 2`, we have `c₁` and `c₂` in the same
   coset of `sq.range` iff `∃ t : C, c₁ = c₂ * t ^ 2`, and `sq.ker` is the
   `2`-torsion subgroup `{c : C | c ^ 2 = 1}`.
2. **`|Cl(F)[2]| = |Cl(F) / Cl(F)^2|`:** for any finite commutative group `C`,
   `Nat.card sq.ker = Nat.card (C ⧸ sq.range)`.
3. **Isogeny shift bijection and stabilizer:** for any `c : C`, the map
   `d ↦ c⁻¹ ^ 2 * d` is a bijection on `C` preserving every coset of `sq.range`,
   and two elements `c₁, c₂ : C` induce the same shift map iff
   `c₁ * c₂⁻¹ ∈ sq.ker`.

What is not formalized: Hilbert modular surfaces, principally polarized abelian
surfaces with real multiplication by `𝒪_F`, or algebraic isomorphisms between
components.

Credit: @yhay81
-/

namespace OMA.S_mo_477489

theorem main : ∀ (C : Type) [CommGroup C] [Finite C], let sq : C →* C := { toFun := fun c ↦ c ^ 2, map_one' := by simp, map_mul' := fun a b ↦ by rw [mul_pow] }; (∀ c : C, c ∈ sq.ker ↔ c ^ 2 = 1) ∧ Nat.card sq.ker = Nat.card (C ⧸ sq.range) ∧ (∀ c : C, Function.Bijective (fun d : C ↦ (c ^ 2)⁻¹ * d) ∧ (∀ d : C, (QuotientGroup.mk ((c ^ 2)⁻¹ * d) : C ⧸ sq.range) = QuotientGroup.mk d)) ∧ (∀ c₁ c₂ : C, (∀ d : C, (c₁ ^ 2)⁻¹ * d = (c₂ ^ 2)⁻¹ * d) ↔ c₁ * c₂⁻¹ ∈ sq.ker) := by sorry

end OMA.S_mo_477489
