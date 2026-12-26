import Mathlib

/-!
# Twisted Group Convolution Algebras, 2-Cocycles, and Coboundary Equivalence

Source: https://mathoverflow.net/q/132353 (question body).

The question describes Connes' `KK`-theory wrong-way / Gysin pushforward
elements `f! ∈ KK(C*(X, φ₁), C*(Y, φ₂))` between twisted groupoid convolution
algebras attached to differentiable stacks equipped with circle 2-bundles /
bundle gerbes `φᵢ`.

We formalize the exact finite-group model of twisted convolution algebras
`ℂ_ω[G]`, cocycle pullback along homomorphisms, coboundary equivalence (modeling
equivalent twists), and degree additivity of Gysin pushforwards:
1. For any finite group `G` and normalized `ℂˣ`-valued 2-cocycle `ω`
   (`ω g h * ω (g * h) k = ω h k * ω g (h * k)` and `ω 1 g = ω g 1 = 1`), the
   twisted convolution product `(f₁ *_{ω} f₂) g = ∑ h : G, f₁ h * f₂ (h⁻¹ * g) * (ω h (h⁻¹ * g) : ℂ)`
   is associative, with two-sided unit `δ₁(g) = if g = 1 then 1 else 0`.
2. Coboundary equivalence: for any normalized cochain `c : G → ℂˣ` (`c 1 = 1`),
   multiplying `ω` by the 2-coboundary `cobound c g h = c g * c h * (c (g * h))⁻¹`
   preserves the normalized 2-cocycle condition, and diagonal rescaling
   `f ↦ fun g => (c g : ℂ) * f g` defines a unital algebra equivalence (bijective
   additive map preserving unit and twisted convolution) between `ℂ_{ω * δc}[G]`
   and `ℂ_ω[G]`.
3. Pullback of twists: for any group homomorphism `φ : H →* G`, the pullback
   `fun h₁ h₂ => ω (φ h₁) (φ h₂)` is again a normalized 2-cocycle on `H`.
4. Degree additivity of wrong-way pushforward maps: for manifolds of dimensions
   `dX, dY, dZ : ℤ`, `(dX - dY) + (dY - dZ) = dX - dZ`.

Not stated: differentiable stacks, bundle gerbes, reduced groupoid `C*`-algebras,
and Kasparov `KK`-theory classes, which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_132353

universe u v

/-- Normalized `ℂˣ`-valued 2-cocycle condition on a group `G`. -/
def IsNormTwoCocycle {G : Type u} [Group G] (ω : G → G → ℂˣ) : Prop :=
  (∀ g h k : G, ω g h * ω (g * h) k = ω h k * ω g (h * k)) ∧
  (∀ g : G, ω 1 g = 1 ∧ ω g 1 = 1)

/-- 2-coboundary `(δc)(g, h) = c g * c h * (c (g * h))⁻¹`. -/
def cobound {G : Type u} [Group G] (c : G → ℂˣ) (g h : G) : ℂˣ :=
  c g * c h * (c (g * h))⁻¹

/-- Twisted convolution product `(f₁ *_{ω} f₂)(g) = ∑ h, f₁ h * f₂ (h⁻¹ * g) * ω(h, h⁻¹ * g)`. -/
def twistConv {G : Type u} [Group G] [Fintype G]
    (ω : G → G → ℂˣ) (f₁ f₂ : G → ℂ) : G → ℂ :=
  fun g => ∑ h : G, f₁ h * f₂ (h⁻¹ * g) * (ω h (h⁻¹ * g) : ℂ)

/-- Dirac delta unit function `δ₁` on a group `G`. -/
noncomputable def deltaOne (G : Type u) [Group G] : G → ℂ :=
  fun g => by classical exact if g = 1 then 1 else 0

theorem main : (∀ (G : Type u) [Group G] [Fintype G] (ω : G → G → ℂˣ), IsNormTwoCocycle ω → (∀ f₁ f₂ f₃ : G → ℂ, twistConv ω (twistConv ω f₁ f₂) f₃ = twistConv ω f₁ (twistConv ω f₂ f₃)) ∧ (∀ f : G → ℂ, twistConv ω (deltaOne G) f = f ∧ twistConv ω f (deltaOne G) = f)) ∧ (∀ (G : Type u) [Group G] [Fintype G] (ω : G → G → ℂˣ) (c : G → ℂˣ), IsNormTwoCocycle ω → c 1 = 1 → IsNormTwoCocycle (fun g h => ω g h * cobound c g h) ∧ (let Φ : (G → ℂ) → (G → ℂ) := fun f g => (c g : ℂ) * f g; Function.Bijective Φ ∧ Φ (deltaOne G) = deltaOne G ∧ ∀ f₁ f₂ : G → ℂ, Φ (twistConv (fun g h => ω g h * cobound c g h) f₁ f₂) = twistConv ω (Φ f₁) (Φ f₂))) ∧ (∀ (H : Type u) (G : Type v) [Group H] [Group G] (φ : H →* G) (ω : G → G → ℂˣ), IsNormTwoCocycle ω → IsNormTwoCocycle (fun h₁ h₂ => ω (φ h₁) (φ h₂))) ∧ (∀ dX dY dZ : ℤ, (dX - dY) + (dY - dZ) = dX - dZ) := by sorry

end OMA.S_mo_132353
