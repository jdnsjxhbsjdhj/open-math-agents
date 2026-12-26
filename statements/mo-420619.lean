import Mathlib

/-!
# Central Extensions, 2-Cocycles, and `G`-Gerbe / Azumaya Obstructions (MO 420619)

Source: https://mathoverflow.net/q/420619
Claims live in Question body and Comments C[0]–C[2]:
- Question notes that Azumaya algebras up to Morita equivalence embed into `H²(X, 𝔾_m)` classifying
  `𝔾_m`-gerbes, and asks what plays the analogous role for `G`-gerbes.
- Comments C[0]–C[2] note that for a commutative group (scheme) `G`, a central extension
  `1 → G → H → K → 1` together with a `K`-torsor produces a `G`-gerbe (for `K = PGL_n`, a
  `PGL_n`-torsor corresponds to a rank-`n` Azumaya algebra), classified by `H²(K, G)`.

Conventions mapped to Mathlib:
- Given groups `G, H, K : Type u` and a central extension `1 → G —ι→ H —π→ K → 1` (`ι` injective,
  `π` surjective, `ι.range = π.ker`, and `∀ g h, ι g * h = h * ι g`):
  1. `G` is automatically commutative (`∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁`).
  2. Every normalized section `s : K → H` (`s 1 = 1` and `∀ k, π (s k) = k`) produces a unique
     normalized 2-cocycle `c : K → K → G` (`ι (c k₁ k₂) = s k₁ * s k₂ * (s (k₁ * k₂))⁻¹`)
     satisfying `c 1 k = 1`, `c k 1 = 1`, and `c k₁ k₂ * c (k₁ * k₂) k₃ = c k₂ k₃ * c k₁ (k₂ * k₃)`.
  3. Changing the section by `t : K → G` (`t 1 = 1`, `s' k = ι (t k) * s k`) shifts `c` by the
     2-coboundary `t k₁ * t k₂ * (t (k₁ * k₂))⁻¹`.
  4. The central extension splits (`∃ σ : K →* H, ∀ k, π (σ k) = k`) if and only if `c` is a
     2-coboundary (`∃ t : K → G, t 1 = 1 ∧ ∀ k₁ k₂, c k₁ k₂ = t k₁ * t k₂ * (t (k₁ * k₂))⁻¹`).
- Concrete `GL_n / PGL_n` central extension: for any field `F : Type u` and any `n : ℕ` with
  `1 ≤ n`, the scalar embedding `Fˣ →* GL (Fin n) F` (`u ↦ u • 1`) has image equal to the center
  of `GL (Fin n) F`, yielding a central extension `1 → Fˣ → GL (Fin n) F → PGL_n(F) → 1`.
- Concrete non-split witness: the quaternion extension `1 → ZMod 2 → QuaternionGroup 2 →
  Multiplicative (ZMod 2 × ZMod 2) → 1` is a central extension that does NOT split (no section
  homomorphism exists, so its 2-cocycle class in `H²(V₄, ℤ/2ℤ)` is nontrivial).

What is not stated: the étale-cohomological Brauer map `Br(X) → H²_ét(X, 𝔾_m)`, derived Azumaya
algebras, or non-abelian `G`-gerbes (bands/2-stacks) over general schemes.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_420619

/-- Predicate asserting that `1 → G —ι→ H —π→ K → 1` is a central group extension. -/
def IsCentralExt {G H K : Type u} [Group G] [Group H] [Group K]
    (ι : G →* H) (π : H →* K) : Prop :=
  Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
    ∀ (g : G) (h : H), ι g * h = h * ι g

/-- Normalized 2-cocycle condition for a central extension of `K` by `G`. -/
def IsNorm2Cocycle {G K : Type u} [Group G] [Group K] (c : K → K → G) : Prop :=
  (∀ k : K, c 1 k = 1) ∧ (∀ k : K, c k 1 = 1) ∧
    ∀ k₁ k₂ k₃ : K, c k₁ k₂ * c (k₁ * k₂) k₃ = c k₂ k₃ * c k₁ (k₂ * k₃)

/-- Central extension 2-cocycle/coboundary/splitting theory, `1 → Fˣ → GL_n(F) → PGL_n(F) → 1`,
and non-split quaternion extension `1 → C₂ → Q₈ → V₄ → 1`. -/
theorem main : (∀ (G H K : Type u) [Group G] [Group H] [Group K] (ι : G →* H) (π : H →* K), IsCentralExt ι π → (∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁) ∧ (∀ (s : K → H), s 1 = 1 → (∀ k, π (s k) = k) → ∃! c : K → K → G, (∀ k₁ k₂, ι (c k₁ k₂) = s k₁ * s k₂ * (s (k₁ * k₂))⁻¹) ∧ IsNorm2Cocycle c ∧ (∀ (t : K → G), t 1 = 1 → ∀ (c' : K → K → G), (∀ k₁ k₂, ι (c' k₁ k₂) = (ι (t k₁) * s k₁) * (ι (t k₂) * s k₂) * (ι (t (k₁ * k₂)) * s (k₁ * k₂))⁻¹) → ∀ k₁ k₂, c' k₁ k₂ = t k₁ * t k₂ * (t (k₁ * k₂))⁻¹ * c k₁ k₂) ∧ ((∃ σ : K →* H, ∀ k, π (σ k) = k) ↔ ∃ t : K → G, t 1 = 1 ∧ ∀ k₁ k₂, c k₁ k₂ = t k₁ * t k₂ * (t (k₁ * k₂))⁻¹))) ∧ (∀ (F : Type u) [Field F] (n : ℕ), 1 ≤ n → ∃ (ι : Fˣ →* Matrix.GeneralLinearGroup (Fin n) F), IsCentralExt ι (QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F)))) ∧ (∃ (ι : Multiplicative (ZMod 2) →* QuaternionGroup 2) (π : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2)), IsCentralExt ι π ∧ ¬ ∃ σ : Multiplicative (ZMod 2 × ZMod 2) →* QuaternionGroup 2, ∀ k, π (σ k) = k) := by sorry

end OMA.S_mo_420619
