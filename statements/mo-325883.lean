import Mathlib

/-!
# Constant-Term Projection Operator and Parabolic Normalization

Source: https://mathoverflow.net/questions/325883 (question body on the
constant-term map `φ ↦ φ_P`, `φ_P(g) = ∫_{N(ℚ)\N(𝔸)} φ(ng) dn`, from `𝒜_G(G)` to
`𝒜_P(G)` for a parabolic subgroup `P = N M`).

This statement formalizes two exact structural pillars:
1. **Projection properties of the constant-term operator:** let `G` be a group,
   `N : Subgroup G`, and `I : (N → ℂ) →ₗ[ℂ] ℂ` a right-`N`-invariant normalized
   averaging functional (abstracting `∫_{N(ℚ)\N(𝔸)} · dn`):
   `∀ (n₀ : N) (f : N → ℂ), I (fun n ↦ f (n * n₀)) = I f` and `∀ c, I (fun _ ↦ c) = c`.
   Setting `constTerm φ g := I (fun n : N ↦ φ ((n : G) * g))` yields a `ℂ`-linear
   idempotent projection onto the subspace of left-`N`-invariant functions
   (in particular `constTerm` is surjective onto left-`N`-invariant functions,
   and every `φ` decomposes as `φ = constTerm φ + (φ - constTerm φ)` with
   `φ - constTerm φ` in the cuspidal kernel `constTerm = 0`).
2. **Levi normalizes unipotent radical:** for any commutative ring `R` and
   `p q : ℕ`, any block-diagonal matrix `fromBlocks A 0 0 D` with invertible
   `A, D` normalizes the block-unipotent subgroup
   `{fromBlocks 1 B 0 1 | B : Matrix (Fin p) (Fin q) R}`.

What is not formalized: automorphic forms of moderate growth, adele rings
`𝔸_ℚ`, Haar measure on `N(ℚ) \ N(𝔸)`, or surjectivity of the constant-term map
restricted to `𝒜_G(G) → 𝒜_P(G)`.

Credit: @yhay81
-/

namespace OMA.S_mo_325883

theorem main : (∀ (G : Type) [Group G] (N : Subgroup G) (I : (N → ℂ) →ₗ[ℂ] ℂ), (∀ n₀ : N, ∀ f : N → ℂ, I (fun n ↦ f (n * n₀)) = I f) → (∀ c : ℂ, I (fun _ ↦ c) = c) → let P : (G → ℂ) →ₗ[ℂ] (G → ℂ) := { toFun := fun φ g ↦ I (fun n : N ↦ φ ((n : G) * g)), map_add' := fun φ ψ ↦ by funext g; exact map_add I _ _, map_smul' := fun c φ ↦ by funext g; exact map_smul I c _ }; (∀ φ n g, n ∈ N → P φ (n * g) = P φ g) ∧ (∀ φ, (∀ n g, n ∈ N → φ (n * g) = φ g) → P φ = φ) ∧ (∀ φ, P (P φ) = P φ) ∧ (∀ φ, P (φ - P φ) = 0)) ∧ (∀ (R : Type) [CommRing R] (p q : ℕ) (A A' : Matrix (Fin p) (Fin p) R) (D D' : Matrix (Fin q) (Fin q) R) (B : Matrix (Fin p) (Fin q) R), A * A' = 1 → A' * A = 1 → D * D' = 1 → D' * D = 1 → Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks 1 B 0 1 * Matrix.fromBlocks A' 0 0 D' = Matrix.fromBlocks 1 (A * B * D') 0 1) := by sorry

end OMA.S_mo_325883
