import Mathlib

/-!
# Maximum value of newform from Galois representation

Source: https://mathoverflow.net/questions/389978
Page: https://lefttosolve.com/p/mo-389978

One can attach `ℓ`-adic Galois representations to holomorphic cuspidal newforms of weight `2` on
the upper half-plane. If a newform is `L²`-normalized, can one extract its maximum value from the
Galois representation?

Formalization notes:
* Weight-`2` holomorphic cusp forms of level `N` on `Γ₀(N)` are represented by Mathlib's
  `CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2`.
* The `q`-expansion coefficients `coeff N f n` are defined via `UpperHalfPlane.qExpansion 1 f`.
* `IsHeckeNormalized N f` states that the `q`-expansion coefficients satisfy the standard
  normalized weight-`2` `Γ₀(N)` Hecke eigenform relations: `a₀ = 0`, `a₁ = 1`, multiplicativity on
  coprime arguments, `a_{p^(r+1)} = a_p a_{p^r} - p a_{p^(r-1)}` for primes `p ∤ N` and `r ≥ 1`,
  and `a_{p^r} = a_p^r` for primes `p ∣ N`.
* The Petersson `L²`-norm with respect to a measure `μ` on `ℍ` is defined using Mathlib's
  `UpperHalfPlane.petersson 2 f f`, and the `L²`-normalized sup norm is the supremum over
  `τ : ℍ` of the weight-`2` invariant pointwise norm `τ.im * ‖(peterssonNorm μ f : ℂ)⁻¹ * f τ‖`.
* Working over `ℂ` (after fixing an embedding of the coefficient field), a representation
  `ρ : G →* GL (Fin 2) ℂ` is attached to `f` along Frobenius elements `Frob : ℕ → G` if
  `Matrix.trace (ρ (Frob p)).val = coeff N f p` for every prime `p`.
* The theorem asserts the existence of a conjugation-invariant function
  `extract : (G →* GL (Fin 2) ℂ) → ℝ` that recovers the `L²`-normalized sup norm of every
  normalized weight-`2` cuspidal Hecke eigenform on `Γ₀(N)` from any attached representation `ρ`.
-/

namespace OMA.S_mo_389978

open scoped MatrixGroups CongruenceSubgroup UpperHalfPlane

/-- The `n`-th `q`-expansion coefficient at `∞` of a weight-`2` cusp form on `Γ₀(N)`. -/
noncomputable def coeff (N : ℕ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff n

/-- The `q`-expansion coefficients of `f` satisfy the normalized weight-`2` `Γ₀(N)` Hecke
eigenform relations. -/
def IsHeckeNormalized (N : ℕ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) : Prop :=
  coeff N f 0 = 0 ∧
  coeff N f 1 = 1 ∧
  (∀ m n : ℕ, Nat.Coprime m n → coeff N f (m * n) = coeff N f m * coeff N f n) ∧
  (∀ p r : ℕ, p.Prime → ¬ p ∣ N → 1 ≤ r →
    coeff N f (p ^ (r + 1)) =
      coeff N f p * coeff N f (p ^ r) - (p : ℂ) * coeff N f (p ^ (r - 1))) ∧
  (∀ p r : ℕ, p.Prime → p ∣ N → coeff N f (p ^ r) = (coeff N f p) ^ r)

/-- The Petersson `L²`-norm of `f : ℍ → ℂ` with respect to a measure `μ` on `ℍ`. -/
noncomputable def peterssonNorm (μ : MeasureTheory.Measure ℍ) (f : ℍ → ℂ) : ℝ :=
  Real.sqrt (∫ τ, ‖UpperHalfPlane.petersson 2 f f τ‖ ∂μ)

/-- The weight-`2` invariant sup norm `sup_{τ ∈ ℍ} Im(τ) |f(τ)|` of `f : ℍ → ℂ`. -/
noncomputable def supNorm (f : ℍ → ℂ) : ℝ :=
  ⨆ τ : ℍ, τ.im * ‖f τ‖

/-- The Petersson-`L²`-normalized sup norm of `f : ℍ → ℂ` with respect to `μ`. -/
noncomputable def normalizedSupNorm (μ : MeasureTheory.Measure ℍ) (f : ℍ → ℂ) : ℝ :=
  supNorm (fun τ => ((peterssonNorm μ f : ℂ)⁻¹) * f τ)

/-- There exists an isomorphism-invariant function on `2`-dimensional representations
`ρ : G →* GL (Fin 2) ℂ` that extracts the `L²`-normalized sup norm of every normalized
weight-`2` cuspidal Hecke eigenform on `Γ₀(N)` from any attached representation `ρ`. -/
theorem main :
    ∀ {G : Type*} [Group G] (N : ℕ) (μ : MeasureTheory.Measure ℍ) (Frob : ℕ → G),
      ∃ extract : (G →* GL (Fin 2) ℂ) → ℝ,
        (∀ ρ₁ ρ₂, (∃ M : GL (Fin 2) ℂ, ∀ g, ρ₂ g = M * ρ₁ g * M⁻¹) →
          extract ρ₁ = extract ρ₂) ∧
        (∀ (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
           (ρ : G →* GL (Fin 2) ℂ),
          IsHeckeNormalized N f →
          (∀ p : ℕ, p.Prime → Matrix.trace (ρ (Frob p)).val = coeff N f p) →
          extract ρ = normalizedSupNorm μ f) := by
  sorry

end OMA.S_mo_389978
