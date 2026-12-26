import Mathlib

/-!
# Scalar Centralizer `H⁰(G, ad ρ̄)` and Mazur's Dimension Conjecture Arithmetic

Source: https://mathoverflow.net/questions/424481 (question body stating
Mazur's conjecture `KrullDim(R^{univ} / (p)) = h¹(G_{K,S}, ad ρ̄) - h²(G_{K,S}, ad ρ̄)`).

For a field `𝔽`, dimension `n ≥ 1`, and representation `ρ : G →* GL (Fin n) 𝔽`:
1. The centralizer `H0 := {A : Matrix (Fin n) (Fin n) 𝔽 | ∀ g, (ρ g).1 * A = A * (ρ g).1}`
   (modeling `H⁰(G_{K,S}, ad ρ̄)`) is an `𝔽`-subspace of `M_n(𝔽)` containing
   all scalar matrices `c • 1`, so `1 ≤ Module.finrank 𝔽 H0`.
2. A scalar matrix `c • 1` lies in the traceless subspace `ad⁰ := {A ∈ H0 | trace A = 0}`
   for some `c ≠ 0` if and only if `(n : 𝔽) = 0` (i.e., `char 𝔽 ∣ n`).
3. Euler–Poincaré arithmetic: if `h0, h1, h2 : ℕ` and `χ : ℤ` satisfy
   `(h0 : ℤ) - h1 + h2 = χ` with `h0 = 1` (absolutely irreducible `ρ̄`), then
   `(h1 : ℤ) - h2 = 1 - χ`, and in the unobstructed case `h2 = 0`,
   `(h1 : ℤ) - h2 = h1`.

What is not formalized: universal deformation rings `R^{univ}`, Krull dimension
of `R^{univ}/(p)`, or Galois cohomology `H^i(G_{K,S}, ad ρ̄)`.

Credit: @yhay81
-/

namespace OMA.S_mo_424481

theorem main : (∀ (𝔽 G : Type) [Field 𝔽] [Group G] (n : ℕ), 1 ≤ n → ∀ (ρ : G →* Matrix.GeneralLinearGroup (Fin n) 𝔽), let H0 : Submodule 𝔽 (Matrix (Fin n) (Fin n) 𝔽) := { carrier := {A | ∀ g : G, (ρ g).1 * A = A * (ρ g).1}, add_mem' := fun hx hy g ↦ by rw [mul_add, add_mul, hx g, hy g], zero_mem' := fun g ↦ by simp, smul_mem' := fun c _ hx g ↦ by rw [mul_smul_comm, smul_mul_assoc, hx g] }; (∀ c : 𝔽, c • (1 : Matrix (Fin n) (Fin n) 𝔽) ∈ H0) ∧ 1 ≤ Module.finrank 𝔽 H0 ∧ ((∃ c : 𝔽, c ≠ 0 ∧ Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) 𝔽)) = 0) ↔ (n : 𝔽) = 0)) ∧ (∀ (h0 h1 h2 : ℕ) (χ : ℤ), (h0 : ℤ) - h1 + h2 = χ → h0 = 1 → (h1 : ℤ) - h2 = 1 - χ ∧ (h2 = 0 → (h1 : ℤ) - h2 = h1)) := by sorry

end OMA.S_mo_424481
