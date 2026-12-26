import Mathlib

/-!
# 2-periodic syzygies, matrix factorizations, and Gorenstein algebras

Source: https://mathoverflow.net/q/432685
- Question body: asks about 2-periodic algebraic triangulated categories (`Ω²(X) ≅ X`),
  for which commutative local Noetherian Gorenstein rings all maximal Cohen-Macaulay
  modules are 2-periodic (Question 2), and finite 2-periodic triangulated categories (Question 3).

Conventions:
- Part 1 (Eisenbud 2-periodicity for matrix factorizations): over any commutative ring `R`,
  for any non-zero-divisor `f : R` and any matrix factorization `φ, ψ ∈ M_r(R)` with
  `φ * ψ = f • 1` and `ψ * φ = f • 1`, the reductions `φ̄, ψ̄` over `S = R ⧸ Ideal.span {f}`
  satisfy `ker φ̄ = range ψ̄`, `ker ψ̄ = range φ̄`, and hence `Ω²(coker φ̄) ≃ₗ[S] coker φ̄`
  and `Ω²(coker ψ̄) ≃ₗ[S] coker ψ̄` (with `Ω¹(coker φ̄) ≃ₗ[S] coker ψ̄`).
- Part 2 (Hypersurface truncated polynomial family `K[X]/(X^n)`): for any field `K` and `n ≥ 2`,
  `A_n = K[X]/(X^n)` is Frobenius (non-degenerate trace pairing `a, b ↦ coeff (n-1) (a*b)`),
  and every cyclic module `M_k = A_n / (x^k)` (`1 ≤ k < n`) is realized by the `1 × 1`
  matrix factorization `(x^k, x^{n-k})` of `x^n`, yielding `Ω¹(M_k) ≃ₗ[A_n] M_{n-k}` and
  `Ω²(M_k) ≃ₗ[A_n] M_k`, with `dim_K M_k = k` so `M_k` is strictly 2-periodic when `2k ≠ n`.
- Part 3 (Negative contrast for Question 2): for any field `K`, the commutative local
  0-dimensional complete intersection (hence Gorenstein) algebra `K[X,Y]/(X², Y²)` has
  unique simple module `S = K` whose first and second syzygies satisfy `dim_K Ω¹(S) = 3`
  and `dim_K Ω²(S) = 5 ≠ 1 = dim_K S`, so `Ω²(S) ≇ S`.
- Not stated: the full classification of algebraic 2-periodic triangulated categories
  or stable Auslander algebras of all finite 2-periodic triangulated categories.

Credit: @yhay81
-/

namespace OMA.S_mo_432685

/-- Reduction modulo `f` of a matrix `M : Matrix (Fin r) (Fin r) R` as an `S`-linear map. -/
noncomputable def modMap {R : Type} [CommRing R] (f : R) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) :
    (Fin r → R ⧸ Ideal.span ({f} : Set R)) →ₗ[R ⧸ Ideal.span ({f} : Set R)]
      (Fin r → R ⧸ Ideal.span ({f} : Set R)) :=
  Matrix.mulVecLin (M.map (Ideal.Quotient.mk (Ideal.span ({f} : Set R))))

/-- Truncated polynomial algebra `K[X]/(X^n)`. -/
abbrev TruncPoly (K : Type) [Field K] (n : ℕ) :=
  Polynomial K ⧸ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))

/-- Non-degenerate linear form extracting the `X^{n-1}` coefficient on `K[X]/(X^n)`. -/
noncomputable def truncTrace (K : Type) [Field K] (n : ℕ) : TruncPoly K n →ₗ[K] K :=
  (Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))).restrictScalars K |>.liftQ
    { toFun := fun p => if n = 0 then 0 else p.coeff (n - 1)
      map_add' := fun p q => by split_ifs <;> simp
      map_smul' := fun c p => by split_ifs <;> simp }
    fun p hp => by
      rw [LinearMap.mem_ker]
      change (if n = 0 then 0 else p.coeff (n - 1)) = 0
      by_cases hn : n = 0
      · simp [hn]
      · rw [if_neg hn]
        change p ∈ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K)) at hp
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        rw [Polynomial.coeff_X_pow_mul']
        simp [show ¬ n ≤ n - 1 by omega]

/-- The 4-dimensional local complete intersection algebra `K[X,Y]/(X², Y²)`. -/
abbrev DualProd (K : Type) [Field K] :=
  MvPolynomial (Fin 2) K ⧸
    Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) K))

/-- Evaluation augmentation `ε : K[X,Y]/(X², Y²) →ₗ[K] K`. -/
noncomputable def dualProdAug (K : Type) [Field K] : DualProd K →ₗ[K] K :=
  ((Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) K))).restrictScalars K).liftQ
    (MvPolynomial.aeval (0 : Fin 2 → K) : MvPolynomial (Fin 2) K →ₐ[K] K).toLinearMap
    fun p hp => by
      rw [LinearMap.mem_ker]
      change p ∈ Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) K)) at hp
      rw [Ideal.mem_span_pair] at hp
      rcases hp with ⟨u, v, rfl⟩
      simp

/-- Eisenbud 2-periodicity for matrix factorizations over `R/(f)`, Frobenius and strict
2-periodicity of `K[X]/(X^n)`, and non-2-periodicity of `K` over `K[X,Y]/(X², Y²)`. -/
theorem main : (∀ (R : Type) [CommRing R] (f : R), (∀ x : R, f * x = 0 → x = 0) → ∀ (r : ℕ) (φ ψ : Matrix (Fin r) (Fin r) R), φ * ψ = f • (1 : Matrix (Fin r) (Fin r) R) → ψ * φ = f • (1 : Matrix (Fin r) (Fin r) R) → LinearMap.ker (modMap f φ) = LinearMap.range (modMap f ψ) ∧ LinearMap.ker (modMap f ψ) = LinearMap.range (modMap f φ) ∧ Nonempty (LinearMap.ker (modMap f φ) ≃ₗ[R ⧸ Ideal.span ({f} : Set R)] ((Fin r → R ⧸ Ideal.span ({f} : Set R)) ⧸ LinearMap.range (modMap f φ))) ∧ Nonempty (LinearMap.ker (modMap f ψ) ≃ₗ[R ⧸ Ideal.span ({f} : Set R)] ((Fin r → R ⧸ Ideal.span ({f} : Set R)) ⧸ LinearMap.range (modMap f ψ)))) ∧ (∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n → (∀ a : TruncPoly K n, (∀ b : TruncPoly K n, truncTrace K n (a * b) = 0) → a = 0) ∧ (∀ k : ℕ, 1 ≤ k → k < n → let φ : Matrix (Fin 1) (Fin 1) (Polynomial K) := fun _ _ => Polynomial.X ^ k; let ψ : Matrix (Fin 1) (Fin 1) (Polynomial K) := fun _ _ => Polynomial.X ^ (n - k); Nonempty (LinearMap.ker (modMap (Polynomial.X ^ n) φ) ≃ₗ[TruncPoly K n] ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) φ))) ∧ Nonempty (LinearMap.ker (modMap (Polynomial.X ^ n) ψ) ≃ₗ[TruncPoly K n] ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) ψ))) ∧ Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) φ)) = k ∧ Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) ψ)) = n - k ∧ (2 * k ≠ n → Module.finrank K (LinearMap.ker (modMap (Polynomial.X ^ n) ψ)) ≠ Module.finrank K ((Fin 1 → TruncPoly K n) ⧸ LinearMap.range (modMap (Polynomial.X ^ n) φ))))) ∧ (∀ (K : Type) [Field K], let q := Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) K))); let x : DualProd K := q (MvPolynomial.X 0); let y : DualProd K := q (MvPolynomial.X 1); let d1 : (Fin 2 → DualProd K) →ₗ[K] DualProd K := { toFun := fun v => v 0 * x + v 1 * y, map_add' := fun u v => by simp only [Pi.add_apply]; ring, map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply, smul_mul_assoc, smul_add] }; Module.finrank K (DualProd K) = 4 ∧ Module.finrank K (LinearMap.ker (dualProdAug K)) = 3 ∧ LinearMap.range d1 = LinearMap.ker (dualProdAug K) ∧ Module.finrank K (LinearMap.ker d1) = 5) := by sorry

end OMA.S_mo_432685