import OMAStatements.S_mo_445992

/-!
# Unramified Euler factors versus unramified principal series: proofs

Source: https://mathoverflow.net/questions/445992
Credit: @Kay0k1
-/

open OMA.S_mo_445992 Matrix Polynomial
open scoped Kronecker

private lemma euler_eq {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ) :
    eulerPoly F = F.charpoly.reverse := by
  rw [reverse_charpoly]
  rfl

private lemma euler_conj {ι : Type} [Fintype ι] [DecidableEq ι] (U : (Matrix ι ι ℂ)ˣ)
    (F : Matrix ι ι ℂ) : eulerPoly (U.val * F * U.val⁻¹) = eulerPoly F := by
  rw [euler_eq, euler_eq, charpoly_units_conj]

private lemma euler_conj' {ι : Type} [Fintype ι] [DecidableEq ι] (U : (Matrix ι ι ℂ)ˣ)
    (F : Matrix ι ι ℂ) : eulerPoly (U.val * F * (U⁻¹).val) = eulerPoly F := by
  rw [coe_units_inv]
  exact euler_conj U F

private lemma euler_diag {ι : Type} [Fintype ι] [DecidableEq ι] (γ : ι → ℂ) :
    eulerPoly (diagonal γ) = ∏ i, (1 - C (γ i) * X) := by
  have h : (1 - (X : ℂ[X]) • (diagonal γ).map C) = diagonal (fun i => 1 - C (γ i) * X) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, Polynomial.C_0, smul_zero,
        sub_zero]
  unfold eulerPoly
  rw [h, det_diagonal]

private lemma sat_ms {n : ℕ} (α : Fin n → ℂ) :
    satakePoly α = ((Finset.univ.val.map α).map (fun a => 1 - C a * X)).prod := by
  unfold satakePoly
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
  try rfl

private lemma factor (a : ℂ) (ha : a ≠ 0) : (1 - C a * X : ℂ[X]) = C (-a) * (X - C a⁻¹) := by
  have h : C a * C a⁻¹ = (1 : ℂ[X]) := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
  rw [C_neg]
  linear_combination -h

private lemma sat_roots {n : ℕ} (α : Fin n → ℂ) (hα : ∀ i, α i ≠ 0) :
    (satakePoly α).roots = (Finset.univ.val.map α).map (fun a => a⁻¹) := by
  have h1 : satakePoly α = C (∏ i, -(α i)) * ∏ i, (X - C (α i)⁻¹) := by
    unfold satakePoly
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => factor (α i) (hα i))
  have hc : (∏ i, -(α i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (hα i))
  have h2 : ∏ i, (X - C (α i)⁻¹) =
      (((Finset.univ.val.map α).map (fun a => a⁻¹)).map (fun a => X - C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map, Multiset.map_map]
    try rfl
  rw [h1, roots_C_mul _ hc, h2, roots_multiset_prod_X_sub_C]

theorem OMA.solution : type_of% @OMA.S_mo_445992.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n P α
    unfold satakePoly
    rw [euler_conj, euler_diag]
  · intro n m P Q α β
    have hU : P.val ⊗ₖ Q.val * (P⁻¹).val ⊗ₖ (Q⁻¹).val = 1 := by
      rw [← mul_kronecker_mul, P.mul_inv, Q.mul_inv, one_kronecker_one]
    have hU' : (P⁻¹).val ⊗ₖ (Q⁻¹).val * P.val ⊗ₖ Q.val = 1 := by
      rw [← mul_kronecker_mul, P.inv_mul, Q.inv_mul, one_kronecker_one]
    let U : (Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)ˣ := ⟨_, _, hU, hU'⟩
    have e : (P.val * diagonal α * P.val⁻¹) ⊗ₖ (Q.val * diagonal β * Q.val⁻¹) =
        U.val * (diagonal α ⊗ₖ diagonal β) * U.val⁻¹ := by
      show _ = (P.val ⊗ₖ Q.val) * (diagonal α ⊗ₖ diagonal β) * (P.val ⊗ₖ Q.val)⁻¹
      rw [inv_kronecker, mul_kronecker_mul, mul_kronecker_mul]
    rw [e, euler_conj, diagonal_kronecker_diagonal, euler_diag, Fintype.prod_prod_type]
  · intro n m A B E
    rw [euler_eq, euler_eq, euler_eq, charpoly_fromBlocks_zero₂₁, reverse_mul_of_domain]
  · intro n P α hα
    rw [← coe_units_inv]
    have hd : diagonal α * diagonal (fun i => (α i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]
      have : (fun i => α i * (α i)⁻¹) = fun _ => (1 : ℂ) := funext fun i => mul_inv_cancel₀ (hα i)
      rw [this, diagonal_one]
    have hinv : (P.val * diagonal α * (P⁻¹).val)⁻¹ =
        P.val * diagonal (fun i => (α i)⁻¹) * (P⁻¹).val := by
      apply Matrix.inv_eq_right_inv
      calc P.val * diagonal α * (P⁻¹).val * (P.val * diagonal (fun i => (α i)⁻¹) * (P⁻¹).val)
          = P.val * (diagonal α * ((P⁻¹).val * P.val) * diagonal (fun i => (α i)⁻¹)) *
              (P⁻¹).val := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [P.inv_mul, Matrix.mul_one, hd, Matrix.mul_one, P.mul_inv]
    rw [hinv, euler_eq, charpoly_transpose, ← euler_eq, euler_conj', euler_diag]
    rfl
  · intro n α β hα hβ
    constructor
    · intro h
      have h' := congrArg Polynomial.roots h
      rw [sat_roots α hα, sat_roots β hβ] at h'
      exact Multiset.map_injective inv_injective h'
    · intro h
      rw [sat_ms, sat_ms, h]
