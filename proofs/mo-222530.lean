import OMAStatements.S_mo_222530
import Mathlib

open OMA.S_mo_222530

private lemma fromBlocks_diag_pow {k : Type*} [CommRing k] {r s : ℕ}
    (φ : Matrix (Fin r) (Fin r) k) (ψ : Matrix (Fin s) (Fin s) k) (m : ℕ) :
    (Matrix.fromBlocks φ 0 0 ψ) ^ m = Matrix.fromBlocks (φ ^ m) 0 0 (ψ ^ m) := by
  induction m with
  | zero => simp [Matrix.fromBlocks_one]
  | succ m ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp [pow_succ]

private lemma kron_pow {k : Type*} [CommRing k] {r s : ℕ}
    (φ : Matrix (Fin r) (Fin r) k) (ψ : Matrix (Fin s) (Fin s) k) (m : ℕ) :
    (Matrix.kroneckerMap (· * ·) φ ψ) ^ m = Matrix.kroneckerMap (· * ·) (φ ^ m) (ψ ^ m) := by
  induction m with
  | zero =>
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    by_cases h1 : i1 = i2 <;> by_cases h2 : j1 = j2 <;> simp [Matrix.kroneckerMap, h1, h2]
  | succ m ih =>
    rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, pow_succ, pow_succ]

private lemma gl_conj_pow {k : Type*} [CommRing k] {r : ℕ}
    (φ : Matrix (Fin r) (Fin r) k) (g : Matrix.GeneralLinearGroup (Fin r) k) (m : ℕ) :
    (g.val * φ * g.inv) ^ m = g.val * φ ^ m * g.inv := by
  induction m with
  | zero => simp [g.val_inv]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc g.val * φ ^ m * g.inv * (g.val * φ * g.inv)
        = g.val * φ ^ m * (g.inv * g.val) * φ * g.inv := by simp only [Matrix.mul_assoc]
      _ = g.val * (φ ^ m * φ) * g.inv := by rw [g.inv_val, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_222530.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ V _ _ φ a b
    exact ⟨by simp [weilHom, zpow_add], by simp [weilHom]⟩
  · intro k _ V _ _ φ m hm
    constructor
    · intro hpm a b hab
      obtain ⟨q, hq⟩ := hab
      have ha : a = b + (m : ℤ) * q := by linarith
      rw [ha, zpow_add, zpow_mul, zpow_natCast, hpm, one_zpow, mul_one]
    · intro h
      have := h (m : ℤ) 0 ⟨1, by ring⟩
      simpa using this
  · refine ⟨?_, ?_⟩
    · intro m hm heq
      have h1 : ((scaleWeil (Units.mk0 (2 : ℚ) (by norm_num))) ^ m) 1 = 1 := by
        rw [heq]; rfl
      have hpow : ∀ n : ℕ, ((scaleWeil (Units.mk0 (2 : ℚ) (by norm_num))) ^ n) 1 = (2 : ℚ) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ']
          change (2 : ℚ) * ((scaleWeil (Units.mk0 (2 : ℚ) (by norm_num))) ^ n) 1 = (2 : ℚ) ^ (n + 1)
          rw [ih, pow_succ']
      rw [hpow m] at h1
      have hgt : (1 : ℚ) < (2 : ℚ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    · rintro ⟨z, hz⟩
      have hz' : (2 : ℚ)⁻¹ = (z : ℚ) := by simpa [scaleWeil] using hz
      have h1 : (1 : ℚ) = 2 * (z : ℚ) := by linarith
      have h1z : (1 : ℤ) = 2 * z := by exact_mod_cast h1
      omega
  · intro k _ r s φ ψ g m
    refine ⟨?_, ?_, ?_⟩
    · rw [gl_conj_pow, Matrix.trace_mul_cycle, g.inv_val, Matrix.one_mul]
    · rw [fromBlocks_diag_pow]
      unfold Matrix.trace Matrix.diag
      rw [Fintype.sum_sum_type]
      simp [Matrix.fromBlocks]
    · rw [kron_pow]
      unfold Matrix.trace Matrix.diag
      rw [Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  · intro k _ A t
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
