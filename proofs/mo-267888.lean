import OMAStatements.S_mo_267888
import Mathlib

open scoped TensorProduct
open OMA.S_mo_267888

namespace Aux267888

theorem prodIntegral_tmul {d e : ℕ} (S : ChernModel d) (F : ChernModel e) (x : S.A) (y : F.A) :
    prodIntegral S F (x ⊗ₜ y) = S.integral x * F.integral y := by
  simp [prodIntegral]

theorem mem_mul_pow {d : ℕ} (M : ChernModel d) {i : ℕ} {x : M.A} (hx : x ∈ M.gr i) (j : ℕ) :
    x * M.ω ^ j ∈ M.gr (i + j) := by
  have h := SetLike.pow_mem_graded j M.ω_mem
  rw [smul_eq_mul, mul_one] at h
  exact SetLike.mul_mem_graded hx h

/-- the basic intersection number on a product -/
theorem key {d e : ℕ} (S : ChernModel d) (F : ChernModel e) {i l N : ℕ} {x : S.A} {y : F.A} (hx : x ∈ S.gr i)
    (hi : i ≤ d) (hN : N + i + l = d + e) :
    prodIntegral S F ((x ⊗ₜ y) * prodω S F ^ N) =
      (N.choose (d - i) : ℝ) * S.integral (x * S.ω ^ (d - i)) * F.integral (y * F.ω ^ (e - l)) := by
  have h1 : (x ⊗ₜ[ℝ] y) * prodω S F ^ N =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) • ((x * S.ω ^ k) ⊗ₜ[ℝ] (y * F.ω ^ (N - k))) := by
    unfold prodω
    rw [(Commute.all _ _).add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← nsmul_eq_mul', mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, Nat.cast_smul_eq_nsmul]
  rw [h1, map_sum]
  have h2 : ∀ k ∈ Finset.range (N + 1), k ≠ d - i →
      prodIntegral S F ((N.choose k : ℝ) • ((x * S.ω ^ k) ⊗ₜ[ℝ] (y * F.ω ^ (N - k)))) = 0 := by
    intro k _ hk
    rw [map_smul, prodIntegral_tmul, S.integral_eq_zero (i + k) (by omega) _ (mem_mul_pow S hx k), zero_mul, smul_zero]
  rw [Finset.sum_eq_single (d - i) h2]
  · rw [map_smul, prodIntegral_tmul, smul_eq_mul, mul_assoc]
    by_cases hle : d - i ≤ N
    · rw [show N - (d - i) = e - l by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
  · intro h
    rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul, map_zero]

section

variable {s m : ℕ} (S : ChernModel (s + 2)) (F : ChernModel m)

theorem c1sq_mem : S.c₁ ^ 2 ∈ S.gr 2 := by
  have h := SetLike.pow_mem_graded 2 S.c₁_mem
  rwa [smul_eq_mul, mul_one] at h

theorem rel_formula (hF : F.c₁ = 0) (α : ℝ) : relBmy S F α (s + m) =
    α * (s + m).choose (s + 2) * S.integral (S.ω ^ (s + 2)) * F.integral (F.c₂ * F.ω ^ (m - 2)) := by
  unfold relBmy
  rw [hF, TensorProduct.tmul_zero, zero_pow two_ne_zero, sub_zero, smul_mul_assoc, map_smul,
    key S F (i := 0) (l := 2) (SetLike.one_mem_graded S.gr) (by omega) (by omega), Nat.sub_zero, one_mul, smul_eq_mul]
  ring

theorem formula (hF : F.c₁ = 0) (α : ℝ) : prodBmy S F α (s + m) =
    (s + m).choose s * S.bmy α s * F.integral (F.ω ^ m) +
      α * (s + m).choose (s + 2) * S.integral (S.ω ^ (s + 2)) * F.integral (F.c₂ * F.ω ^ (m - 2)) := by
  rw [← rel_formula S F hF α]
  unfold prodBmy relBmy prodc₁ prodc₂
  rw [hF, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero, add_zero, zero_pow two_ne_zero, sub_zero]
  have hmem : α • S.c₂ - S.c₁ ^ 2 ∈ S.gr 2 := (S.gr 2).sub_mem ((S.gr 2).smul_mem α S.c₂_mem) (c1sq_mem S)
  have h1 : (α • (S.c₂ ⊗ₜ[ℝ] (1 : F.A) + (1 : S.A) ⊗ₜ[ℝ] F.c₂) - (S.c₁ ⊗ₜ[ℝ] (1 : F.A)) ^ 2) * prodω S F ^ (s + m) =
      ((α • S.c₂ - S.c₁ ^ 2) ⊗ₜ[ℝ] (1 : F.A)) * prodω S F ^ (s + m) +
        α • ((1 : S.A) ⊗ₜ[ℝ] F.c₂) * prodω S F ^ (s + m) := by
    rw [TensorProduct.sub_tmul, Algebra.TensorProduct.tmul_pow, one_pow, smul_add, TensorProduct.smul_tmul']
    ring
  rw [h1, map_add, key S F (i := 2) (l := 0) hmem (by omega) (by omega)]
  rw [Nat.add_sub_cancel, Nat.sub_zero, one_mul]
  rfl

theorem bmy_eq (α : ℝ) (j : ℕ) : S.bmy α j = α * S.integral (S.c₂ * S.ω ^ j) - S.integral (S.c₁ ^ 2 * S.ω ^ j) := by
  unfold ChernModel.bmy
  rw [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul]

theorem c2F_zero (hm : m < 2) : F.integral (F.c₂ * F.ω ^ (m - 2)) = 0 :=
  F.integral_eq_zero (2 + (m - 2)) (by omega) _ (mem_mul_pow F F.c₂_mem _)

theorem rel_iff (hF : F.c₁ = 0) :
    0 ≤ relBmy S F (2 * ((s : ℝ) + m + 3) / (s + m + 2)) (s + m) ↔ 0 ≤ F.integral (F.c₂ * F.ω ^ (m - 2)) := by
  rw [rel_formula S F hF]
  by_cases hm : m < 2
  · rw [c2F_zero F hm, mul_zero]
  · have h1 : 0 < (s + m).choose (s + 2) := Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < (s + m).choose (s + 2) := by exact_mod_cast h1
    have h3 := S.volume_pos
    exact mul_nonneg_iff_of_pos_left (by positivity)

theorem sharp (hF : F.c₁ = 0) (h0 : S.bmy (2 * ((s : ℝ) + 3) / (s + 2)) s = 0)
    (hc : 0 < S.integral (S.c₂ * S.ω ^ s)) (hF2 : F.integral (F.c₂ * F.ω ^ (m - 2)) = 0) (α : ℝ) :
    ∃ c : ℝ, 0 < c ∧ prodBmy S F α (s + m) = c * (α - 2 * ((s : ℝ) + 3) / (s + 2)) := by
  have h1 : 0 < (s + m).choose s := Nat.choose_pos (by omega)
  have h2 : (0 : ℝ) < (s + m).choose s := by exact_mod_cast h1
  refine ⟨(s + m).choose s * S.integral (S.c₂ * S.ω ^ s) * F.integral (F.ω ^ m),
    mul_pos (mul_pos h2 hc) F.volume_pos, ?_⟩
  rw [formula S F hF, hF2, mul_zero, add_zero]
  rw [bmy_eq] at h0 ⊢
  have h3 : S.integral (S.c₁ ^ 2 * S.ω ^ s) = 2 * ((s : ℝ) + 3) / (s + 2) * S.integral (S.c₂ * S.ω ^ s) := by linarith
  rw [h3]
  ring

end

/-! ### Models of ball quotients and tori -/

open MvPolynomial in
/-- the subring generated by a class h with h^d = 1, first Chern class a h, second Chern class b h^2 -/
noncomputable def model (d : ℕ) (a b : ℝ) : ChernModel d :=
  letI : GradedAlgebra (homogeneousSubmodule (Fin 1) ℝ) := MvPolynomial.gradedAlgebra
  { A := MvPolynomial (Fin 1) ℝ
    gr := homogeneousSubmodule (Fin 1) ℝ
    integral := lcoeff ℝ (Finsupp.single 0 d)
    integral_eq_zero := by
      intro i hi x hx
      by_contra hne
      have h1 := (mem_homogeneousSubmodule i x).1 hx
      have h2 := h1 (d := Finsupp.single 0 d) hne
      apply hi
      rw [← h2]
      simp [Finsupp.weight_apply]
    c₁ := a • X 0
    c₁_mem := Submodule.smul_mem _ _ (isHomogeneous_X ℝ 0)
    c₂ := b • X 0 ^ 2
    c₂_mem := Submodule.smul_mem _ _ (isHomogeneous_X_pow 0 2)
    ω := X 0
    ω_mem := isHomogeneous_X ℝ 0
    volume_pos := by
      change 0 < coeff (Finsupp.single 0 d) ((X 0 : MvPolynomial (Fin 1) ℝ) ^ d)
      rw [coeff_X_pow]
      simp }

open MvPolynomial in
theorem model_int (d : ℕ) (a b : ℝ) : (model d a b).integral ((model d a b).ω ^ d) = 1 := by
  change coeff (Finsupp.single 0 d) ((X 0 : MvPolynomial (Fin 1) ℝ) ^ d) = 1
  rw [coeff_X_pow]
  simp

theorem model_c1 (d : ℕ) (a b : ℝ) : (model d a b).c₁ = a • (model d a b).ω := rfl
theorem model_c2 (d : ℕ) (a b : ℝ) : (model d a b).c₂ = b • (model d a b).ω ^ 2 := rfl

theorem exist (s m : ℕ) : ∃ (S : ChernModel (s + 2)) (F : ChernModel m), F.c₁ = 0 ∧
      S.bmy (2 * ((s : ℝ) + 3) / (s + 2)) s = 0 ∧ 0 < S.integral (S.c₂ * S.ω ^ s) ∧
      F.integral (F.c₂ * F.ω ^ (m - 2)) = 0 := by
  let a : ℝ := -((s : ℝ) + 3)
  let b : ℝ := ((s : ℝ) + 3) * (s + 2) / 2
  have e2 : (model (s + 2) a b).integral ((model (s + 2) a b).c₂ * (model (s + 2) a b).ω ^ s) = b := by
    rw [model_c2, smul_mul_assoc, ← pow_add, map_smul, add_comm 2 s, model_int, smul_eq_mul, mul_one]
  have e1 : (model (s + 2) a b).integral ((model (s + 2) a b).c₁ ^ 2 * (model (s + 2) a b).ω ^ s) = a ^ 2 := by
    rw [model_c1, smul_pow, smul_mul_assoc, ← pow_add, map_smul, add_comm 2 s, model_int, smul_eq_mul, mul_one]
  refine ⟨model (s + 2) a b, model m 0 0, ?_, ?_, ?_, ?_⟩
  · rw [model_c1, zero_smul]
  · rw [bmy_eq, e1, e2]
    simp only [a, b]
    have : (s : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  · rw [e2]
    positivity
  · rw [model_c2, zero_smul, zero_mul, map_zero]

end Aux267888

open Aux267888 in
theorem OMA.solution : type_of% @OMA.S_mo_267888.main := by
  refine ⟨?_, exist⟩
  intro s m S F hF
  refine ⟨formula S F hF, rel_formula S F hF, rel_iff S F hF, ?_, ?_⟩
  · intro h1 h2
    rw [formula S F hF]
    have h3 := S.volume_pos
    have h4 := F.volume_pos
    have h5 : (0 : ℝ) ≤ 2 * ((s : ℝ) + 3) / (s + 2) := by positivity
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) h4.le
    · exact mul_nonneg (mul_nonneg (mul_nonneg h5 (Nat.cast_nonneg _)) h3.le) h2
  · intro h0 hc hF2
    constructor
    · intro α
      obtain ⟨c, hcp, h⟩ := sharp S F hF h0 hc hF2 α
      rw [h, mul_nonneg_iff_of_pos_left hcp, sub_nonneg]
    · intro hm
      obtain ⟨c, hcp, h⟩ := sharp S F hF h0 hc hF2 (2 * ((s : ℝ) + m + 3) / (s + m + 2))
      rw [h]
      apply mul_neg_of_pos_of_neg hcp
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [sub_neg, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
