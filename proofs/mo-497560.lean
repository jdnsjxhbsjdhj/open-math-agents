import OMAStatements.S_mo_497560
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_497560

lemma pair_comm {n : ℕ} (x y : Fin n → ℂ) : pair x y = pair y x := by
  unfold pair
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma pair_smul_right {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) : pair x (c • y) = c * pair x y := by
  unfold pair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma pair_smul_left {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) : pair (c • x) y = c * pair x y := by
  rw [pair_comm, pair_smul_right, pair_comm]

lemma pair_neg_right {n : ℕ} (x y : Fin n → ℂ) : pair x (-y) = - pair x y := by
  simp [pair]

lemma pair_neg_left {n : ℕ} (x y : Fin n → ℂ) : pair (-x) y = - pair x y := by
  simp [pair]

lemma pair_add_right {n : ℕ} (x y z : Fin n → ℂ) : pair x (y + z) = pair x y + pair x z := by
  simp [pair, mul_add, Finset.sum_add_distrib]

lemma mem_ker {n : ℕ} (x y : Fin n → ℂ) : (x, y) ∈ fsKernel n ↔ 0 ≤ (pair x y).re := Iff.rfl

lemma mem_polar {n : ℕ} (S : Set (Fin n → ℂ)) (y : Fin n → ℂ) :
    y ∈ polar S ↔ ∀ x ∈ S, 0 ≤ (pair x y).re := Iff.rfl

lemma sub_bi {n : ℕ} (S : Set (Fin n → ℂ)) : S ⊆ polar (polar S) := by
  intro x hx y hy
  rw [pair_comm]
  exact hy x hx

lemma anti {n : ℕ} {S T : Set (Fin n → ℂ)} (h : S ⊆ T) : polar T ⊆ polar S :=
  fun _ hy x hx => hy x (h hx)

lemma closed {n : ℕ} (S : Set (Fin n → ℂ)) : IsClosed (polar S) := by
  have : polar S = ⋂ x ∈ S, {y | 0 ≤ (pair x y).re} := by
    ext y
    simp [mem_polar]
  rw [this]
  refine isClosed_biInter fun x _ => isClosed_le continuous_const ?_
  unfold pair
  fun_prop

lemma sum_split {m n : ℕ} (x₁ y₁ : Fin m → ℂ) (x₂ y₂ : Fin n → ℂ) :
    (∑ i : Fin m ⊕ Fin n, Sum.elim x₁ x₂ i * Sum.elim y₁ y₂ i) = pair x₁ y₁ + pair x₂ y₂ := by
  simp [pair, Fintype.sum_sum_type]

end OMA_Helpers

open OMA.S_mo_497560 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_497560.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x y u hu
    have h : pair (u • x) (u⁻¹ • y) = pair x y := by
      rw [pair_smul_left, pair_smul_right, mul_inv_cancel_left₀ hu]
    exact ⟨h, by rw [mem_ker, mem_ker, h]⟩
  · intro n x y t ht h
    rw [mem_ker] at h
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ker, pair_smul_left, Complex.re_ofReal_mul]
      exact mul_nonneg ht h
    · rw [mem_ker, pair_smul_right, Complex.re_ofReal_mul]
      exact mul_nonneg ht h
    · rw [mem_ker, pair_neg_left, pair_neg_right, neg_neg]
      exact h
  · intro n S
    refine ⟨?_, ?_, ?_, closed S⟩
    · intro x _
      simp [pair]
    · intro a ha b hb x hx
      rw [pair_add_right, Complex.add_re]
      exact add_nonneg (ha x hx) (hb x hx)
    · intro t ht y hy x hx
      rw [pair_smul_right, Complex.re_ofReal_mul]
      exact mul_nonneg ht (hy x hx)
  · intro n S T
    exact ⟨⟨fun h => (sub_bi T).trans (anti h), fun h => (sub_bi S).trans (anti h)⟩,
      sub_bi S, anti, Set.Subset.antisymm (anti (sub_bi S)) (sub_bi _)⟩
  · intro n x y
    rw [mem_ker, mem_ker, mem_ker, pair_neg_left, pair_neg_right, Complex.neg_re]
    exact ⟨⟨fun h => by linarith [h.1, h.2], fun h => by constructor <;> linarith⟩,
      neg_nonneg⟩
  · intro m n x₁ y₁ x₂ y₂
    refine ⟨sum_split _ _ _ _, fun h₁ h₂ => ?_⟩
    rw [sum_split, Complex.add_re]
    exact add_nonneg h₁ h₂
