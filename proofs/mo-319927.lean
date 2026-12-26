import OMAStatements.S_mo_319927
import Mathlib

namespace OMA_Helpers
open PowerSeries

def P (f : PowerSeries ℚ) (s p : ℚ) : Prop :=
  coeff 0 f = 1 ∧ coeff 1 f = s ∧ coeff 2 f = (s ^ 2 - p) / 2

lemma c1 (f g : PowerSeries ℚ) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma c2 (f g : PowerSeries ℚ) :
    coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma P_one : P 1 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_one]

lemma P_mul {f g : PowerSeries ℚ} {s t p r : ℚ} (hf : P f s p) (hg : P g t r) :
    P (f * g) (s + t) (p + r) := by
  obtain ⟨a0, a1, a2⟩ := hf
  obtain ⟨b0, b1, b2⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply] at *
    rw [map_mul, a0, b0, one_mul]
  · rw [c1, a0, a1, b0, b1]; ring
  · rw [c2, a0, a1, b0, b1, a2, b2]; ring

lemma P_pow {f : PowerSeries ℚ} {s p : ℚ} (hf : P f s p) (n : ℕ) :
    P (f ^ n) (n * s) (n * p) := by
  induction n with
  | zero => simpa using P_one
  | succ n ih =>
    have h := P_mul ih hf
    rw [pow_succ]
    convert h using 1 <;> push_cast <;> ring

lemma P_prod {ι : Type} (S : Finset ι) (f : ι → PowerSeries ℚ) (s p : ι → ℚ)
    (h : ∀ i, P (f i) (s i) (p i)) : P (∏ i ∈ S, f i) (∑ i ∈ S, s i) (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using P_one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact P_mul (h a) ih

lemma P_lin (y : ℚ) : P (1 + C y * X) y (y ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp [coeff_one]
  · have : coeff 2 (C y * X : PowerSeries ℚ) = 0 := by
      rw [coeff_C_mul, coeff_X]; simp
    rw [map_add, this]; simp [coeff_one]

lemma P_inv {f : PowerSeries ℚ} {s p : ℚ} (hf : P f s p) : P f⁻¹ (-s) (-p) := by
  obtain ⟨a0, a1, a2⟩ := hf
  have hc : constantCoeff f = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact a0
  have hm : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f (by rw [hc]; exact one_ne_zero)
  have b0 : coeff 0 f⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hc, inv_one]
  have h1 := c1 f f⁻¹
  have h2 := c2 f f⁻¹
  rw [hm, a0, a1, b0, coeff_one] at h1
  rw [hm, a0, a1, b0, a2, coeff_one] at h2
  norm_num at h1 h2
  have b1 : coeff 1 f⁻¹ = -s := by linarith
  rw [b1] at h2
  exact ⟨b0, b1, by linarith⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_319927.main := by
  intro m K n q hq
  have hq' : ∀ a, ∑ j, (q a j : ℚ) = (n a : ℚ) + 1 := fun a => by exact_mod_cast hq a
  refine ⟨fun a b => ?_, fun x => ?_⟩
  · unfold OMA.S_mo_319927.form
    split_ifs with h
    · subst h
      rw [← hq' a, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun j _ => ?_
      have : q a j ≤ q a j * q a j := Nat.le_mul_self _
      have h2 : (q a j : ℚ) ≤ (q a j : ℚ) * q a j := by exact_mod_cast this
      linarith
    · rw [sub_zero]
      exact Finset.sum_nonneg fun j _ => by positivity
  · have h := P_mul
      (P_prod Finset.univ _ _ _ fun a => P_pow (P_lin (x a)) (n a + 1))
      (P_prod Finset.univ _ _ _ fun j : Fin K => P_inv (P_lin (∑ a, (q a j : ℚ) * x a)))
    have hs : (∑ a, ((n a + 1 : ℕ) : ℚ) * x a) + ∑ j, -(∑ a, (q a j : ℚ) * x a) = 0 := by
      rw [Finset.sum_neg_distrib, Finset.sum_comm, ← sub_eq_add_neg, sub_eq_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, hq' a]; push_cast; rfl
    rw [hs] at h
    obtain ⟨-, h1, h2⟩ := h
    refine ⟨h1, h2.trans ?_⟩
    have e1 : ∑ a, ∑ b, (∑ j, (q a j : ℚ) * (q b j : ℚ)) * x a * x b
        = ∑ j, (∑ a, (q a j : ℚ) * x a) ^ 2 := by
      simp_rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have e2 : ∑ a, ∑ b, OMA.S_mo_319927.form n q a b * x a * x b
        = ∑ j, (∑ a, (q a j : ℚ) * x a) ^ 2 - ∑ a, ((n a + 1 : ℕ) : ℚ) * x a ^ 2 := by
      rw [← e1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [OMA.S_mo_319927.form, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      push_cast; ring
    rw [e2, Finset.sum_neg_distrib]
    ring
