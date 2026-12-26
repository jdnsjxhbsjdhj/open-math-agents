import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Simultaneous vanishing from finite congruences

If the normalising functional kills the common kernel, it is a finite
linear combination of the constraints. Project the coefficients onto
the rationals by a linear functional taking one to one. Clearing their
denominators contradicts divisibility by arbitrarily large powers.
-/

namespace ExactLift

open scoped Classical
noncomputable section

lemma ap_dual {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {I : Type} (l : V →ₗ[ℂ] ℂ) (T : I → V →ₗ[ℂ] ℂ)
    (h : ∀ v : V, (∀ i, T i v = 0) → l v = 0) :
    ∃ s : Finset I, ∃ c : I → ℂ, ∀ v : V, l v = ∑ i ∈ s, c i * (T i v) := by
  have hk : (⨅ i, LinearMap.ker (T i)) ≤ LinearMap.ker l := by
    intro v hv
    exact h v fun i => (Submodule.mem_iInf _).mp hv i
  have hl := FiniteDimensional.mem_span_of_iInf_ker_le_ker hk
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hl
  refine ⟨c.support, c, fun v => ?_⟩
  simpa only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
    (LinearMap.congr_fun hc v).symm

lemma ap_den {I : Type} (s : Finset I) (c : I → ℂ) (m : ℕ) (hm : 2 ≤ m) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ z : I → ℤ,
      (1 : ℂ) ≠ ∑ i ∈ s, c i * ((m : ℂ) ^ n * (z i : ℂ)) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℂ) ≠ 0)
  let d := ∏ i ∈ s, (f (c i)).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (f (c i)).den_pos
  let b : I → ℤ := fun i =>
    ((∏ j ∈ s.erase i, (f (c j)).den : ℕ) : ℤ) * (f (c i)).num
  have hb (i : I) (hi : i ∈ s) : (d : ℚ) * f (c i) = (b i : ℚ) := by
    unfold d b
    rw [← Finset.prod_erase_mul _ _ hi, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num,
      Int.cast_mul, Int.cast_natCast]
  let n := N + d
  have hgt : d < m ^ n := lt_of_le_of_lt (Nat.le_add_left d N) (Nat.lt_pow_self hm)
  refine ⟨n, Nat.le_add_right N d, ?_⟩
  intro z hz
  have he : (d : ℚ) = ((m ^ n : ℕ) : ℚ) * ((∑ i ∈ s, b i * z i : ℤ) : ℚ) := by
    calc
      (d : ℚ) = (d : ℚ) * f 1 := by rw [hf, mul_one]
      _ = _ := by
        rw [hz, map_sum, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [mul_comm (c i), ← Nat.cast_pow, mul_assoc, ← nsmul_eq_mul (m ^ n),
          ← zsmul_eq_mul, map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul,
          Int.cast_mul, ← hb i hi]
        ring
  have hdvd : ((m ^ n : ℕ) : ℤ) ∣ (d : ℤ) := by
    refine ⟨∑ i ∈ s, b i * z i, ?_⟩
    exact_mod_cast he
  have hle := Int.le_of_dvd (show (0 : ℤ) < d by exact_mod_cast hd) hdvd
  exact hgt.not_ge (by exact_mod_cast hle)

theorem ap_linear : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro V _ _ _ I r l T m hm h
  by_contra hbad
  have hz (v : V) (hv : ∀ i, T i v = 0) : l v = 0 := by
    by_contra hne
    refine hbad ⟨(l v)⁻¹ • v,?_,?_⟩
    · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hne]
    · intro i
      rw [map_smul,hv,smul_zero]
  obtain ⟨s,c,hc⟩ := ap_dual l T hz
  obtain ⟨n,hn,ht⟩ := ap_den s c m hm (s.sup r)
  obtain ⟨v,hv,he⟩ := h n
  choose! z hz' using he
  apply ht z
  rw [← hv,hc v]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hz' i ((Finset.le_sup (f := r) hi).trans hn)]

end

end ExactLift

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := ExactLift.ap_linear
