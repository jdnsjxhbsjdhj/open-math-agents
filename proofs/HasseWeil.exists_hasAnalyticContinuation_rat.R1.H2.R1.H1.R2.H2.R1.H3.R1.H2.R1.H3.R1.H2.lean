import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# A polynomial solvability criterion from integral approximations

If the equations generate the unit ideal, a finite polynomial
combination gives one. At integral arguments, each monomial is an
integer. Hence the same finite collection of complex coefficients
expresses one with integer multipliers divisible by arbitrarily large
powers. Projection to the rationals and clearing denominators exclude
this. The Nullstellensatz gives a common zero of the proper ideal.
-/

namespace PolynomialLift

open scoped Classical
noncomputable section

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

open MvPolynomial

/-- A polynomial identity for one forces a fixed integer to be
divisible by every power of the modulus after clearing denominators. -/
lemma nh_proper {d : ℕ} {I : Type} (r : I → ℕ) (P : I → MvPolynomial (Fin d) ℂ)
    (m : ℕ) (hm : 2 ≤ m)
    (h : ∀ n : ℕ, ∃ x : Fin d → ℤ, ∀ i, r i ≤ n →
      ∃ z : ℤ, eval (fun j => (x j : ℂ)) (P i) = (m : ℂ)^n*(z : ℂ)) :
    Ideal.span (Set.range P) ≠ ⊤ := by
  intro he
  obtain ⟨c,hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp
    (show (1 : MvPolynomial (Fin d) ℂ) ∈ Ideal.span (Set.range P) by rw [he]; trivial)
  let s := c.support.sigma (fun i => (c i).support)
  let a : (Σ _ : I, Fin d →₀ ℕ) → ℂ := fun k => (c k.1).coeff k.2
  obtain ⟨n,hn,ht⟩ := ap_den s a m hm (c.support.sup r)
  obtain ⟨x,hx⟩ := h n
  choose! z hz using hx
  let u (k : Σ _ : I, Fin d →₀ ℕ) : ℤ := (∏ j : Fin d, x j ^ k.2 j) * z k.1
  apply ht u
  have hv := congrArg (eval (fun j => (x j : ℂ))) hc
  simp only [Finsupp.sum,map_sum,map_mul,map_one] at hv
  rw [← hv,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hz i ((Finset.le_sup (f := r) hi).trans hn),eval_eq',Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  dsimp only [a,u]
  rw [Int.cast_mul,Int.cast_prod]
  simp only [Int.cast_pow]
  ring

theorem nh_compact : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro d I r P m hm h
  obtain ⟨J,hJ,hsub⟩ := Ideal.exists_le_maximal _ (nh_proper r P m hm h)
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hJ
  refine ⟨x,fun i => ?_⟩
  have hmem := hsub (Ideal.subset_span (show P i ∈ Set.range P from ⟨i,rfl⟩))
  rw [hx] at hmem
  exact mem_vanishingIdeal_iff.mp hmem x rfl

end

end PolynomialLift

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1.H2 := PolynomialLift.nh_compact
