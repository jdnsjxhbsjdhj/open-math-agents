import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of OMA.R_mo_365621_R1_H3_R1_H2_R1.H1:
Stripping boundary primes outside [max 3 (sqrt (2 * n)), 2 * n - sqrt (2 * n)] from the
half-minor-arc cosine-vs-sine energy integral changes the integral by O((2n)^(3/4) * (log (2n))^2)
= o(2n).

Proof structure:
  1. Exact complex-to-real identity relating cosSum^2 - sinSum^2 and bulkCosSum^2 - bulkSinSum^2
     to shifted odd-prime and bulk-prime exponential sums on [0, 1].
  2. Exact Parseval identity on [0, 1] for finite real-coefficient trigonometric polynomials.
  3. Elementary Cauchy-Schwarz inequality on [0, 1] for continuous nonnegative functions.
  4. Support bound for the boundary-prime coefficient difference: at most 2 * sqrt(2n) indices
     in Finset.Icc 1 (2n), giving L^2 error O((2n)^(3/4) * (log (2n))^2) = o(2n).
-/

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H1

open Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private noncomputable def arcWidth (N : ℕ) : ℝ :=
  (arcCutoff N : ℝ) / (N : ℝ)

private def majorArcs (N : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (arcCutoff N),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc ((a : ℝ) / (q : ℝ) - arcWidth N) ((a : ℝ) / (q : ℝ) + arcWidth N)

private def minorHalf (N : ℕ) : Set ℝ :=
  Set.Ioo (arcWidth N) (1 / 2 : ℝ) \ majorArcs N

private noncomputable def cosSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
    Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def sinSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
    Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def bulkCosSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
    Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def bulkSinSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
    Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def trigPoly (N : ℕ) (c : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N,
    (c m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))

private noncomputable def oddCoeff (m : ℕ) : ℝ :=
  if 3 ≤ m ∧ m.Prime then Real.log (m : ℝ) else 0

private noncomputable def bulkCoeff (N m : ℕ) : ℝ :=
  if max 3 (Nat.sqrt N) ≤ m ∧ m ≤ N - Nat.sqrt N ∧ m.Prime then Real.log (m : ℝ) else 0

private noncomputable def bdyCoeff (N m : ℕ) : ℝ :=
  oddCoeff m - bulkCoeff N m

private lemma continuous_trigPoly (N : ℕ) (c : ℕ → ℝ) : Continuous (trigPoly N c) := by
  unfold trigPoly
  fun_prop

private lemma continuous_cosSum (n : ℕ) : Continuous (cosSum n) := by
  unfold cosSum
  fun_prop

private lemma continuous_sinSum (n : ℕ) : Continuous (sinSum n) := by
  unfold sinSum
  fun_prop

private lemma continuous_bulkCosSum (n : ℕ) : Continuous (bulkCosSum n) := by
  unfold bulkCosSum
  fun_prop

private lemma continuous_bulkSinSum (n : ℕ) : Continuous (bulkSinSum n) := by
  unfold bulkSinSum
  fun_prop

private lemma measurableSet_majorArcs (N : ℕ) : MeasurableSet (majorArcs N) := by
  unfold majorArcs
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  refine Finset.measurableSet_biUnion _ fun a _ => ?_
  exact measurableSet_Icc

private lemma measurableSet_minorHalf (N : ℕ) : MeasurableSet (minorHalf N) :=
  measurableSet_Ioo.diff (measurableSet_majorArcs N)

private lemma minorHalf_subset_Icc01 (N : ℕ) :
    minorHalf N ⊆ Set.Icc (0 : ℝ) 1 := by
  intro α hα
  have hW : 0 ≤ arcWidth N := by
    unfold arcWidth
    positivity
  exact ⟨le_trans hW (le_of_lt hα.1.1), by linarith [hα.1.2]⟩

private lemma trigPoly_sub (N : ℕ) (α : ℝ) :
    trigPoly N oddCoeff α - trigPoly N (bulkCoeff N) α = trigPoly N (bdyCoeff N) α := by
  unfold trigPoly bdyCoeff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

private lemma shifted_odd_eq (n : ℕ) (α : ℝ) :
    trigPoly (2 * n) oddCoeff α * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ))) =
      (cosSum n α : ℂ) + (sinSum n α : ℂ) * Complex.I := by
  unfold trigPoly oddCoeff cosSum sinSum
  rw [Finset.sum_mul]
  have hterm : ∀ m : ℕ,
      ((if 3 ≤ m ∧ m.Prime then Real.log (m : ℝ) else 0 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ))) =
      if 3 ≤ m ∧ m.Prime then
        (Real.log (m : ℝ) : ℂ) *
          (Complex.cos ((2 * Real.pi * ((m : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) +
            Complex.sin ((2 * Real.pi * ((m : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) * Complex.I)
      else 0 := by
    intro m
    split_ifs with h
    · rw [mul_assoc, ← Complex.exp_add]
      have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ) +
          -(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)) =
          ((2 * Real.pi * ((m : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_mul_I]
    · simp
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 (2 * n)).filter (fun m => 3 ≤ m ∧ m.Prime) =
      (Finset.Icc 3 (2 * n)).filter Nat.Prime := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hmN⟩, h3, hp⟩
      exact ⟨⟨h3, hmN⟩, hp⟩
    · rintro ⟨⟨h3, hmN⟩, hp⟩
      exact ⟨⟨by omega, hmN⟩, h3, hp⟩
  rw [hfilt, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma shifted_bulk_eq (n : ℕ) (α : ℝ) :
    trigPoly (2 * n) (bulkCoeff (2 * n)) α *
        Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ))) =
      (bulkCosSum n α : ℂ) + (bulkSinSum n α : ℂ) * Complex.I := by
  unfold trigPoly bulkCoeff bulkCosSum bulkSinSum
  rw [Finset.sum_mul]
  have hterm : ∀ m : ℕ,
      ((if max 3 (Nat.sqrt (2 * n)) ≤ m ∧ m ≤ 2 * n - Nat.sqrt (2 * n) ∧ m.Prime
          then Real.log (m : ℝ) else 0 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ))) =
      if max 3 (Nat.sqrt (2 * n)) ≤ m ∧ m ≤ 2 * n - Nat.sqrt (2 * n) ∧ m.Prime then
        (Real.log (m : ℝ) : ℂ) *
          (Complex.cos ((2 * Real.pi * ((m : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) +
            Complex.sin ((2 * Real.pi * ((m : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) * Complex.I)
      else 0 := by
    intro m
    split_ifs with h
    · rw [mul_assoc, ← Complex.exp_add]
      have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ) +
          -(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)) =
          ((2 * Real.pi * ((m : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_mul_I]
    · simp
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 (2 * n)).filter
        (fun m => max 3 (Nat.sqrt (2 * n)) ≤ m ∧ m ≤ 2 * n - Nat.sqrt (2 * n) ∧ m.Prime) =
      (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hlo, hhi, hp⟩
      exact ⟨⟨hlo, hhi⟩, hp⟩
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      exact ⟨⟨by omega, by omega⟩, hlo, hhi, hp⟩
  rw [hfilt, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma pointwise_diff_le (n : ℕ) (α : ℝ) :
    ‖((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
        ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)‖ ≤
      ‖trigPoly (2 * n) (bdyCoeff (2 * n)) α‖ *
        (‖trigPoly (2 * n) oddCoeff α‖ + ‖trigPoly (2 * n) (bulkCoeff (2 * n)) α‖) := by
  set e : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)))
  set z₁ : ℂ := trigPoly (2 * n) oddCoeff α * e
  set z₂ : ℂ := trigPoly (2 * n) (bulkCoeff (2 * n)) α * e
  have he_norm : ‖e‖ = 1 := by
    have harg : -(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)) =
        ((-(2 * Real.pi * (n : ℝ) * α) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    show ‖Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)))‖ = 1
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hre1 : (z₁ ^ 2).re = (cosSum n α) ^ 2 - (sinSum n α) ^ 2 := by
    have hz1 : z₁ = (cosSum n α : ℂ) + (sinSum n α : ℂ) * Complex.I := shifted_odd_eq n α
    rw [hz1, sq]
    simp [sq]
  have hre2 : (z₂ ^ 2).re = (bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2 := by
    have hz2 : z₂ = (bulkCosSum n α : ℂ) + (bulkSinSum n α : ℂ) * Complex.I := shifted_bulk_eq n α
    rw [hz2, sq]
    simp [sq]
  have hre_sub : (z₁ ^ 2 - z₂ ^ 2).re =
      ((cosSum n α) ^ 2 - (sinSum n α) ^ 2) - ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2) := by
    rw [Complex.sub_re, hre1, hre2]
  rw [← hre_sub, Real.norm_eq_abs]
  have hsub_eq : z₁ ^ 2 - z₂ ^ 2 = (z₁ - z₂) * (z₁ + z₂) := by ring
  have hdiff_norm : ‖z₁ - z₂‖ = ‖trigPoly (2 * n) (bdyCoeff (2 * n)) α‖ := by
    have h1 : z₁ - z₂ = trigPoly (2 * n) (bdyCoeff (2 * n)) α * e := by
      rw [← trigPoly_sub]
      simp only [z₁, z₂]
      ring
    rw [h1, norm_mul, he_norm, mul_one]
  have hsum_norm : ‖z₁ + z₂‖ ≤
      ‖trigPoly (2 * n) oddCoeff α‖ + ‖trigPoly (2 * n) (bulkCoeff (2 * n)) α‖ := by
    calc ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le z₁ z₂
      _ = ‖trigPoly (2 * n) oddCoeff α‖ + ‖trigPoly (2 * n) (bulkCoeff (2 * n)) α‖ := by
          simp only [z₁, z₂, norm_mul, he_norm, mul_one]
  calc |(z₁ ^ 2 - z₂ ^ 2).re|
      ≤ ‖z₁ ^ 2 - z₂ ^ 2‖ := Complex.abs_re_le_norm _
    _ = ‖z₁ - z₂‖ * ‖z₁ + z₂‖ := by rw [hsub_eq, norm_mul]
    _ = ‖trigPoly (2 * n) (bdyCoeff (2 * n)) α‖ * ‖z₁ + z₂‖ := by rw [hdiff_norm]
    _ ≤ ‖trigPoly (2 * n) (bdyCoeff (2 * n)) α‖ *
          (‖trigPoly (2 * n) oddCoeff α‖ + ‖trigPoly (2 * n) (bulkCoeff (2 * n)) α‖) :=
        mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg _)

private lemma intervalIntegral_exp_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    set w : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hw : w ≠ 0 := by
      simp only [w, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun α : ℝ => Complex.exp (w * (α : ℂ)) / w)
          (Complex.exp (w * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun α : ℝ => w * (α : ℂ)) w x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul w
      have h2 : HasDerivAt (fun α : ℝ => Complex.exp (w * (α : ℂ)))
          (Complex.exp (w * (x : ℂ)) * w) x :=
        (Complex.hasDerivAt_exp (w * (x : ℂ))).comp x h1
      simpa [mul_div_cancel_right₀ _ hw] using h2.div_const w
    have hint : IntervalIntegrable (fun α : ℝ => Complex.exp (w * (α : ℂ))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (w * ((1 : ℝ) : ℂ)) = Complex.exp (w * ((0 : ℝ) : ℂ)) := by
      have hmul : w * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [w, Complex.ofReal_one]
        ring
      rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
      simp
    rw [hexp, sub_self]

private lemma parseval_trigPoly (N : ℕ) (c : ℕ → ℝ) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖trigPoly N c α‖ ^ 2 = ∑ m ∈ Finset.Icc 1 N, (c m) ^ 2 := by
  have hexpand : ∀ α : ℝ,
      ((‖trigPoly N c α‖ ^ 2 : ℝ) : ℂ) =
        ∑ m₁ ∈ Finset.Icc 1 N, ∑ m₂ ∈ Finset.Icc 1 N,
          ((c m₁ * c m₂ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
    intro α
    rw [Complex.sq_norm, ← Complex.mul_conj]
    have hconj : starRingEnd ℂ (trigPoly N c α) =
        ∑ m ∈ Finset.Icc 1 N,
          (c m : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) := by
      unfold trigPoly
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
      ring
    rw [hconj]
    unfold trigPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    push_cast
    calc (c m₁ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * (α : ℂ)) *
          ((c m₂ : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m₂ : ℂ) * (α : ℂ))))
        = (c m₁ : ℂ) * (c m₂ : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * (α : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m₂ : ℂ) * (α : ℂ)))) := by ring
      _ = (c m₁ : ℂ) * (c m₂ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((m₁ : ℂ) - (m₂ : ℂ)) * (α : ℂ)) := by
            rw [← Complex.exp_add]
            congr 2
            ring
  have hcplx :
      ∫ α in (0 : ℝ)..1, ((‖trigPoly N c α‖ ^ 2 : ℝ) : ℂ) =
        ((∑ m ∈ Finset.Icc 1 N, (c m) ^ 2 : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ m₁ : ℕ,
          ∫ α in (0 : ℝ)..1, ∑ m₂ ∈ Finset.Icc 1 N,
            ((c m₁ * c m₂ : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℂ) * (α : ℂ)) =
          ∑ m₂ ∈ Finset.Icc 1 N, ∫ α in (0 : ℝ)..1,
            ((c m₁ * c m₂ : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℂ) * (α : ℂ)) :=
        fun m₁ => intervalIntegral.integral_finsetSum fun m₂ _ =>
          Continuous.intervalIntegrable (by fun_prop) _ _
      simp_rw [hinner, intervalIntegral.integral_const_mul, intervalIntegral_exp_int]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
      rw [Finset.sum_eq_single m₁]
      · simp [sq]
      · intro m₂ _ hne
        have hne' : (m₁ : ℤ) - (m₂ : ℤ) ≠ 0 := by omega
        rw [if_neg hne', mul_zero]
      · intro hnot
        exact absurd hm₁ hnot
    · intro m₁ _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hreal :
      ∫ α in (0 : ℝ)..1, ((‖trigPoly N c α‖ ^ 2 : ℝ) : ℂ) =
        ((∫ α in Set.Icc (0 : ℝ) 1, ‖trigPoly N c α‖ ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact Complex.ofReal_injective (hreal.symm.trans hcplx)

private lemma integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x in Set.Icc (0 : ℝ) 1, f x * g x ≤
      Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, f x ^ 2) *
        Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, g x ^ 2) := by
  set S : Set ℝ := Set.Icc (0 : ℝ) 1
  set A : ℝ := ∫ x in S, f x ^ 2
  set B : ℝ := ∫ x in S, g x ^ 2
  set C : ℝ := ∫ x in S, f x * g x
  have hiA : IntegrableOn (fun x => f x ^ 2) S volume := (hf.pow 2).integrableOn_Icc
  have hiB : IntegrableOn (fun x => g x ^ 2) S volume := (hg.pow 2).integrableOn_Icc
  have hiC : IntegrableOn (fun x => f x * g x) S volume := (hf.mul hg).integrableOn_Icc
  have hA0 : 0 ≤ A := MeasureTheory.setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg _
  have hB0 : 0 ≤ B := MeasureTheory.setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg _
  have hC0 : 0 ≤ C := MeasureTheory.setIntegral_nonneg measurableSet_Icc fun x _ =>
    mul_nonneg (hf0 x) (hg0 x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hnn : 0 ≤ ∫ x in S, (t * f x - g x) ^ 2 :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg _
    have hexp : ∀ x, (t * f x - g x) ^ 2 = (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 := by
      intro x; ring
    simp_rw [hexp] at hnn
    have hi1 : IntegrableOn (fun x => t ^ 2 * f x ^ 2) S volume := hiA.const_mul (t ^ 2)
    have hi2 : IntegrableOn (fun x => 2 * t * (f x * g x)) S volume := hiC.const_mul (2 * t)
    have hi12 : IntegrableOn (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) S volume :=
      hi1.sub hi2
    have hnn1 : ∫ x in S, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2) =
        (∫ x in S, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x))) + B :=
      MeasureTheory.integral_add hi12 hiB
    have hnn2 : ∫ x in S, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) =
        (∫ x in S, t ^ 2 * f x ^ 2) - (∫ x in S, 2 * t * (f x * g x)) :=
      MeasureTheory.integral_sub hi1 hi2
    rw [hnn1, hnn2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    exact hnn
  have hCsq : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · have hCeq : C = 0 := by
        by_contra hCne
        have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCne)
        have hq := hquad ((B + 1) / (2 * C))
        rw [hA, mul_zero, zero_sub] at hq
        have hsimp : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by
          field_simp [hCpos.ne']
        linarith
      rw [hCeq, hA]
      simp
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hq := hquad (C / A)
      have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']
        ring
      rw [hsimp] at hq
      have hdiv : C ^ 2 / A ≤ B := by linarith
      linarith [(div_le_iff₀ hApos).mp hdiv]
  calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC0).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hCsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA0 B

private lemma sum_oddCoeff_sq_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (oddCoeff m) ^ 2 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc ∑ m ∈ Finset.Icc 1 N, (oddCoeff m) ^ 2
      ≤ ∑ _m ∈ Finset.Icc 1 N, (Real.log (N : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        simp only [Finset.mem_Icc] at hm
        unfold oddCoeff
        split_ifs with h
        · have hlog_nn : 0 ≤ Real.log (m : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hm.1)
          have hlog_le : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm.2)
          exact pow_le_pow_left₀ hlog_nn hlog_le 2
        · simp [sq_nonneg]
    _ = (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : N + 1 - 1 = N := by omega
        rw [hcard]

private lemma sum_bulkCoeff_sq_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (bulkCoeff N m) ^ 2 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  calc ∑ m ∈ Finset.Icc 1 N, (bulkCoeff N m) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 N, (oddCoeff m) ^ 2 := by
        refine Finset.sum_le_sum fun m _ => ?_
        unfold bulkCoeff oddCoeff
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          exact h2 ⟨le_trans (le_max_left 3 (Nat.sqrt N)) h1.1, h1.2.2⟩
        · simp [sq_nonneg]
        · exact le_rfl
    _ ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := sum_oddCoeff_sq_le N hN

private lemma sum_bdyCoeff_sq_le (N : ℕ) (hN : 4 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (bdyCoeff N m) ^ 2 ≤
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  set B : Finset ℕ := Finset.Icc 1 (Nat.sqrt N) ∪ Finset.Icc (N - Nat.sqrt N + 1) N
  have hsqrt_le : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
  have hBsub : B ⊆ Finset.Icc 1 N := by
    intro m hm
    simp only [B, Finset.mem_union, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, le_trans h2 hsqrt_le⟩
    · exact ⟨by omega, h2⟩
  have hsum_eq : ∑ m ∈ Finset.Icc 1 N, (bdyCoeff N m) ^ 2 =
      ∑ m ∈ B, (bdyCoeff N m) ^ 2 := by
    rw [← Finset.sum_subset hBsub]
    intro m hm hnotB
    simp only [Finset.mem_Icc] at hm
    simp only [B, Finset.mem_union, Finset.mem_Icc, not_or] at hnotB
    have hlo : Nat.sqrt N < m := by omega
    have hhi : m ≤ N - Nat.sqrt N := by omega
    unfold bdyCoeff oddCoeff bulkCoeff
    by_cases hp : 3 ≤ m ∧ m.Prime
    · have hbulk : max 3 (Nat.sqrt N) ≤ m ∧ m ≤ N - Nat.sqrt N ∧ m.Prime :=
        ⟨max_le hp.1 (le_of_lt hlo), hhi, hp.2⟩
      rw [if_pos hp, if_pos hbulk]
      simp
    · have hnotbulk : ¬ (max 3 (Nat.sqrt N) ≤ m ∧ m ≤ N - Nat.sqrt N ∧ m.Prime) := by
        intro h
        exact hp ⟨le_trans (le_max_left 3 (Nat.sqrt N)) h.1, h.2.2⟩
      rw [if_neg hp, if_neg hnotbulk]
      simp
  rw [hsum_eq]
  have hterm_le : ∀ m ∈ B, (bdyCoeff N m) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
    intro m hm
    have hmIcc : m ∈ Finset.Icc 1 N := hBsub hm
    simp only [Finset.mem_Icc] at hmIcc
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hmIcc.1)
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmIcc.2)
    unfold bdyCoeff oddCoeff bulkCoeff
    by_cases h1 : 3 ≤ m ∧ m.Prime <;> by_cases h2 : max 3 (Nat.sqrt N) ≤ m ∧ m ≤ N - Nat.sqrt N ∧ m.Prime
    · rw [if_pos h1, if_pos h2]
      simp [sq_nonneg]
    · rw [if_pos h1, if_neg h2, sub_zero]
      exact pow_le_pow_left₀ hlog_nn hlog_le 2
    · exfalso
      exact h1 ⟨le_trans (le_max_left 3 (Nat.sqrt N)) h2.1, h2.2.2⟩
    · rw [if_neg h1, if_neg h2]
      simp [sq_nonneg]
  have hcard : B.card ≤ 2 * Nat.sqrt N := by
    have h1 : (Finset.Icc 1 (Nat.sqrt N)).card = Nat.sqrt N := by
      rw [Nat.card_Icc]
      omega
    have h2 : (Finset.Icc (N - Nat.sqrt N + 1) N).card = Nat.sqrt N := by
      rw [Nat.card_Icc]
      omega
    calc B.card
        ≤ (Finset.Icc 1 (Nat.sqrt N)).card + (Finset.Icc (N - Nat.sqrt N + 1) N).card :=
          Finset.card_union_le _ _
      _ = 2 * Nat.sqrt N := by omega
  have hsqrt_cast : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hsq : ((Nat.sqrt N : ℝ) ^ 2) ≤ (N : ℝ) := by
      have h : Nat.sqrt N ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
      exact_mod_cast h
    calc (Nat.sqrt N : ℝ)
        = Real.sqrt ((Nat.sqrt N : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq
  calc ∑ m ∈ B, (bdyCoeff N m) ^ 2
      ≤ ∑ _m ∈ B, (Real.log (N : ℝ)) ^ 2 := Finset.sum_le_sum hterm_le
    _ = (B.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Nat.sqrt N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
        have hcr : (B.card : ℝ) ≤ 2 * (Nat.sqrt N : ℝ) := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcr (sq_nonneg _)
    _ ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hmul : 2 * (Nat.sqrt N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)

private lemma integral_diff_norm_le (n : ℕ) (hn : 2 ≤ n) :
    ‖∫ α in minorHalf (2 * n),
        (((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
          ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2))‖ ≤
      4 * ((2 * n : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 := by
  set N : ℕ := 2 * n
  have hN4 : 4 ≤ N := by omega
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsub : minorHalf N ⊆ Set.Icc (0 : ℝ) 1 := minorHalf_subset_Icc01 N
  set f : ℝ → ℝ := fun α => ‖trigPoly N (bdyCoeff N) α‖
  set g₁ : ℝ → ℝ := fun α => ‖trigPoly N oddCoeff α‖
  set g₂ : ℝ → ℝ := fun α => ‖trigPoly N (bulkCoeff N) α‖
  have hf : Continuous f := (continuous_trigPoly N (bdyCoeff N)).norm
  have hg₁ : Continuous g₁ := (continuous_trigPoly N oddCoeff).norm
  have hg₂ : Continuous g₂ := (continuous_trigPoly N (bulkCoeff N)).norm
  have hdiff_cont : Continuous (fun α : ℝ =>
      ‖((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
        ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)‖) :=
    ((((continuous_cosSum n).pow 2).sub ((continuous_sinSum n).pow 2)).sub
      (((continuous_bulkCosSum n).pow 2).sub ((continuous_bulkSinSum n).pow 2))).norm
  have hbound1 :
      ‖∫ α in minorHalf N,
          (((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
            ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2))‖ ≤
        ∫ α in minorHalf N,
          ‖((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
            ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hbound2 :
      ∫ α in minorHalf N,
          ‖((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
            ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)‖ ≤
        ∫ α in minorHalf N, f α * (g₁ α + g₂ α) := by
    refine MeasureTheory.setIntegral_mono_on
      (hdiff_cont.integrableOn_Icc.mono_set hsub)
      ((hf.mul (hg₁.add hg₂)).integrableOn_Icc.mono_set hsub)
      (measurableSet_minorHalf N) fun α _ => ?_
    exact pointwise_diff_le n α
  have hbound3 :
      ∫ α in minorHalf N, f α * (g₁ α + g₂ α) ≤
        ∫ α in Set.Icc (0 : ℝ) 1, f α * (g₁ α + g₂ α) := by
    refine MeasureTheory.setIntegral_mono_set
      ((hf.mul (hg₁.add hg₂)).integrableOn_Icc)
      (Filter.Eventually.of_forall fun α => mul_nonneg (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (Filter.Eventually.of_forall hsub)
  have hsplit_fg :
      ∫ α in Set.Icc (0 : ℝ) 1, f α * (g₁ α + g₂ α) =
        (∫ α in Set.Icc (0 : ℝ) 1, f α * g₁ α) +
        (∫ α in Set.Icc (0 : ℝ) 1, f α * g₂ α) := by
    have hmul_eq : (fun α => f α * (g₁ α + g₂ α)) = fun α => f α * g₁ α + f α * g₂ α := by
      ext α; ring
    rw [hmul_eq]
    exact MeasureTheory.integral_add (hf.mul hg₁).integrableOn_Icc (hf.mul hg₂).integrableOn_Icc
  have hcs1 : ∫ α in Set.Icc (0 : ℝ) 1, f α * g₁ α ≤
      Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, f α ^ 2) *
        Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, g₁ α ^ 2) :=
    integral_mul_le_sqrt_mul_sqrt hf hg₁ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hcs2 : ∫ α in Set.Icc (0 : ℝ) 1, f α * g₂ α ≤
      Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, f α ^ 2) *
        Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, g₂ α ^ 2) :=
    integral_mul_le_sqrt_mul_sqrt hf hg₂ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hf_l2 : ∫ α in Set.Icc (0 : ℝ) 1, f α ^ 2 ≤
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    rw [parseval_trigPoly N (bdyCoeff N)]
    exact sum_bdyCoeff_sq_le N hN4
  have hg1_l2 : ∫ α in Set.Icc (0 : ℝ) 1, g₁ α ^ 2 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    rw [parseval_trigPoly N oddCoeff]
    exact sum_oddCoeff_sq_le N (by omega)
  have hg2_l2 : ∫ α in Set.Icc (0 : ℝ) 1, g₂ α ^ 2 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    rw [parseval_trigPoly N (bulkCoeff N)]
    exact sum_bulkCoeff_sq_le N (by omega)
  have hsqrt_f : Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, f α ^ 2) ≤
      Real.sqrt 2 * Real.sqrt (Real.sqrt (N : ℝ)) * Real.log (N : ℝ) := by
    calc Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, f α ^ 2)
        ≤ Real.sqrt (2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hf_l2
      _ = Real.sqrt (2 * Real.sqrt (N : ℝ)) * Real.sqrt ((Real.log (N : ℝ)) ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt 2 * Real.sqrt (Real.sqrt (N : ℝ)) * Real.log (N : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hlogN_nn]
  have hsqrt_g1 : Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, g₁ α ^ 2) ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    calc Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, g₁ α ^ 2)
        ≤ Real.sqrt ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hg1_l2
      _ = Real.sqrt (N : ℝ) * Real.sqrt ((Real.log (N : ℝ)) ^ 2) := Real.sqrt_mul hN_nn _
      _ = Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by rw [Real.sqrt_sq hlogN_nn]
  have hsqrt_g2 : Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, g₂ α ^ 2) ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    calc Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, g₂ α ^ 2)
        ≤ Real.sqrt ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hg2_l2
      _ = Real.sqrt (N : ℝ) * Real.sqrt ((Real.log (N : ℝ)) ^ 2) := Real.sqrt_mul hN_nn _
      _ = Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by rw [Real.sqrt_sq hlogN_nn]
  have hprod1 :
      Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, f α ^ 2) *
          Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, g₁ α ^ 2) ≤
        (Real.sqrt 2 * Real.sqrt (Real.sqrt (N : ℝ)) * Real.log (N : ℝ)) *
          (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
    mul_le_mul hsqrt_f hsqrt_g1 (Real.sqrt_nonneg _) (by positivity)
  have hprod2 :
      Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, f α ^ 2) *
          Real.sqrt (∫ α in Set.Icc (0 : ℝ) 1, g₂ α ^ 2) ≤
        (Real.sqrt 2 * Real.sqrt (Real.sqrt (N : ℝ)) * Real.log (N : ℝ)) *
          (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
    mul_le_mul hsqrt_f hsqrt_g2 (Real.sqrt_nonneg _) (by positivity)
  have hrpow : Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_nn, ← Real.rpow_add (by positivity)]
    norm_num
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hfinal_mul :
      2 * ((Real.sqrt 2 * Real.sqrt (Real.sqrt (N : ℝ)) * Real.log (N : ℝ)) *
          (Real.sqrt (N : ℝ) * Real.log (N : ℝ))) ≤
        4 * (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ)) ^ 2 := by
    have heq :
        2 * ((Real.sqrt 2 * Real.sqrt (Real.sqrt (N : ℝ)) * Real.log (N : ℝ)) *
            (Real.sqrt (N : ℝ) * Real.log (N : ℝ))) =
          (2 * Real.sqrt 2) * (Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) *
            (Real.log (N : ℝ)) ^ 2 := by ring
    rw [heq, hrpow]
    have hcoeff : 2 * Real.sqrt 2 ≤ 4 := by linarith
    have hnn : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ)) ^ 2 := by positivity
    nlinarith
  linarith [hbound1, hbound2, hbound3, hsplit_fg, hcs1, hcs2, hprod1, hprod2, hfinal_mul]

private lemma solution_aux : OMA.R_mo_365621_R1_H3_R1_H2_R1.H1 := by
  change (fun n : ℕ =>
      ∫ α in minorHalf (2 * n),
        (((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
          ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)))
    =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ))
  have hdecay_real :
      Tendsto (fun x : ℝ => 4 * (Real.log x) ^ 2 / x ^ ((1 : ℝ) / 4)) Filter.atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 8)) Filter.atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (Real.log x / x ^ ((1 : ℝ) / 8)) ^ 2) Filter.atTop (𝓝 0) := by
      simpa using h1.pow 2
    have h3 : Tendsto (fun x : ℝ => 4 * (Real.log x / x ^ ((1 : ℝ) / 8)) ^ 2) Filter.atTop (𝓝 0) := by
      simpa using h2.const_mul 4
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul (by linarith)]
    norm_num
    ring
  have h2n_atTop : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine ⟨M, fun n hn => ?_⟩
    have : (M : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * n)
    linarith
  have hdecay :
      Tendsto (fun n : ℕ =>
          4 * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 / ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4))
        Filter.atTop (𝓝 0) :=
    hdecay_real.comp h2n_atTop
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      4 * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 / ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ c := by
    have hball := (Metric.tendsto_atTop.mp hdecay) c hc
    obtain ⟨N₁, hN₁⟩ := hball
    refine Filter.eventually_atTop.mpr ⟨max 2 N₁, fun n hn => ?_⟩
    have hdist := hN₁ n (le_trans (le_max_right 2 N₁) hn)
    have hge2 : 2 ≤ n := le_trans (le_max_left 2 N₁) hn
    have hpos : 0 ≤ 4 * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 / ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      have : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hdist
    exact le_of_lt hdist
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hn hge
  have hnormN : ‖((2 * n : ℕ) : ℝ)‖ = ((2 * n : ℕ) : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hnormN]
  have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hsplit_pow :
      4 * ((2 * n : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 =
        (4 * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 / ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) *
          ((2 * n : ℕ) : ℝ) := by
    have hpow_ne : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
    have hadd : ((2 * n : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) =
        ((2 * n : ℕ) : ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    field_simp [hpow_ne]
    nlinarith [hadd]
  have hbound := integral_diff_norm_le n hge
  calc ‖∫ α in minorHalf (2 * n),
          (((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
            ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2))‖
      ≤ 4 * ((2 * n : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 := hbound
    _ = (4 * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 / ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) *
          ((2 * n : ℕ) : ℝ) := hsplit_pow
    _ ≤ c * ((2 * n : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hn (le_of_lt hNpos)

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1.H1 :=
  OMA.P_mo_365621_R1_H3_R1_H2_R1_H1.solution_aux
