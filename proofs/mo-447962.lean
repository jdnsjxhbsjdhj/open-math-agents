import OMAStatements.S_mo_447962
import Mathlib

open OMA.S_mo_447962 MeasureTheory Polynomial Set

lemma card2 (b c : ℝ) (h : 0 ≤ b^2 - 4*c) :
    (X ^ 2 + C b * X + C c : ℝ[X]).roots.card = 2 := by
  set s := Real.sqrt (b^2 - 4*c)
  have hs : s * s = b^2 - 4*c := Real.mul_self_sqrt h
  have : (X ^ 2 + C b * X + C c : ℝ[X]) = (X - C ((-b + s)/2)) * (X - C ((-b - s)/2)) := by
    have key : ∀ r1 r2 : ℝ, (X - C r1) * (X - C r2) = (X ^ 2 - C (r1 + r2) * X + C (r1 * r2) : ℝ[X]) := by
      intro r1 r2; simp only [map_add, map_mul]; ring
    rw [key]
    have e1 : (-b + s)/2 + (-b - s)/2 = -b := by ring
    have e2 : (-b + s)/2 * ((-b - s)/2) = c := by nlinarith
    rw [e1, e2, map_neg]; ring
  rw [this, roots_mul (by exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
  simp

lemma card0 (b c : ℝ) (h : b^2 - 4*c < 0) :
    (X ^ 2 + C b * X + C c : ℝ[X]).roots.card = 0 := by
  rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hne : (X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0 := by
    intro h0; have := congrArg (fun p => p.coeff 2) h0; simp at this
  rw [mem_roots hne, IsRoot.def] at hx
  simp at hx
  nlinarith [sq_nonneg (2*x + b)]

lemma set2_eq : rootCountSet 2 = {p : ℝ × ℝ | p.1 ∈ Icc (-1:ℝ) 1 ∧ p.2 ∈ Icc (-1:ℝ) 1 ∧ p.1 ≤ p.2^2/4} := by
  ext ⟨c, b⟩
  simp only [rootCountSet, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hc
    rw [card0 b c (by linarith [not_le.mp hc])] at h3; exact absurd h3 (by norm_num)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, card2 b c (by linarith)⟩

lemma set0_eq : rootCountSet 0 = {p : ℝ × ℝ | p.1 ∈ Icc (-1:ℝ) 1 ∧ p.2 ∈ Icc (-1:ℝ) 1 ∧ p.2^2/4 < p.1} := by
  ext ⟨c, b⟩
  simp only [rootCountSet, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hc
    rw [card2 b c (by linarith [not_lt.mp hc])] at h3; exact absurd h3 (by norm_num)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, card0 b c (by linarith)⟩

lemma vol2 : volume (rootCountSet 2) = ENNReal.ofReal (13/6) := by
  rw [set2_eq, Measure.volume_eq_prod, Measure.prod_apply_symm (by measurability)]
  have hsl : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹'
      {p : ℝ × ℝ | p.1 ∈ Icc (-1:ℝ) 1 ∧ p.2 ∈ Icc (-1:ℝ) 1 ∧ p.1 ≤ p.2^2/4}) =
      (Icc (-1:ℝ) 1).indicator (fun y => ENNReal.ofReal (y^2/4 + 1)) y := by
    intro y
    by_cases hy : y ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem hy]
      have : (fun x : ℝ => (x, y)) ⁻¹'
          {p : ℝ × ℝ | p.1 ∈ Icc (-1:ℝ) 1 ∧ p.2 ∈ Icc (-1:ℝ) 1 ∧ p.1 ≤ p.2^2/4} = Icc (-1) (y^2/4) := by
        ext x; simp only [mem_preimage, mem_setOf_eq, mem_Icc] at *
        constructor
        · rintro ⟨⟨h1, _⟩, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by nlinarith⟩, hy, h3⟩
      rw [this, Real.volume_Icc]; congr 1; ring
    · rw [indicator_of_notMem hy]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext x; simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, h2, _⟩; exact hy h2
  simp_rw [hsl]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    congr 1
    simp [integral_add, integral_div, integral_pow]
    norm_num
  · exact (by fun_prop : Continuous fun y : ℝ => y^2/4 + 1).integrableOn_Icc
  · exact Filter.Eventually.of_forall (fun y => by positivity)

lemma vol0 : volume (rootCountSet 0) = ENNReal.ofReal (11/6) := by
  rw [set0_eq, Measure.volume_eq_prod, Measure.prod_apply_symm (by measurability)]
  have hsl : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹'
      {p : ℝ × ℝ | p.1 ∈ Icc (-1:ℝ) 1 ∧ p.2 ∈ Icc (-1:ℝ) 1 ∧ p.2^2/4 < p.1}) =
      (Icc (-1:ℝ) 1).indicator (fun y => ENNReal.ofReal (1 - y^2/4)) y := by
    intro y
    by_cases hy : y ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem hy]
      have : (fun x : ℝ => (x, y)) ⁻¹'
          {p : ℝ × ℝ | p.1 ∈ Icc (-1:ℝ) 1 ∧ p.2 ∈ Icc (-1:ℝ) 1 ∧ p.2^2/4 < p.1} = Ioc (y^2/4) 1 := by
        ext x; simp only [mem_preimage, mem_setOf_eq, mem_Icc, mem_Ioc] at *
        constructor
        · rintro ⟨⟨_, h1⟩, _, h3⟩; exact ⟨h3, h1⟩
        · rintro ⟨h3, h1⟩; exact ⟨⟨by nlinarith, h1⟩, hy, h3⟩
      rw [this, Real.volume_Ioc]
    · rw [indicator_of_notMem hy]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext x; simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, h2, _⟩; exact hy h2
  simp_rw [hsl]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    congr 1
    simp [integral_sub, integral_div, integral_pow]
    norm_num
  · exact (by fun_prop : Continuous fun y : ℝ => 1 - y^2/4).integrableOn_Icc
  · show ∀ᵐ y ∂(volume.restrict (Icc (-1:ℝ) 1)), (0:ℝ) ≤ 1 - y^2/4
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall (fun y hy => by simp only [mem_Icc] at hy; nlinarith)

theorem OMA.solution : type_of% @OMA.S_mo_447962.main := by
  refine ⟨vol2, vol0, ?_⟩
  rw [vol2, vol0, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
