import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Proof of Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3
-- Credit: @bigdegenenergy
-- Proves (1) the Gauss circle count 3.1 * R^2 <= #disk(R) <= 3.2 * R^2 for R >= 1000,
-- and (2) the 4-fold symmetric 2D disk Hermite extrapolation estimate for entire functions.

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3

open Real Complex Metric Set Filter Topology Finset

private noncomputable def disk (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2)

private def gaussPt (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma gaussPt_injective : Function.Injective gaussPt := by
  intro p q hpq
  have hre := congrArg Complex.re hpq
  have him := congrArg Complex.im hpq
  simp [gaussPt] at hre him
  exact Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him)

private lemma norm_gaussPt_sq (p : ℤ × ℤ) :
    ‖gaussPt p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [gaussPt, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma norm_gaussPt_le_of_mem {R : ℕ} {p : ℤ × ℤ} (hp : p ∈ disk R) :
    ‖gaussPt p‖ ≤ (R : ℝ) := by
  have hle : p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2 := (Finset.mem_filter.mp hp).2
  have hle_r : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by exact_mod_cast hle
  rw [← norm_gaussPt_sq] at hle_r
  nlinarith [norm_nonneg (gaussPt p), Nat.cast_nonneg (α := ℝ) R]

private lemma one_le_norm_gaussPt_sub {p q : ℤ × ℤ} (hne : p ≠ q) :
    1 ≤ ‖gaussPt p - gaussPt q‖ := by
  have hsq : ‖gaussPt p - gaussPt q‖ ^ 2 = ((p.1 - q.1 : ℤ) : ℝ) ^ 2 + ((p.2 - q.2 : ℤ) : ℝ) ^ 2 := by
    have hsub : gaussPt p - gaussPt q = gaussPt (p.1 - q.1, p.2 - q.2) := by
      simp [gaussPt]; ring
    rw [hsub, norm_gaussPt_sq]
  have h1 : (1 : ℤ) ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    by_contra hlt
    push_neg at hlt
    have h0 : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h1' : p.1 - q.1 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2' : p.2 - q.2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact hne (Prod.ext (by omega) (by omega))
  have h1r : (1 : ℝ) ≤ ‖gaussPt p - gaussPt q‖ ^ 2 := by
    rw [hsq]
    exact_mod_cast h1
  nlinarith [norm_nonneg (gaussPt p - gaussPt q)]

section GaussCircle

private lemma integral_sqrt_R_sq_sub (R : ℕ) :
    ∫ x in (-(R : ℝ))..(R : ℝ), Real.sqrt ((R : ℝ) ^ 2 - x ^ 2) = Real.pi / 2 * (R : ℝ) ^ 2 := by
  by_cases hR : R = 0
  · subst hR; simp
  · have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR
    have hsub : ∫ u in (-1 : ℝ)..1, Real.sqrt ((R : ℝ) ^ 2 - ((R : ℝ) * u) ^ 2) =
        (R : ℝ) * ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have heq : (R : ℝ) ^ 2 - ((R : ℝ) * u) ^ 2 = (R : ℝ) ^ 2 * (1 - u ^ 2) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR_pos.le]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := (1 : ℝ))
      (f := fun x => Real.sqrt ((R : ℝ) ^ 2 - x ^ 2)) (c := (R : ℝ)) hR_pos.ne'
    simp only [mul_neg, mul_one, smul_eq_mul] at hcomp
    rw [hsub, integral_sqrt_one_sub_sq] at hcomp
    have hmul := congrArg (fun x => (R : ℝ) * x) hcomp.symm
    field_simp [hR_pos.ne'] at hmul
    linarith

private lemma integral_sqrt_R_sq_sub_half (R : ℕ) :
    ∫ x in (0 : ℝ)..(R : ℝ), Real.sqrt ((R : ℝ) ^ 2 - x ^ 2) = Real.pi / 4 * (R : ℝ) ^ 2 := by
  have heven : ∫ x in (-(R : ℝ))..(0 : ℝ), Real.sqrt ((R : ℝ) ^ 2 - x ^ 2) =
      ∫ x in (0 : ℝ)..(R : ℝ), Real.sqrt ((R : ℝ) ^ 2 - x ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (R : ℝ))
      (f := fun x => Real.sqrt ((R : ℝ) ^ 2 - x ^ 2))
    simp only [neg_zero, neg_sq] at hcomp
    exact hcomp.symm
  have hcont : Continuous (fun x : ℝ => Real.sqrt ((R : ℝ) ^ 2 - x ^ 2)) := by fun_prop
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable (-(R : ℝ)) 0) (hcont.intervalIntegrable 0 (R : ℝ))
  rw [heven, integral_sqrt_R_sq_sub] at hadd
  linarith

private lemma sum_sqrt_Icc_bounds (R : ℕ) :
    Real.pi / 2 * (R : ℝ) ^ 2 - (R : ℝ) ≤
      ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2) ∧
    ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2) ≤
      Real.pi / 2 * (R : ℝ) ^ 2 + (R : ℝ) := by
  let f : ℝ → ℝ := fun x => Real.sqrt ((R : ℝ) ^ 2 - x ^ 2)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    dsimp [f]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hstep_lo : ∀ k ∈ Finset.range R, f ((k + 1 : ℕ) : ℝ) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := by
    intro k _
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc f ((k + 1 : ℕ) : ℝ)
        = ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f ((k + 1 : ℕ) : ℝ) := by
          rw [intervalIntegral.integral_const]; push_cast; simp
      _ ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := by
          refine intervalIntegral.integral_mono_on hle (intervalIntegrable_const)
            (hf_cont.intervalIntegrable _ _) fun x hx => ?_
          exact hf_anti ((Nat.cast_nonneg k).trans hx.1) hx.2
  have hstep_hi : ∀ k ∈ Finset.range R, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x ≤ f (k : ℝ) := by
    intro k _
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x
        ≤ ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f (k : ℝ) := by
          refine intervalIntegral.integral_mono_on hle (hf_cont.intervalIntegrable _ _)
            (intervalIntegrable_const) fun x hx => ?_
          exact hf_anti (Nat.cast_nonneg k) hx.1
      _ = f (k : ℝ) := by
          rw [intervalIntegral.integral_const]; push_cast; simp
  have hint_sum : ∑ k ∈ Finset.range R, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x =
      ∫ x in (0 : ℝ)..(R : ℝ), f x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := fun k : ℕ => (k : ℝ)) (n := R) (f := f) (fun k _ => hf_cont.intervalIntegrable _ _)
    simpa using h
  have hlo_nat : ∑ k ∈ Finset.range R, f ((k + 1 : ℕ) : ℝ) ≤ Real.pi / 4 * (R : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.range R, f ((k + 1 : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range R, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := Finset.sum_le_sum hstep_lo
      _ = ∫ x in (0 : ℝ)..(R : ℝ), f x := hint_sum
      _ = Real.pi / 4 * (R : ℝ) ^ 2 := integral_sqrt_R_sq_sub_half R
  have hhi_nat : Real.pi / 4 * (R : ℝ) ^ 2 ≤ ∑ k ∈ Finset.range R, f (k : ℝ) := by
    calc Real.pi / 4 * (R : ℝ) ^ 2
        = ∫ x in (0 : ℝ)..(R : ℝ), f x := (integral_sqrt_R_sq_sub_half R).symm
      _ = ∑ k ∈ Finset.range R, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := hint_sum.symm
      _ ≤ ∑ k ∈ Finset.range R, f (k : ℝ) := Finset.sum_le_sum hstep_hi
  have hf0 : f 0 = (R : ℝ) := by
    dsimp [f]; rw [zero_pow (by norm_num), sub_zero, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hfR : f (R : ℝ) = 0 := by dsimp [f]; simp
  have hshift : ∑ k ∈ Finset.range R, f (k : ℝ) = (R : ℝ) + ∑ k ∈ Finset.range R, f ((k + 1 : ℕ) : ℝ) := by
    have h1 := Finset.sum_range_succ (fun k => f (k : ℝ)) R
    have h2 := Finset.sum_range_succ' (fun k => f (k : ℝ)) R
    rw [hfR, add_zero] at h1
    rw [Nat.cast_zero, hf0] at h2
    linarith
  -- Relate ∑ a ∈ Icc (-R) R, f a to R + 2 * ∑ k ∈ range R, f (k + 1)
  have hIcc_eq : ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), f (a : ℝ) =
      (R : ℝ) + 2 * ∑ k ∈ Finset.range R, f ((k + 1 : ℕ) : ℝ) := by
    have hsplit : Finset.Icc (-(R : ℤ)) (R : ℤ) =
        insert (0 : ℤ) ((Finset.range R).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) ∪
          (Finset.range R).image (fun k : ℕ => -((k + 1 : ℕ) : ℤ))) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy a 0 with hlt | rfl | hgt
        · right; right
          refine ⟨(-a).toNat - 1, by omega, by omega⟩
        · left; rfl
        · right; left
          refine ⟨a.toNat - 1, by omega, by omega⟩
      · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have h0_notmem : (0 : ℤ) ∉ ((Finset.range R).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) ∪
        (Finset.range R).image (fun k : ℕ => -((k + 1 : ℕ) : ℤ))) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
      constructor <;> intro k _ <;> omega
    have hdisj : Disjoint ((Finset.range R).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ)))
        ((Finset.range R).image (fun k : ℕ => -((k + 1 : ℕ) : ℤ))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨m, _, hm⟩
      omega
    rw [hsplit, Finset.sum_insert h0_notmem, Finset.sum_union hdisj]
    rw [Finset.sum_image (fun x _ y _ h => by omega),
      Finset.sum_image (fun x _ y _ h => by omega)]
    simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, hf0]
    have hneg : ∀ k ∈ Finset.range R, f (-((k + 1 : ℕ) : ℝ)) = f ((k + 1 : ℕ) : ℝ) := by
      intro k _; dsimp [f]; rw [neg_sq]
    rw [Finset.sum_congr rfl hneg]
    ring
  rw [hIcc_eq]
  constructor <;> linarith

private theorem disk_card_bounds (R : ℕ) (hR : 1000 ≤ R) :
    (31 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ ((disk R).card : ℝ) ∧
    ((disk R).card : ℝ) ≤ (32 / 10 : ℝ) * (R : ℝ) ^ 2 := by
  have hcard_sum : (disk R).card =
      ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (2 * Nat.sqrt (R ^ 2 - a.natAbs ^ 2) + 1) := by
    have h1 : disk R = (Finset.Icc (-(R : ℤ)) (R : ℤ)).biUnion (fun a =>
        ((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun b => a ^ 2 + b ^ 2 ≤ (R : ℤ) ^ 2)).image
          (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [disk, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hsq⟩
        exact ⟨a, ha, b, ⟨hb, hsq⟩, rfl⟩
      · rintro ⟨a', ha', b', ⟨hb', hsq⟩, heq⟩
        cases heq
        exact ⟨⟨ha', hb'⟩, hsq⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
      set m : ℕ := Nat.sqrt (R ^ 2 - a.natAbs ^ 2)
      have ha_le : a.natAbs ≤ R := by
        have := Finset.mem_Icc.mp ha; omega
      have hfil_eq : (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun b => a ^ 2 + b ^ 2 ≤ (R : ℤ) ^ 2) =
          Finset.Icc (-(m : ℤ)) (m : ℤ) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have ha_sq : a ^ 2 = (a.natAbs ^ 2 : ℤ) := by
          rw [← Int.natAbs_sq a]
        have hb_sq : b ^ 2 = (b.natAbs ^ 2 : ℤ) := by
          rw [← Int.natAbs_sq b]
        have hm_le_R : m ≤ R := by
          dsimp [m]
          calc Nat.sqrt (R ^ 2 - a.natAbs ^ 2) ≤ Nat.sqrt (R ^ 2) := Nat.sqrt_le_sqrt (Nat.sub_le _ _)
            _ = R := by rw [sq, Nat.sqrt_eq]
        constructor
        · rintro ⟨_, hsq⟩
          have hnat : b.natAbs ^ 2 ≤ R ^ 2 - a.natAbs ^ 2 := by
            have : (a.natAbs ^ 2 : ℤ) + (b.natAbs ^ 2 : ℤ) ≤ (R ^ 2 : ℤ) := by linarith
            have : a.natAbs ^ 2 + b.natAbs ^ 2 ≤ R ^ 2 := by exact_mod_cast this
            omega
          have hbm : b.natAbs ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hnat)
          omega
        · intro ⟨hb1, hb2⟩
          have hbm : b.natAbs ≤ m := by omega
          have hnat : b.natAbs ^ 2 ≤ R ^ 2 - a.natAbs ^ 2 := by
            have := Nat.le_sqrt.mp hbm
            simpa [sq] using this
          have hle_R2 : a.natAbs ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left ha_le 2
          have hsum_nat : a.natAbs ^ 2 + b.natAbs ^ 2 ≤ R ^ 2 := by omega
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have : (a.natAbs ^ 2 : ℤ) + (b.natAbs ^ 2 : ℤ) ≤ (R ^ 2 : ℤ) := by exact_mod_cast hsum_nat
          linarith
      rw [hfil_eq, Int.card_Icc]
      omega
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨b₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hcast : ((disk R).card : ℝ) =
      ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (2 * (Nat.sqrt (R ^ 2 - a.natAbs ^ 2) : ℝ) + 1) := by
    rw [hcard_sum]; push_cast; rfl
  have hsqrt_cmp : ∀ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      2 * Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2) - 1 ≤
        2 * (Nat.sqrt (R ^ 2 - a.natAbs ^ 2) : ℝ) + 1 ∧
      2 * (Nat.sqrt (R ^ 2 - a.natAbs ^ 2) : ℝ) + 1 ≤
        2 * Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2) + 1 := by
    intro a ha
    have ha_le : a.natAbs ≤ R := by have := Finset.mem_Icc.mp ha; omega
    have hsq_le : a.natAbs ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left ha_le 2
    have hsub_cast : ((R ^ 2 - a.natAbs ^ 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 - (a : ℝ) ^ 2 := by
      rw [Nat.cast_sub hsq_le]
      push_cast
      have : (a.natAbs : ℝ) ^ 2 = (a : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
      rw [this]
    have hlo : Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2) - 1 ≤ (Nat.sqrt (R ^ 2 - a.natAbs ^ 2) : ℝ) := by
      have hlt : R ^ 2 - a.natAbs ^ 2 < (Nat.sqrt (R ^ 2 - a.natAbs ^ 2) + 1) ^ 2 := by
        calc R ^ 2 - a.natAbs ^ 2
            < (Nat.sqrt (R ^ 2 - a.natAbs ^ 2)).succ * (Nat.sqrt (R ^ 2 - a.natAbs ^ 2)).succ :=
              Nat.lt_succ_sqrt (R ^ 2 - a.natAbs ^ 2)
          _ = (Nat.sqrt (R ^ 2 - a.natAbs ^ 2) + 1) ^ 2 := by rw [Nat.succ_eq_add_one]; ring
      have hlt_r : (R : ℝ) ^ 2 - (a : ℝ) ^ 2 ≤ ((Nat.sqrt (R ^ 2 - a.natAbs ^ 2) : ℝ) + 1) ^ 2 := by
        rw [← hsub_cast]; exact_mod_cast hlt.le
      have hsq : Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2) ≤ (Nat.sqrt (R ^ 2 - a.natAbs ^ 2) : ℝ) + 1 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, hlt_r⟩
      linarith
    have hhi : (Nat.sqrt (R ^ 2 - a.natAbs ^ 2) : ℝ) ≤ Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
      have hle : (Nat.sqrt (R ^ 2 - a.natAbs ^ 2)) ^ 2 ≤ R ^ 2 - a.natAbs ^ 2 := by
        rw [sq]; exact Nat.sqrt_le (R ^ 2 - a.natAbs ^ 2)
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by rw [← hsub_cast]; exact Nat.cast_nonneg _), ← hsub_cast]
      exact_mod_cast hle
    constructor <;> linarith
  have hIcc_card_nat : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
    rw [Int.card_Icc]; omega
  have hIcc_card : ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) = 2 * (R : ℝ) + 1 := by
    rw [hIcc_card_nat]; push_cast; ring
  have hsum_lo : 2 * (∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2)) -
      (2 * (R : ℝ) + 1) ≤ ((disk R).card : ℝ) := by
    rw [hcast]
    have h1 := Finset.sum_le_sum fun a ha => (hsqrt_cmp a ha).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hIcc_card] at h1
    exact h1
  have hsum_hi : ((disk R).card : ℝ) ≤
      2 * (∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2)) +
        (2 * (R : ℝ) + 1) := by
    rw [hcast]
    have h1 := Finset.sum_le_sum fun a ha => (hsqrt_cmp a ha).2
    have hrhs : ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (2 * Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2) + 1) =
        2 * (∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), Real.sqrt ((R : ℝ) ^ 2 - (a : ℝ) ^ 2)) +
          (2 * (R : ℝ) + 1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hIcc_card]
    linarith
  obtain ⟨hI_lo, hI_hi⟩ := sum_sqrt_Icc_bounds R
  have hR_r : (1000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  constructor
  · nlinarith
  · nlinarith

end GaussCircle

section HermiteCore

private theorem exists_eq_prod_mul : ∀ (s : Multiset ℂ) {F : ℂ → ℂ}, Differentiable ℂ F →
    (∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt F c) →
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (s.map fun b => z - b).prod * G z := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro F hF _
    exact ⟨F, hF, fun z => by simp⟩
  | cons b s ih =>
    intro F hF h
    have hFb : F b = 0 := by
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      intro h0
      have := h b
      rw [h0, Multiset.count_cons_self] at this
      simp at this
    have hG₁ : Differentiable ℂ (dslope F b) := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ b))).mpr
        hF.differentiableOn
    have heq : ∀ z, F z = (z - b) * dslope F b z := fun z => by
      have := sub_smul_dslope F b z
      rw [hFb, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hfun : F = (· - b) * dslope F b := funext heq
    have hord : ∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt (dslope F b) c := by
      intro c
      have hmul : analyticOrderAt F c
          = analyticOrderAt (· - b) c + analyticOrderAt (dslope F b) c := by
        conv_lhs => rw [hfun]
        exact analyticOrderAt_mul (by fun_prop) (hG₁.analyticAt c)
      have hc := h c
      rw [hmul] at hc
      by_cases hcb : c = b
      · subst hcb
        rw [Multiset.count_cons_self, analyticOrderAt_id_sub_const_self] at hc
        push_cast at hc
        rw [add_comm] at hc
        exact (ENat.add_le_add_iff_left ENat.one_ne_top).mp hc
      · rw [Multiset.count_cons_of_ne hcb, analyticOrderAt_id_sub_const_of_ne hcb, zero_add]
          at hc
        exact hc
    obtain ⟨G, hG, hGeq⟩ := ih hG₁ hord
    refine ⟨G, hG, fun z => ?_⟩
    rw [heq z, hGeq z, Multiset.map_cons, Multiset.prod_cons]
    ring

private noncomputable def taylorAt (g : ℂ → ℂ) (a : ℂ) (T : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range T, (z - a) ^ i / i.factorial * iteratedDeriv i g a

private theorem differentiable_taylorAt (g : ℂ → ℂ) (a : ℂ) (T : ℕ) :
    Differentiable ℂ (taylorAt g a T) := by
  unfold taylorAt; fun_prop

private theorem exists_taylor_remainder {g : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a) (T : ℕ) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F a ∧ ∀ z, g z = taylorAt g a T z + (z - a) ^ T * F z := by
  have hg₀ : AnalyticAt ℂ (fun w => g (a + w)) 0 :=
    AnalyticAt.comp_of_eq hg (by fun_prop : AnalyticAt ℂ (fun w : ℂ => a + w) 0) (by simp)
  obtain ⟨F₀, hF₀, hF⟩ := hg₀.exists_eq_sum_add_pow_mul T
  refine ⟨fun z => F₀ (z - a),
    AnalyticAt.comp_of_eq hF₀ (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z - a) a) (by simp),
    fun z => ?_⟩
  have := hF (z - a)
  rw [show a + (z - a) = z by ring] at this
  rw [this]
  unfold taylorAt
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, iteratedDeriv_comp_const_add]
  simp

private def VanishTo (T : ℕ) (a : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ ∀ᶠ z in 𝓝 a, f z = (z - a) ^ T * g z

private theorem VanishTo.add {T : ℕ} {a : ℂ} {f₁ f₂ : ℂ → ℂ} (h₁ : VanishTo T a f₁)
    (h₂ : VanishTo T a f₂) : VanishTo T a fun z => f₁ z + f₂ z := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨fun z => g₁ z + g₂ z, hg₁.add hg₂, ?_⟩
  filter_upwards [e₁, e₂] with z h1 h2
  rw [h1, h2]; ring

private theorem VanishTo.sub {T : ℕ} {a : ℂ} {f₁ f₂ : ℂ → ℂ} (h₁ : VanishTo T a f₁)
    (h₂ : VanishTo T a f₂) : VanishTo T a fun z => f₁ z - f₂ z := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨fun z => g₁ z - g₂ z, hg₁.sub hg₂, ?_⟩
  filter_upwards [e₁, e₂] with z h1 h2
  rw [h1, h2]; ring

private theorem VanishTo.sum {T : ℕ} {a : ℂ} {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, VanishTo T a (f i)) : VanishTo T a fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, analyticAt_const, Filter.Eventually.of_forall fun z => by simp⟩
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using this

private theorem VanishTo.le_order {T : ℕ} {a : ℂ} {f : ℂ → ℂ} (h : VanishTo T a f)
    (hf : AnalyticAt ℂ f a) : (T : ℕ∞) ≤ analyticOrderAt f a := by
  obtain ⟨g, hg, e⟩ := h
  exact (natCast_le_analyticOrderAt hf).mpr ⟨g, hg, by simpa only [smul_eq_mul] using e⟩

variable {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℂ) (T : ℕ)

private noncomputable def hermQ (x : ι) (z : ℂ) : ℂ := ∏ x' ∈ I.erase x, (z - a x') ^ T

private theorem differentiable_hermQ (x : ι) : Differentiable ℂ (hermQ I a T x) := by
  unfold hermQ; fun_prop

private noncomputable def hermV (φ : ℂ → ℂ) (x : ι) : ℂ → ℂ :=
  taylorAt (fun z => taylorAt φ (a x) T z / hermQ I a T x z) (a x) T

private noncomputable def hermH (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ x ∈ I, hermQ I a T x z * hermV I a T φ x z

private theorem differentiable_hermH (φ : ℂ → ℂ) : Differentiable ℂ (hermH I a T φ) := by
  unfold hermH
  have h1 : ∀ x, Differentiable ℂ (hermV I a T φ x) := fun x => differentiable_taylorAt _ _ _
  have h2 : ∀ x, Differentiable ℂ (hermQ I a T x) := differentiable_hermQ I a T
  fun_prop

private theorem vanishTo_sub_hermH {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {x : ι} (hx : x ∈ I)
    (hQ : hermQ I a T x (a x) ≠ 0) :
    VanishTo T (a x) fun z => φ z - hermH I a T φ z := by
  obtain ⟨F₁, hF₁, e₁⟩ := exists_taylor_remainder (hφ.analyticAt (a x)) T
  have h1 : VanishTo T (a x) fun z => φ z - taylorAt φ (a x) T z :=
    ⟨F₁, hF₁, Filter.Eventually.of_forall fun z => by dsimp only; rw [e₁ z]; ring⟩
  have hψ : AnalyticAt ℂ (fun z => taylorAt φ (a x) T z / hermQ I a T x z) (a x) :=
    ((differentiable_taylorAt φ (a x) T).analyticAt _).div
      ((differentiable_hermQ I a T x).analyticAt _) hQ
  obtain ⟨F₂, hF₂, e₂⟩ := exists_taylor_remainder hψ T
  have h2 : VanishTo T (a x) fun z =>
      taylorAt φ (a x) T z - hermQ I a T x z * hermV I a T φ x z := by
    refine ⟨fun z => hermQ I a T x z * F₂ z,
      ((differentiable_hermQ I a T x).analyticAt _).mul hF₂, ?_⟩
    have hne : ∀ᶠ z in 𝓝 (a x), hermQ I a T x z ≠ 0 :=
      (differentiable_hermQ I a T x).continuous.continuousAt.eventually_ne hQ
    filter_upwards [hne] with z hz
    have e := e₂ z
    have hτ : taylorAt φ (a x) T z
        = hermQ I a T x z * (taylorAt φ (a x) T z / hermQ I a T x z) := by
      rw [mul_div_cancel₀ _ hz]
    rw [hτ, e]; unfold hermV; ring
  have h3 : VanishTo T (a x) fun z =>
      ∑ x' ∈ I.erase x, hermQ I a T x' z * hermV I a T φ x' z := by
    refine VanishTo.sum _ fun x' hx' => ?_
    have hmem : x ∈ I.erase x' :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hx').symm, hx⟩
    refine ⟨fun z => (∏ x'' ∈ (I.erase x').erase x, (z - a x'') ^ T) * hermV I a T φ x' z,
      ?_, Filter.Eventually.of_forall fun z => ?_⟩
    · have hd : Differentiable ℂ fun z : ℂ =>
          (∏ x'' ∈ (I.erase x').erase x, (z - a x'') ^ T) * hermV I a T φ x' z := by
        have h1 : Differentiable ℂ (hermV I a T φ x') := differentiable_taylorAt _ _ _
        fun_prop
      exact hd.analyticAt _
    · unfold hermQ
      dsimp only
      rw [← Finset.mul_prod_erase (I.erase x') (fun x'' => (z - a x'') ^ T) hmem]
      ring
  have := (h1.add h2).sub h3
  refine (show (fun z => φ z - hermH I a T φ z) = _ from ?_) ▸ this
  funext z
  unfold hermH
  rw [← Finset.add_sum_erase I _ hx]
  ring

variable {I a T}

private theorem norm_taylorAt_le {φ : ℂ → ℂ} {c : ℂ} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ i < T, ‖iteratedDeriv i φ c‖ ≤ δ) {ξ : ℂ} (hξ : ‖ξ - c‖ ≤ ρ) :
    ‖taylorAt φ c T ξ‖ ≤ δ * Real.exp ρ := by
  unfold taylorAt
  calc ‖∑ i ∈ Finset.range T, (ξ - c) ^ i / i.factorial * iteratedDeriv i φ c‖
      ≤ ∑ i ∈ Finset.range T, ρ ^ i / i.factorial * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        exact mul_le_mul (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hξ i) (Nat.cast_nonneg _))
          (hδ i (Finset.mem_range.mp hi)) (norm_nonneg _) (by positivity)
    _ = δ * ∑ i ∈ Finset.range T, ρ ^ i / i.factorial := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ δ * Real.exp ρ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hρ T) hδ0

private theorem norm_hermH_le {φ : ℂ → ℂ} {ρ D δ L : ℝ} (hρ : 0 < ρ) (hD0 : 0 < D)
    (hD : ∀ x ∈ I, ∀ ξ ∈ closedBall (a x) ρ, D ≤ ‖hermQ I a T x ξ‖) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ I, ∀ i < T, ‖iteratedDeriv i φ (a x)‖ ≤ δ) (hL : ρ ≤ L) {w : ℂ}
    (hw : ∀ x ∈ I, ‖w - a x‖ ≤ L) :
    ‖hermH I a T φ w‖ ≤ I.card
      * (L ^ (T * (I.card - 1)) * (T * (δ * Real.exp ρ / D) * (L / ρ) ^ T)) := by
  have hL0 : 0 ≤ L := hρ.le.trans hL
  have hB : 1 ≤ L / ρ := (one_le_div hρ).mpr hL
  set C : ℝ := δ * Real.exp ρ / D with hC
  have hC0 : 0 ≤ C := by positivity
  unfold hermH
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [norm_mul]
  have hQw : ‖hermQ I a T x w‖ ≤ L ^ (T * (I.card - 1)) := by
    unfold hermQ
    have hpow : L ^ (T * (I.card - 1)) = ∏ _x' ∈ I.erase x, L ^ T := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hx, ← pow_mul]
    rw [norm_prod, hpow]
    refine Finset.prod_le_prod (fun x' _ => norm_nonneg ((w - a x') ^ T)) fun x' hx' => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw x' (Finset.mem_of_mem_erase hx')) T
  set ψ : ℂ → ℂ := fun z => taylorAt φ (a x) T z / hermQ I a T x z with hψ
  have hQne : ∀ ξ ∈ closedBall (a x) ρ, hermQ I a T x ξ ≠ 0 := fun ξ hξ h0 => by
    have := hD x hx ξ hξ
    rw [h0, norm_zero] at this
    linarith
  have hdiff : DifferentiableOn ℂ ψ (closedBall (a x) ρ) := fun ξ hξ =>
    (((differentiable_taylorAt φ (a x) T).differentiableAt).div
      ((differentiable_hermQ I a T x).differentiableAt) (hQne ξ hξ)).differentiableWithinAt
  have hsphere : ∀ ξ ∈ sphere (a x) ρ, ‖ψ ξ‖ ≤ C := by
    intro ξ hξ
    have hξ' : ξ ∈ closedBall (a x) ρ := sphere_subset_closedBall hξ
    rw [hψ, norm_div]
    exact div_le_div₀ (by positivity)
      (norm_taylorAt_le hρ.le hδ0 (hδ x hx) (by simpa [dist_eq_norm] using hξ')) hD0
      (hD x hx ξ hξ')
  have hcauchy : ∀ j, ‖iteratedDeriv j ψ (a x)‖ ≤ j.factorial * C / ρ ^ j := fun j =>
    norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ
      (hdiff.diffContOnCl_ball subset_rfl) hsphere
  have hVw : ‖hermV I a T φ x w‖ ≤ T * C * (L / ρ) ^ T := by
    unfold hermV taylorAt
    calc ‖∑ j ∈ Finset.range T, (w - a x) ^ j / j.factorial * iteratedDeriv j ψ (a x)‖
        ≤ ∑ _j ∈ Finset.range T, C * (L / ρ) ^ T := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
          have hj' := Finset.mem_range.mp hj
          have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
          have h1 : ‖w - a x‖ ^ j / j.factorial * ‖iteratedDeriv j ψ (a x)‖
              ≤ ‖w - a x‖ ^ j / j.factorial * (j.factorial * C / ρ ^ j) :=
            mul_le_mul_of_nonneg_left (hcauchy j) (by positivity)
          have h2 : ‖w - a x‖ ^ j / j.factorial * (j.factorial * C / ρ ^ j)
              = C * (‖w - a x‖ / ρ) ^ j := by
            rw [div_pow]; field_simp
          have h3 : (‖w - a x‖ / ρ) ^ j ≤ (L / ρ) ^ T :=
            (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (hw x hx) hρ.le) j).trans
              (pow_le_pow_right₀ hB hj'.le)
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h3 hC0)
      _ = T * C * (L / ρ) ^ T := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  exact mul_le_mul hQw hVw (norm_nonneg _) (by positivity)

end HermiteCore

section DiskSymmetryAndProduct

private lemma pow_le_exp_mul_factorial (n : ℕ) : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) := by
  have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rwa [div_le_iff₀ hfac] at h1

private lemma prod_norm_gaussPt_sub_ge (R₀ : ℕ) (hR₀ : 1000 ≤ R₀) (p : ℤ × ℤ) (hp : p ∈ disk R₀) :
    ((R₀ : ℝ) / 3) ^ ((disk R₀).card - 1) ≤
      ∏ q ∈ (disk R₀).erase p, ‖gaussPt p - gaussPt q‖ := by
  set S : Finset (ℤ × ℤ) := (disk R₀).erase p
  set m : ℕ := S.card
  have hm_eq : m = (disk R₀).card - 1 := Finset.card_erase_of_mem hp
  -- Sort S by squared Euclidean distance to p using mergeSort
  let dist2 : ℤ × ℤ → ℕ := fun q => (p.1 - q.1).natAbs ^ 2 + (p.2 - q.2).natAbs ^ 2
  let le_d : ℤ × ℤ → ℤ × ℤ → Bool := fun x y => decide (dist2 x ≤ dist2 y)
  let L : List (ℤ × ℤ) := S.toList.mergeSort le_d
  have hL_perm : L.Perm S.toList := List.mergeSort_perm S.toList le_d
  have hL_len : L.length = m := by
    rw [hL_perm.length_eq, Finset.length_toList]
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr S.nodup_toList
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => by
    rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_sorted : L.Pairwise (fun x y => dist2 x ≤ dist2 y) := by
    have hp := List.pairwise_mergeSort (le := le_d)
      (trans := fun a b c hab hbc => by
        simp only [le_d, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (total := fun a b => by
        simp only [le_d, Bool.or_eq_true, decide_eq_true_eq]; exact le_total (dist2 a) (dist2 b))
      S.toList
    exact hp.imp fun h => by simpa [le_d] using h
  have hprod_eq : ∏ q ∈ S, ‖gaussPt p - gaussPt q‖ =
      ∏ j : Fin m, ‖gaussPt p - gaussPt (L.get ⟨j.1, hL_len.symm ▸ j.isLt⟩)‖ := by
    symm
    refine Finset.prod_bij (fun (j : Fin m) _ => L.get ⟨j.1, hL_len.symm ▸ j.isLt⟩) ?_ ?_ ?_ ?_
    · intro j _; exact (hL_mem _).mp (List.get_mem L _)
    · intro j₁ _ j₂ _ heq
      have hidx := (List.Nodup.get_inj_iff hL_nodup).mp heq
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    · intro q hq
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp ((hL_mem q).mpr hq)
      exact ⟨⟨idx.1, hL_len ▸ idx.isLt⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  -- Bound each sorted element j from below: j + 1 <= 9 * dist2 (L[j])
  have hj_bound : ∀ j : Fin m, ((j.1 + 1 : ℕ) : ℝ) ≤
      9 * ‖gaussPt p - gaussPt (L.get ⟨j.1, hL_len.symm ▸ j.isLt⟩)‖ ^ 2 := by
    intro j
    let qj := L.get ⟨j.1, hL_len.symm ▸ j.isLt⟩
    have hqj_mem : qj ∈ S := (hL_mem qj).mp (List.get_mem L _)
    have hqj_ne : p ≠ qj := (Finset.ne_of_mem_erase hqj_mem).symm
    have hdist_ge1 : 1 ≤ ‖gaussPt p - gaussPt qj‖ := one_le_norm_gaussPt_sub hqj_ne
    have hdist2_eq : (dist2 qj : ℝ) = ‖gaussPt p - gaussPt qj‖ ^ 2 := by
      have hsub : gaussPt p - gaussPt qj = gaussPt (p.1 - qj.1, p.2 - qj.2) := by
        simp [gaussPt]; ring
      rw [hsub, norm_gaussPt_sq]
      dsimp [dist2]
      push_cast
      have h1 : ((p.1 - qj.1).natAbs : ℝ) ^ 2 = ((p.1 - qj.1 : ℤ) : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
      have h2 : ((p.2 - qj.2).natAbs : ℝ) ^ 2 = ((p.2 - qj.2 : ℤ) : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
      rw [h1, h2]
      push_cast
      ring
    set k : ℕ := Nat.sqrt (dist2 qj)
    have hk_le : (k : ℝ) ≤ ‖gaussPt p - gaussPt qj‖ := by
      have h1 : k ^ 2 ≤ dist2 qj := by rw [sq]; exact Nat.sqrt_le (dist2 qj)
      have h2 : (k : ℝ) ^ 2 ≤ ‖gaussPt p - gaussPt qj‖ ^ 2 := by
        rw [← hdist2_eq]
        exact_mod_cast h1
      nlinarith [Nat.cast_nonneg (α := ℝ) k, norm_nonneg (gaussPt p - gaussPt qj)]
    -- Every i <= j has L[i] in the box (p.1 - k .. p.1 + k) × (p.2 - k .. p.2 + k)
    let box : Finset (ℤ × ℤ) :=
      Finset.Icc (p.1 - (k : ℤ)) (p.1 + (k : ℤ)) ×ˢ Finset.Icc (p.2 - (k : ℤ)) (p.2 + (k : ℤ))
    let f_inj : Fin (j.1 + 1) → ℤ × ℤ := fun i => L.get ⟨i.1, by omega⟩
    have hf_inj : Function.Injective f_inj := by
      intro i₁ i₂ heq
      have hidx := (List.Nodup.get_inj_iff hL_nodup).mp heq
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    have hf_mem : ∀ i : Fin (j.1 + 1), f_inj i ∈ box := by
      intro i
      have hle_d : dist2 (f_inj i) ≤ dist2 qj := by
        by_cases heq : i.1 = j.1
        · have : f_inj i = qj := congrArg L.get (Fin.ext heq)
          rw [this]
        · have hlt : i.1 < j.1 := by omega
          exact List.pairwise_iff_get.mp hL_sorted ⟨i.1, by omega⟩ ⟨j.1, hL_len.symm ▸ j.isLt⟩ hlt
      have h1 : (p.1 - (f_inj i).1).natAbs ≤ k := by
        apply Nat.le_sqrt.mpr
        have : (p.1 - (f_inj i).1).natAbs ^ 2 ≤ dist2 qj := le_trans (Nat.le_add_right _ _) hle_d
        simpa [sq] using this
      have h2 : (p.2 - (f_inj i).2).natAbs ≤ k := by
        apply Nat.le_sqrt.mpr
        have : (p.2 - (f_inj i).2).natAbs ^ 2 ≤ dist2 qj := le_trans (Nat.le_add_left _ _) hle_d
        simpa [sq] using this
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      constructor <;> omega
    have hcard_le : j.1 + 1 ≤ box.card := by
      have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (j.1 + 1)))) f_inj
        (fun i _ => hf_mem i) (fun a _ b _ h => hf_inj h)
      simpa using h1
    have hbox_card : box.card = (2 * k + 1) ^ 2 := by
      dsimp [box]
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      rw [show (p.1 + (k : ℤ) + 1 - (p.1 - (k : ℤ))).toNat = 2 * k + 1 by omega,
        show (p.2 + (k : ℤ) + 1 - (p.2 - (k : ℤ))).toNat = 2 * k + 1 by omega, sq]
    rw [hbox_card] at hcard_le
    have hle_r : ((j.1 + 1 : ℕ) : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by exact_mod_cast hcard_le
    have h2k1 : 2 * (k : ℝ) + 1 ≤ 3 * ‖gaussPt p - gaussPt qj‖ := by linarith
    have hsq : (2 * (k : ℝ) + 1) ^ 2 ≤ (3 * ‖gaussPt p - gaussPt qj‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2k1 2
    nlinarith
  -- Multiply squares over j : Fin m
  have hprod_sq : (m.factorial : ℝ) ≤ 9 ^ m * (∏ q ∈ S, ‖gaussPt p - gaussPt q‖) ^ 2 := by
    have h9 : (9 : ℝ) ^ m = ∏ _j : Fin m, (9 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq, ← Finset.prod_pow, h9, ← Finset.prod_mul_distrib]
    have hfac : (m.factorial : ℝ) = ∏ j : Fin m, ((j.1 + 1 : ℕ) : ℝ) := by
      have hnat : ∀ n : ℕ, n.factorial = ∏ j : Fin n, (j.1 + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Nat.factorial_succ, Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [← ih, mul_comm]
      exact_mod_cast hnat m
    rw [hfac]
    exact Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) (fun j _ => hj_bound j)
  -- Use Stirling bound m^m <= exp(m) * m! and m >= 3 * R₀^2 >= exp(1) * R₀^2!
  have hm_ge : Real.exp 1 * (R₀ : ℝ) ^ 2 ≤ (m : ℝ) := by
    have hcard_lo := (disk_card_bounds R₀ hR₀).1
    have hR_r : (1000 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
    have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hm_r : (m : ℝ) = ((disk R₀).card : ℝ) - 1 := by
      rw [hm_eq, Nat.cast_sub (Finset.card_pos.mpr ⟨p, hp⟩)]; simp
    nlinarith
  have hpow_fac : (R₀ : ℝ) ^ (2 * m) ≤ (m.factorial : ℝ) := by
    have h1 := pow_le_exp_mul_factorial m
    have h2 : (Real.exp 1 * (R₀ : ℝ) ^ 2) ^ m ≤ (m : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) hm_ge m
    rw [mul_pow, ← Real.exp_nat_mul, mul_one, ← pow_mul] at h2
    have h3 : Real.exp (m : ℝ) * (R₀ : ℝ) ^ (2 * m) ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) :=
      h2.trans h1
    exact le_of_mul_le_mul_left h3 (Real.exp_pos _)
  have hfinal_sq : ((R₀ : ℝ) / 3) ^ (2 * m) ≤ (∏ q ∈ S, ‖gaussPt p - gaussPt q‖) ^ 2 := by
    have h9 : (9 : ℝ) ^ m = (3 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (2 * m))]
    rw [h9] at hprod_sq
    linarith [hpow_fac, hprod_sq]
  have hprod_nn : 0 ≤ ∏ q ∈ S, ‖gaussPt p - gaussPt q‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [← hm_eq]
  have hpow_eq : ((R₀ : ℝ) / 3) ^ (2 * m) = (((R₀ : ℝ) / 3) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [hpow_eq] at hfinal_sq
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (R₀ : ℝ) / 3) m]

/-- 4-fold symmetric maximum modulus bound on `disk R₀` with multiplicity `T`. -/
private theorem norm_le_of_disk_zeros {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {R₀ T : ℕ} (hR₀ : 1000 ≤ R₀)
    (hord : ∀ p ∈ disk R₀, (T : ℕ∞) ≤ analyticOrderAt F (gaussPt p))
    {Rcirc M : ℝ} (hRcirc : (R₀ : ℝ) < Rcirc)
    (hM : ∀ w ∈ sphere (0 : ℂ) Rcirc, ‖F w‖ ≤ M)
    {z : ℂ} {Rz : ℝ} (hRz : 0 ≤ Rz) (hz_le : ‖z‖ ≤ Rz) (hRz_le : Rz ≤ Rcirc) :
    ‖F z‖ ≤
      ((Rz ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
        (((disk R₀).card * T : ℝ) / 4) * M := by
  -- Build the multiset s = T copies of each gaussPt p for p in disk R₀
  let s : Multiset ℂ := ((disk R₀).val.map gaussPt).bind (fun b => Multiset.replicate T b)
  have hs_ord : ∀ c : ℂ, (s.count c : ℕ∞) ≤ analyticOrderAt F c := by
    intro c
    by_cases hc : ∃ p ∈ disk R₀, gaussPt p = c
    · obtain ⟨p, hp, rfl⟩ := hc
      have hcnt : s.count (gaussPt p) = T := by
        dsimp [s]
        rw [Multiset.count_bind]
        have hnodup : ((disk R₀).val.map gaussPt).Nodup :=
          (disk R₀).nodup.map gaussPt_injective
        have hmem : gaussPt p ∈ (disk R₀).val.map gaussPt :=
          Multiset.mem_map.mpr ⟨p, hp, rfl⟩
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
        rw [ht] at hnodup ⊢
        have hnot : gaussPt p ∉ t := (Multiset.nodup_cons.mp hnodup).1
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.count_replicate_self]
        have hrest : (t.map fun b => Multiset.count (gaussPt p) (Multiset.replicate T b)).sum = 0 := by
          refine Multiset.sum_eq_zero fun x hx => ?_
          rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
          have hne : b ≠ gaussPt p := fun h => hnot (h ▸ hb)
          rw [Multiset.count_replicate, if_neg hne]
        rw [hrest, add_zero]
      rw [hcnt]
      exact hord p hp
    · push_neg at hc
      have hcnt : s.count c = 0 := by
        dsimp [s]
        rw [Multiset.count_bind]
        refine Multiset.sum_eq_zero fun x hx => ?_
        rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
        rcases Multiset.mem_map.mp hb with ⟨p, hp, rfl⟩
        rw [Multiset.count_replicate, if_neg (hc p hp)]
      rw [hcnt]; simp
  obtain ⟨G, hG, hGeq⟩ := exists_eq_prod_mul s hF hs_ord
  have hprod_s : ∀ w : ℂ, (s.map fun b => w - b).prod = (∏ p ∈ disk R₀, (w - gaussPt p)) ^ T := by
    intro w
    dsimp [s]
    rw [Multiset.map_bind, Multiset.prod_bind]
    have h1 : ∀ b : ℂ, ((Multiset.replicate T b).map fun b' => w - b').prod = (w - b) ^ T := by
      intro b; rw [Multiset.map_replicate, Multiset.prod_replicate]
    simp_rw [h1]
    rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    simp only [Function.comp_apply, Finset.prod_pow]
  -- 4-fold partition of disk R₀: (0,0) plus 4 rotated copies of Q₁ = {p ∈ disk R₀ | 0 < p.1 ∧ 0 ≤ p.2}
  let Q₁ : Finset (ℤ × ℤ) := (disk R₀).filter (fun p => 0 < p.1 ∧ 0 ≤ p.2)
  let r1 : ℤ × ℤ → ℤ × ℤ := fun p => (-p.2, p.1)
  let r2 : ℤ × ℤ → ℤ × ℤ := fun p => (-p.1, -p.2)
  let r3 : ℤ × ℤ → ℤ × ℤ := fun p => (p.2, -p.1)
  have hmem_disk : ∀ a b : ℤ, (a, b) ∈ disk R₀ ↔ a ^ 2 + b ^ 2 ≤ (R₀ : ℤ) ^ 2 := by
    intro a b
    simp only [disk, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · exact fun h => h.2
    · intro hsq
      have hR : (0 : ℤ) ≤ (R₀ : ℤ) := Nat.cast_nonneg R₀
      have ha2 : a ^ 2 ≤ (R₀ : ℤ) ^ 2 := by nlinarith only [hsq, sq_nonneg b]
      have hb2 : b ^ 2 ≤ (R₀ : ℤ) ^ 2 := by nlinarith only [hsq, sq_nonneg a]
      exact ⟨⟨⟨by nlinarith only [ha2, hR], by nlinarith only [ha2, hR]⟩,
        ⟨by nlinarith only [hb2, hR], by nlinarith only [hb2, hR]⟩⟩, hsq⟩
  have hdisk_eq : disk R₀ =
      insert (0, 0) (Q₁ ∪ Q₁.image r1 ∪ Q₁.image r2 ∪ Q₁.image r3) := by
    ext ⟨a, b⟩
    simp only [Q₁, r1, r2, r3, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, hmem_disk]
    constructor
    · intro hsq
      by_cases h0 : a = 0 ∧ b = 0
      · left; exact Prod.ext h0.1 h0.2
      · right
        by_cases h1 : 0 < a ∧ 0 ≤ b
        · left; left; left; exact ⟨hsq, h1⟩
        · by_cases h2 : a ≤ 0 ∧ 0 < b
          · left; left; right
            refine ⟨(b, -a), ⟨by nlinarith only [hsq], by omega, by omega⟩, by ext <;> simp⟩
          · by_cases h3 : a < 0 ∧ b ≤ 0
            · left; right
              refine ⟨(-a, -b), ⟨by nlinarith only [hsq], by omega, by omega⟩, by ext <;> simp⟩
            · right
              refine ⟨(-b, a), ⟨by nlinarith only [hsq], by omega, by omega⟩, by ext <;> simp⟩
    · rintro (heq | ((⟨hsq, _⟩ | ⟨⟨u, v⟩, ⟨hsq, _⟩, heq⟩) | ⟨⟨u, v⟩, ⟨hsq, _⟩, heq⟩) | ⟨⟨u, v⟩, ⟨hsq, _⟩, heq⟩)
      · cases heq; positivity
      · exact hsq
      · cases heq; nlinarith only [hsq]
      · cases heq; nlinarith only [hsq]
      · cases heq; nlinarith only [hsq]
  have h0_not : (0, 0) ∉ Q₁ ∪ Q₁.image r1 ∪ Q₁.image r2 ∪ Q₁.image r3 := by
    simp only [Q₁, r1, r2, r3, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      not_or, not_exists, not_and]
    refine ⟨⟨⟨fun _ h => by omega, fun x _ h => ?_⟩, fun x _ h => ?_⟩, fun x _ h => ?_⟩
    · have := Prod.mk.inj h; omega
    · have := Prod.mk.inj h; omega
    · have := Prod.mk.inj h; omega
  have hd1 : Disjoint Q₁ (Q₁.image r1) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
    have := (Finset.mem_filter.mp hx1).2; have := (Finset.mem_filter.mp hy).2; dsimp [r1] at *; omega
  have hd2 : Disjoint (Q₁ ∪ Q₁.image r1) (Q₁.image r2) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
    have := (Finset.mem_filter.mp hy).2
    rcases Finset.mem_union.mp hx1 with h | h
    · have := (Finset.mem_filter.mp h).2; dsimp [r2] at *; omega
    · rcases Finset.mem_image.mp h with ⟨z, hz, heq⟩
      have := (Finset.mem_filter.mp hz).2; have := Prod.mk.inj heq; dsimp [r1, r2] at *; omega
  have hd3 : Disjoint (Q₁ ∪ Q₁.image r1 ∪ Q₁.image r2) (Q₁.image r3) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
    have := (Finset.mem_filter.mp hy).2
    rcases Finset.mem_union.mp hx1 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; dsimp [r3] at *; omega
      · rcases Finset.mem_image.mp h2 with ⟨z, hz, heq⟩
        have := (Finset.mem_filter.mp hz).2; have := Prod.mk.inj heq; dsimp [r1, r3] at *; omega
    · rcases Finset.mem_image.mp h3 with ⟨z, hz, heq⟩
      have := (Finset.mem_filter.mp hz).2; have := Prod.mk.inj heq; dsimp [r2, r3] at *; omega
  have hQ₁_part : ∀ w : ℂ,
      ∏ p ∈ disk R₀, (w - gaussPt p) = w * ∏ p ∈ Q₁, (w ^ 4 - gaussPt p ^ 4) := by
    intro w
    rw [hdisk_eq, Finset.prod_insert h0_not, Finset.prod_union hd3, Finset.prod_union hd2,
      Finset.prod_union hd1]
    rw [Finset.prod_image (fun x _ y _ h => by have := Prod.mk.inj h; exact Prod.ext (by omega) (by omega)),
      Finset.prod_image (fun x _ y _ h => by have := Prod.mk.inj h; exact Prod.ext (by omega) (by omega)),
      Finset.prod_image (fun x _ y _ h => by have := Prod.mk.inj h; exact Prod.ext (by omega) (by omega))]
    have h0_pt : gaussPt (0, 0) = 0 := by simp [gaussPt]
    rw [h0_pt, sub_zero, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    have hr1 : gaussPt (r1 p) = Complex.I * gaussPt p := by
      simp [gaussPt, r1]; ring_nf; rw [Complex.I_sq]; ring
    have hr2 : gaussPt (r2 p) = -gaussPt p := by simp [gaussPt, r2]; ring
    have hr3 : gaussPt (r3 p) = -Complex.I * gaussPt p := by
      simp [gaussPt, r3]; ring_nf; rw [Complex.I_sq]; ring
    rw [hr1, hr2, hr3]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hQ₁_card : 1 + 4 * Q₁.card = (disk R₀).card := by
    rw [hdisk_eq, Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun x y h => by have := Prod.mk.inj h; exact Prod.ext (by omega) (by omega)),
      Finset.card_image_of_injective _ (fun x y h => by have := Prod.mk.inj h; exact Prod.ext (by omega) (by omega)),
      Finset.card_image_of_injective _ (fun x y h => by have := Prod.mk.inj h; exact Prod.ext (by omega) (by omega))]
    omega
  have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast (by omega : 0 < R₀)
  have hRcirc_pos : 0 < Rcirc := hR₀_pos.trans hRcirc
  have hden_pos : 0 < Rcirc ^ 4 - (R₀ : ℝ) ^ 4 := by
    have : (R₀ : ℝ) ^ 4 < Rcirc ^ 4 := pow_lt_pow_left₀ hRcirc hR₀_pos.le (by norm_num)
    linarith
  have hnum_nn : 0 ≤ Rz ^ 4 + (R₀ : ℝ) ^ 4 := by positivity
  -- Lower bound on ‖∏_{p ∈ disk R₀} (w - gaussPt p)‖ for w ∈ sphere 0 Rcirc
  have hlow_sphere : ∀ w ∈ sphere (0 : ℂ) Rcirc,
      (Rcirc ^ 4 - (R₀ : ℝ) ^ 4) ^ (((disk R₀).card : ℝ) / 4) ≤
        ‖∏ p ∈ disk R₀, (w - gaussPt p)‖ := by
    intro w hw
    have hwn : ‖w‖ = Rcirc := by simpa [mem_sphere_zero_iff_norm] using hw
    rw [hQ₁_part w, norm_mul, norm_prod, hwn]
    have h0 : (Rcirc ^ 4 - (R₀ : ℝ) ^ 4) ^ ((1 : ℝ) / 4) ≤ Rcirc := by
      have h1 : Rcirc ^ 4 - (R₀ : ℝ) ^ 4 ≤ Rcirc ^ 4 := by linarith [pow_nonneg hR₀_pos.le 4]
      have h2 := Real.rpow_le_rpow hden_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h3 : (Rcirc ^ 4) ^ ((1 : ℝ) / 4) = Rcirc := by
        rw [← Real.rpow_natCast Rcirc 4, ← Real.rpow_mul hRcirc_pos.le]; norm_num
      linarith
    have hQ : (Rcirc ^ 4 - (R₀ : ℝ) ^ 4) ^ Q₁.card ≤ ∏ p ∈ Q₁, ‖w ^ 4 - gaussPt p ^ 4‖ := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => hden_pos.le) fun p hp => ?_
      have hp_mem : p ∈ disk R₀ := (Finset.mem_filter.mp hp).1
      have hpn : ‖gaussPt p‖ ≤ (R₀ : ℝ) := norm_gaussPt_le_of_mem hp_mem
      have htri : ‖w ^ 4‖ - ‖gaussPt p ^ 4‖ ≤ ‖w ^ 4 - gaussPt p ^ 4‖ := norm_sub_norm_le _ _
      rw [norm_pow, norm_pow, hwn] at htri
      have hp4 : ‖gaussPt p‖ ^ 4 ≤ (R₀ : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hpn 4
      linarith
    have hexp : (((disk R₀).card : ℝ) / 4) = (1 : ℝ) / 4 + (Q₁.card : ℝ) := by
      have : ((disk R₀).card : ℝ) = 1 + 4 * (Q₁.card : ℝ) := by exact_mod_cast hQ₁_card.symm
      linarith
    rw [hexp, Real.rpow_add hden_pos, Real.rpow_natCast]
    exact mul_le_mul h0 hQ (by positivity) hRcirc_pos.le
  -- Upper bound on ‖∏_{p ∈ disk R₀} (z - gaussPt p)‖ for ‖z‖ <= Rz
  have hup_z : ‖∏ p ∈ disk R₀, (z - gaussPt p)‖ ≤
      (Rz ^ 4 + (R₀ : ℝ) ^ 4) ^ (((disk R₀).card : ℝ) / 4) := by
    rw [hQ₁_part z, norm_mul, norm_prod]
    have h0 : ‖z‖ ≤ (Rz ^ 4 + (R₀ : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := by
      have h1 : ‖z‖ ^ 4 ≤ Rz ^ 4 + (R₀ : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg z) hz_le 4
        linarith [pow_nonneg hR₀_pos.le 4]
      have h2 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg z) 4) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h3 : (‖z‖ ^ 4) ^ ((1 : ℝ) / 4) = ‖z‖ := by
        rw [← Real.rpow_natCast ‖z‖ 4, ← Real.rpow_mul (norm_nonneg z)]; norm_num
      linarith
    have hQ : ∏ p ∈ Q₁, ‖z ^ 4 - gaussPt p ^ 4‖ ≤ (Rz ^ 4 + (R₀ : ℝ) ^ 4) ^ Q₁.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => ?_
      have hp_mem : p ∈ disk R₀ := (Finset.mem_filter.mp hp).1
      have hpn : ‖gaussPt p‖ ≤ (R₀ : ℝ) := norm_gaussPt_le_of_mem hp_mem
      have htri : ‖z ^ 4 - gaussPt p ^ 4‖ ≤ ‖z ^ 4‖ + ‖gaussPt p ^ 4‖ := norm_sub_le _ _
      rw [norm_pow, norm_pow] at htri
      have hz4 : ‖z‖ ^ 4 ≤ Rz ^ 4 := pow_le_pow_left₀ (norm_nonneg z) hz_le 4
      have hp4 : ‖gaussPt p‖ ^ 4 ≤ (R₀ : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hpn 4
      linarith
    have hexp : (((disk R₀).card : ℝ) / 4) = (1 : ℝ) / 4 + (Q₁.card : ℝ) := by
      have : ((disk R₀).card : ℝ) = 1 + 4 * (Q₁.card : ℝ) := by exact_mod_cast hQ₁_card.symm
      linarith
    rw [hexp, Real.rpow_add (by positivity : 0 < Rz ^ 4 + (R₀ : ℝ) ^ 4), Real.rpow_natCast]
    exact mul_le_mul h0 hQ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  -- Maximum modulus principle on G over ball 0 Rcirc
  have hM0 : 0 ≤ M := by
    have hw : (Rcirc : ℂ) ∈ sphere (0 : ℂ) Rcirc := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRcirc_pos]
    exact (norm_nonneg _).trans (hM _ hw)
  set D_sph : ℝ := (Rcirc ^ 4 - (R₀ : ℝ) ^ 4) ^ (((disk R₀).card * T : ℝ) / 4)
  have hDsph_pos : 0 < D_sph := Real.rpow_pos_of_pos hden_pos _
  have hGs : ∀ w ∈ sphere (0 : ℂ) Rcirc, ‖G w‖ ≤ M / D_sph := by
    intro w hw
    have hlow := hlow_sphere w hw
    have hlowT : D_sph ≤ ‖(s.map fun b => w - b).prod‖ := by
      rw [hprod_s w, norm_pow]
      have h1 := pow_le_pow_left₀ (by positivity) hlow T
      have h2 : ((Rcirc ^ 4 - (R₀ : ℝ) ^ 4) ^ (((disk R₀).card : ℝ) / 4)) ^ T = D_sph := by
        dsimp [D_sph]
        rw [← Real.rpow_natCast _ T, ← Real.rpow_mul hden_pos.le]
        congr 1; ring
      rwa [h2] at h1
    have hFw := hM w hw
    rw [hGeq w, norm_mul] at hFw
    rw [le_div_iff₀ hDsph_pos]
    calc ‖G w‖ * D_sph ≤ ‖G w‖ * ‖(s.map fun b => w - b).prod‖ :=
          mul_le_mul_of_nonneg_left hlowT (norm_nonneg _)
      _ = ‖(s.map fun b => w - b).prod‖ * ‖G w‖ := mul_comm _ _
      _ ≤ M := hFw
  have hGz : ‖G z‖ ≤ M / D_sph :=
    norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) Rcirc) isBounded_ball
      hG.diffContOnCl (fun w hw => hGs w (frontier_ball_subset_sphere hw))
      (by rw [closure_ball _ hRcirc_pos.ne']; exact mem_closedBall_zero_iff.mpr (hz_le.trans hRz_le))
  rw [hGeq z, norm_mul, hprod_s z, norm_pow]
  have hupT : ‖∏ p ∈ disk R₀, (z - gaussPt p)‖ ^ T ≤
      (Rz ^ 4 + (R₀ : ℝ) ^ 4) ^ (((disk R₀).card * T : ℝ) / 4) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hup_z T
    have h2 : ((Rz ^ 4 + (R₀ : ℝ) ^ 4) ^ (((disk R₀).card : ℝ) / 4)) ^ T =
        (Rz ^ 4 + (R₀ : ℝ) ^ 4) ^ (((disk R₀).card * T : ℝ) / 4) := by
      rw [← Real.rpow_natCast _ T, ← Real.rpow_mul hnum_nn]
      congr 1; ring
    rwa [h2] at h1
  calc ‖∏ p ∈ disk R₀, (z - gaussPt p)‖ ^ T * ‖G z‖
      ≤ (Rz ^ 4 + (R₀ : ℝ) ^ 4) ^ (((disk R₀).card * T : ℝ) / 4) * (M / D_sph) :=
        mul_le_mul hupT hGz (norm_nonneg _) (by positivity)
    _ = ((Rz ^ 4 + (R₀ : ℝ) ^ 4) ^ (((disk R₀).card * T : ℝ) / 4) / D_sph) * M := by ring
    _ = ((Rz ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
          (((disk R₀).card * T : ℝ) / 4) * M := by
        dsimp [D_sph]
        rw [← Real.div_rpow hnum_nn hden_pos.le]

end DiskSymmetryAndProduct

theorem main_H3 :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  refine ⟨fun R hR => disk_card_bounds R hR, ?_⟩
  intro R₀ T lam Rcirc eps Mmax G hR₀ hT hlam1 hlam2 hRcirc heps hMmax hG_diff hG_jets hG_Mmax z hz
  have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast (by omega : 0 < R₀)
  have hR₀_1000 : (1000 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
  have hRz_nn : 0 ≤ lam * (R₀ : ℝ) + 1 := by nlinarith
  have hRz_lt_Rcirc : lam * (R₀ : ℝ) + 1 < Rcirc := by nlinarith
  have hR₀_lt_Rcirc : (R₀ : ℝ) < Rcirc := by nlinarith
  set N : ℕ := (disk R₀).card with hN_def
  have hN_lo : (31 / 10 : ℝ) * (R₀ : ℝ) ^ 2 ≤ (N : ℝ) := (disk_card_bounds R₀ hR₀).1
  have hN_hi : (N : ℝ) ≤ (32 / 10 : ℝ) * (R₀ : ℝ) ^ 2 := (disk_card_bounds R₀ hR₀).2
  have hN_ge1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast this
  -- Hermite interpolant H on disk R₀ with ρ = 1/4, L = Rcirc + R₀, D = (R₀ / 4)^(T * (N - 1))
  let H : ℂ → ℂ := hermH (disk R₀) gaussPt T G
  have hH_diff : Differentiable ℂ H := differentiable_hermH (disk R₀) gaussPt T G
  set L : ℝ := Rcirc + (R₀ : ℝ)
  set D : ℝ := ((R₀ : ℝ) / 4) ^ (T * (N - 1))
  have hD_pos : 0 < D := by positivity
  have hD_bound : ∀ p ∈ disk R₀, ∀ ξ ∈ closedBall (gaussPt p) (1 / 4 : ℝ),
      D ≤ ‖hermQ (disk R₀) gaussPt T p ξ‖ := by
    intro p hp ξ hξ
    have hξ_dist : ‖ξ - gaussPt p‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hξ
    unfold hermQ
    rw [norm_prod]
    have h1 : ∀ q ∈ (disk R₀).erase p,
        ((3 / 4 : ℝ) * ‖gaussPt p - gaussPt q‖) ^ T ≤ ‖(ξ - gaussPt q) ^ T‖ := by
      intro q hq
      have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
      have hge1 : 1 ≤ ‖gaussPt p - gaussPt q‖ := one_le_norm_gaussPt_sub hne
      have htri : ‖gaussPt p - gaussPt q‖ - ‖ξ - gaussPt p‖ ≤ ‖ξ - gaussPt q‖ := by
        have hsub : gaussPt p - gaussPt q = (ξ - gaussPt q) - (ξ - gaussPt p) := by ring
        have := norm_sub_le (ξ - gaussPt q) (ξ - gaussPt p)
        rw [← hsub] at this
        linarith
      have h34 : (3 / 4 : ℝ) * ‖gaussPt p - gaussPt q‖ ≤ ‖ξ - gaussPt q‖ := by linarith
      rw [norm_pow]
      exact pow_le_pow_left₀ (by positivity) h34 T
    have hprod1 : ((3 / 4 : ℝ) ^ (N - 1) * ∏ q ∈ (disk R₀).erase p, ‖gaussPt p - gaussPt q‖) ^ T ≤
        ∏ q ∈ (disk R₀).erase p, ‖(ξ - gaussPt q) ^ T‖ := by
      have hcard_er : ((disk R₀).erase p).card = N - 1 := Finset.card_erase_of_mem hp
      rw [mul_pow, ← Finset.prod_pow, ← hcard_er, ← Finset.prod_const, ← Finset.prod_pow,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => by
        rw [← mul_pow]; exact h1 q hq
    have hprod2 := prod_norm_gaussPt_sub_ge R₀ hR₀ p hp
    have h34_mul : ((R₀ : ℝ) / 4) ^ (N - 1) ≤
        (3 / 4 : ℝ) ^ (N - 1) * ∏ q ∈ (disk R₀).erase p, ‖gaussPt p - gaussPt q‖ := by
      calc ((R₀ : ℝ) / 4) ^ (N - 1)
          = (3 / 4 : ℝ) ^ (N - 1) * ((R₀ : ℝ) / 3) ^ (N - 1) := by rw [← mul_pow]; congr 1; ring
        _ ≤ (3 / 4 : ℝ) ^ (N - 1) * ∏ q ∈ (disk R₀).erase p, ‖gaussPt p - gaussPt q‖ :=
            mul_le_mul_of_nonneg_left hprod2 (by positivity)
    have h34T := pow_le_pow_left₀ (by positivity) h34_mul T
    rw [← pow_mul, mul_comm (N - 1) T] at h34T
    exact h34T.trans hprod1
  set E : ℝ := (N : ℝ) * (L ^ (T * (N - 1)) * (T * (eps * Real.exp (1 / 4 : ℝ) / D) * (L / (1 / 4 : ℝ)) ^ T))
  have hH_bound : ∀ w : ℂ, ‖w‖ ≤ Rcirc → ‖H w‖ ≤ E := by
    intro w hw
    have hw_L : ∀ p ∈ disk R₀, ‖w - gaussPt p‖ ≤ L := by
      intro p hp
      have hp_le := norm_gaussPt_le_of_mem hp
      have htri := norm_sub_le w (gaussPt p)
      dsimp [L]; linarith
    have h1 := norm_hermH_le (I := disk R₀) (a := gaussPt) (T := T) (φ := G)
      (ρ := (1 / 4 : ℝ)) (D := D) (δ := eps) (L := L)
      (by norm_num) hD_pos hD_bound heps hG_jets (by dsimp [L]; linarith) hw_L
    exact h1
  have hord : ∀ p ∈ disk R₀, (T : ℕ∞) ≤ analyticOrderAt (fun w => G w - H w) (gaussPt p) := by
    intro p hp
    have hQne : hermQ (disk R₀) gaussPt T p (gaussPt p) ≠ 0 := by
      have h1 := hD_bound p hp (gaussPt p) (mem_closedBall_self (by norm_num))
      intro h0; rw [h0, norm_zero] at h1; linarith
    exact (vanishTo_sub_hermH (disk R₀) gaussPt T hG_diff hp hQne).le_order
      ((hG_diff.sub hH_diff).analyticAt _)
  have hsub_bound := norm_le_of_disk_zeros (hG_diff.sub hH_diff) hR₀ hord hR₀_lt_Rcirc
    (M := Mmax + E) (fun w hw => by
      have hwn : ‖w‖ ≤ Rcirc := (mem_sphere_zero_iff_norm.mp hw).le
      exact (norm_sub_le _ _).trans (add_le_add (hG_Mmax w hwn) (hH_bound w hwn)))
    hRz_nn hz hRz_lt_Rcirc.le
  have hHz_le : ‖H z‖ ≤ E := hH_bound z (hz.trans hRz_lt_Rcirc.le)
  have hratio_le1 : (((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
      (((N : ℝ) * (T : ℝ)) / 4) ≤ 1 := by
    refine Real.rpow_le_one ?_ ?_ (by positivity)
    · have hden : 0 < Rcirc ^ 4 - (R₀ : ℝ) ^ 4 := by
        have := pow_lt_pow_left₀ hR₀_lt_Rcirc hR₀_pos.le (by norm_num : 4 ≠ 0); linarith
      exact div_nonneg (by positivity) hden.le
    · have hden : 0 < Rcirc ^ 4 - (R₀ : ℝ) ^ 4 := by
        have := pow_lt_pow_left₀ hR₀_lt_Rcirc hR₀_pos.le (by norm_num : 4 ≠ 0); linarith
      rw [div_le_one hden]
      have h16 : (2 * (lam * (R₀ : ℝ) + 1)) ^ 4 ≤ Rcirc ^ 4 :=
        pow_le_pow_left₀ (by positivity) hRcirc 4
      rw [mul_pow] at h16
      have hR0_le : (R₀ : ℝ) ^ 4 ≤ (lam * (R₀ : ℝ) + 1) ^ 4 :=
        pow_le_pow_left₀ hR₀_pos.le (by nlinarith) 4
      linarith
  have hGz_tri : ‖G z‖ ≤ ‖G z - H z‖ + ‖H z‖ := by
    have := norm_add_le (G z - H z) (H z); simpa using this
  have h2E_le : 2 * E ≤
      Real.exp ((Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) + 4) * ((N : ℝ) * (T : ℝ))) * eps := by
    have hE_eq : E = ((N : ℝ) * (T : ℝ) * Real.exp (1 / 4 : ℝ) * (R₀ : ℝ) ^ T) *
        (4 * L / (R₀ : ℝ)) ^ (T * N) * eps := by
      dsimp [E, D]
      have hpow_split : (4 * L / (R₀ : ℝ)) ^ (T * N) =
          (L / ((R₀ : ℝ) / 4)) ^ (T * (N - 1)) * (4 * L / (R₀ : ℝ)) ^ T := by
        have heq : T * N = T * (N - 1) + T := by
          have : N = (N - 1) + 1 := (Nat.sub_add_cancel hN_ge1).symm
          calc T * N = T * ((N - 1) + 1) := by rw [← this]
            _ = T * (N - 1) + T := by ring
        have h4 : L / ((R₀ : ℝ) / 4) = 4 * L / (R₀ : ℝ) := by field_simp [hR₀_pos.ne']
        rw [heq, pow_add, h4]
      rw [hpow_split]
      have h4L : L / (1 / 4 : ℝ) = (R₀ : ℝ) * (4 * L / (R₀ : ℝ)) := by field_simp [hR₀_pos.ne']
      have h4pow : L ^ (T * (N - 1)) / ((R₀ : ℝ) / 4) ^ (T * (N - 1)) = (4 * L / (R₀ : ℝ)) ^ (T * (N - 1)) := by
        rw [← div_pow]; congr 1; field_simp [hR₀_pos.ne']
      rw [h4L, mul_pow]
      have h4eq : L / ((R₀ : ℝ) / 4) = 4 * L / (R₀ : ℝ) := by field_simp [hR₀_pos.ne']
      rw [h4eq]
      calc (N : ℝ) * (L ^ (T * (N - 1)) * ((T : ℝ) * (eps * Real.exp (1 / 4 : ℝ) / ((R₀ : ℝ) / 4) ^ (T * (N - 1))) *
            ((R₀ : ℝ) ^ T * (4 * L / (R₀ : ℝ)) ^ T)))
          = ((N : ℝ) * (T : ℝ) * Real.exp (1 / 4 : ℝ) * (R₀ : ℝ) ^ T) *
            ((L ^ (T * (N - 1)) / ((R₀ : ℝ) / 4) ^ (T * (N - 1))) * (4 * L / (R₀ : ℝ)) ^ T) * eps := by ring
        _ = ((N : ℝ) * (T : ℝ) * Real.exp (1 / 4 : ℝ) * (R₀ : ℝ) ^ T) *
            ((4 * L / (R₀ : ℝ)) ^ (T * (N - 1)) * (4 * L / (R₀ : ℝ)) ^ T) * eps := by rw [h4pow]
    rw [hE_eq]
    have hlog_pow : (4 * L / (R₀ : ℝ)) ^ (T * N) =
        Real.exp (Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) * ((N : ℝ) * (T : ℝ))) := by
      have hpos : 0 < 4 * L / (R₀ : ℝ) :=
        div_pos (by dsimp [L]; linarith only [hR₀_pos, hR₀_lt_Rcirc]) hR₀_pos
      calc (4 * L / (R₀ : ℝ)) ^ (T * N)
          = (Real.exp (Real.log (4 * L / (R₀ : ℝ)))) ^ (T * N) := by rw [Real.exp_log hpos]
        _ = Real.exp (((T * N : ℕ) : ℝ) * Real.log (4 * L / (R₀ : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) * ((N : ℝ) * (T : ℝ))) := by
            dsimp [L]; push_cast; congr 1; ring
    have hpref_le : 2 * ((N : ℝ) * (T : ℝ) * Real.exp (1 / 4 : ℝ) * (R₀ : ℝ) ^ T) ≤
        Real.exp (4 * ((N : ℝ) * (T : ℝ))) := by
      have h2NT : 2 * (N : ℝ) * (T : ℝ) ≤ Real.exp ((N : ℝ) * (T : ℝ)) := by
        have h1 : (N : ℝ) * (T : ℝ) ≥ 1000 := by
          have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          nlinarith only [hN_lo, hR₀_1000, hT1]
        have h2 : (N : ℝ) * (T : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * ((N : ℝ) * (T : ℝ))) := by
          have hx := Real.add_one_le_exp ((1 / 4 : ℝ) * ((N : ℝ) * (T : ℝ)))
          have hsq : ((1 / 4 : ℝ) * ((N : ℝ) * (T : ℝ))) ^ 2 ≤ (Real.exp ((1 / 4 : ℝ) * ((N : ℝ) * (T : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (by nlinarith only [h1]) (by linarith only [hx]) 2
          rw [← Real.exp_nat_mul] at hsq
          have heq : ((2 : ℕ) : ℝ) * ((1 / 4 : ℝ) * ((N : ℝ) * (T : ℝ))) = (1 / 2 : ℝ) * ((N : ℝ) * (T : ℝ)) := by
            push_cast; ring
          rw [heq] at hsq
          nlinarith only [h1, hsq]
        have h2e : (2 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * ((N : ℝ) * (T : ℝ))) := by
          linarith only [h1, Real.add_one_le_exp ((1 / 2 : ℝ) * ((N : ℝ) * (T : ℝ)))]
        calc 2 * (N : ℝ) * (T : ℝ) = 2 * ((N : ℝ) * (T : ℝ)) := by ring
          _ ≤ Real.exp ((1 / 2 : ℝ) * ((N : ℝ) * (T : ℝ))) * Real.exp ((1 / 2 : ℝ) * ((N : ℝ) * (T : ℝ))) :=
              mul_le_mul h2e h2 (by nlinarith only [h1]) (Real.exp_pos _).le
          _ = Real.exp ((N : ℝ) * (T : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have hR0T : (R₀ : ℝ) ^ T ≤ Real.exp ((N : ℝ) * (T : ℝ)) := by
        have h1 : (R₀ : ℝ) ≤ Real.exp (N : ℝ) := by
          have : (R₀ : ℝ) ≤ (N : ℝ) := by nlinarith only [hN_lo, hR₀_1000]
          linarith only [this, Real.add_one_le_exp (N : ℝ)]
        calc (R₀ : ℝ) ^ T ≤ (Real.exp (N : ℝ)) ^ T := pow_le_pow_left₀ hR₀_pos.le h1 T
          _ = Real.exp ((N : ℝ) * (T : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have h14 : Real.exp (1 / 4 : ℝ) ≤ Real.exp ((N : ℝ) * (T : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
        nlinarith only [hN_lo, hR₀_1000, hT1]
      calc 2 * ((N : ℝ) * (T : ℝ) * Real.exp (1 / 4 : ℝ) * (R₀ : ℝ) ^ T)
          = (2 * (N : ℝ) * (T : ℝ)) * Real.exp (1 / 4 : ℝ) * (R₀ : ℝ) ^ T := by ring
        _ ≤ Real.exp ((N : ℝ) * (T : ℝ)) * Real.exp ((N : ℝ) * (T : ℝ)) * Real.exp ((N : ℝ) * (T : ℝ)) :=
            mul_le_mul (mul_le_mul h2NT h14 (Real.exp_pos _).le (Real.exp_pos _).le) hR0T
              (pow_nonneg hR₀_pos.le T) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (3 * ((N : ℝ) * (T : ℝ))) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (4 * ((N : ℝ) * (T : ℝ))) :=
            Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) T])
    rw [hlog_pow]
    calc 2 * (((N : ℝ) * (T : ℝ) * Real.exp (1 / 4 : ℝ) * (R₀ : ℝ) ^ T) *
          Real.exp (Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) * ((N : ℝ) * (T : ℝ))) * eps)
        = (2 * ((N : ℝ) * (T : ℝ) * Real.exp (1 / 4 : ℝ) * (R₀ : ℝ) ^ T)) *
            Real.exp (Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) * ((N : ℝ) * (T : ℝ))) * eps := by ring
      _ ≤ Real.exp (4 * ((N : ℝ) * (T : ℝ))) *
            Real.exp (Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) * ((N : ℝ) * (T : ℝ))) * eps :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref_le (Real.exp_pos _).le) heps
      _ = Real.exp ((Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) + 4) * ((N : ℝ) * (T : ℝ))) * eps := by
          rw [← Real.exp_add]; congr 2; ring
  have hE_nn : 0 ≤ E := by
    dsimp [E]
    have hL_nn : 0 ≤ L := by dsimp [L]; linarith only [hR₀_pos, hR₀_lt_Rcirc]
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg hL_nn _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (mul_nonneg heps (Real.exp_pos _).le) hD_pos.le))
          (pow_nonneg (div_nonneg hL_nn (by norm_num)) _)))
  have hprod_E : (((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
      (((N : ℝ) * (T : ℝ)) / 4) * E ≤ E := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio_le1 hE_nn
  have hsub_bound' : ‖G z - H z‖ ≤
      (((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
        (((N : ℝ) * (T : ℝ)) / 4) * Mmax +
      (((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
        (((N : ℝ) * (T : ℝ)) / 4) * E := by
    rw [← mul_add]; exact hsub_bound
  change ‖G z‖ ≤ (((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
      (((N : ℝ) * (T : ℝ)) / 4) * Mmax +
    Real.exp ((Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) + 4) * ((N : ℝ) * (T : ℝ))) * eps
  linarith only [hGz_tri, hsub_bound', hHz_le, hprod_E, h2E_le]

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3

theorem OMA.solution :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 :=
  OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3.main_H3
