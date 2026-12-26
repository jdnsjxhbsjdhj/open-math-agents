import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R1

/-! # From Möbius cancellation at squares to the Riemann hypothesis

The distance to the preceding square costs at most twice the square root.
Thus a power bound at squares controls the Mellin transform of the full
Mertens function. Multiplying by the entire regularization of zeta lets
us continue the reciprocal identity across the pole at one.
-/

namespace OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R1_H1_R1

open Filter Finset Asymptotics MeasureTheory Complex
open scoped Topology ArithmeticFunction.Moebius

/-- The reciprocal identity in the half-plane of absolute convergence. -/
def H1 : Prop := ∀ s : ℂ, 1 < s.re →
  riemannZeta s * (s * mellin (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℂ)) (-s)) = 1

/-- Cancellation is required only at perfect squares. -/
def H2 : Prop := ∀ r : ℝ, 1 / 2 < r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ m : ℕ, ‖∑ k ∈ Icc 1 (m ^ 2), (μ k : ℂ)‖ ≤ C * ((m ^ 2 : ℕ) : ℝ) ^ r

lemma sum_bound (S : Finset ℕ) : ‖∑ k ∈ S, (μ k : ℂ)‖ ≤ (S.card : ℝ) := by
  calc
    _ ≤ ∑ k ∈ S, ‖(μ k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, (1 : ℝ) := by
      refine sum_le_sum fun k _ ↦ ?_
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one
    _ = _ := by simp

lemma below_one (x : ℝ) (hx : x < 1) : (∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℂ)) = 0 := by
  simp [Nat.floor_eq_zero.mpr hx]

/-- Abel summation and the Möbius convolution identity prove the first input. -/
lemma reciprocal : H1 := by
  intro s hs
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (μ k : ℂ)) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine isBigO_of_le _ fun n ↦ ?_
    simpa [Nat.card_Icc] using sum_bound (Icc 1 n)
  have hrep := LSeries_eq_mul_integral (fun n ↦ (μ n : ℂ)) zero_le_one hs
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs) hO
  have hprod := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hprod
  change riemannZeta s * LSeries (fun n ↦ (μ n : ℂ)) s = 1 at hprod
  rw [hrep] at hprod
  suffices mellin (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℂ)) (-s) =
      ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (μ k : ℂ)) * (t : ℂ) ^ (-(s + 1)) by
    rw [this]
    exact hprod
  unfold mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ici_subset_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) ?_, integral_Ici_eq_integral_Ioi]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [smul_eq_mul, mul_comm, show -s - 1 = -(s + 1) by ring]
  · intro x hx
    simp only [below_one x (lt_of_not_ge hx.2), smul_zero]

/-- The interval after the last square contributes at most twice its square root. -/
lemma between_squares (n : ℕ) :
    ‖(∑ k ∈ Icc 1 n, (μ k : ℂ)) - ∑ k ∈ Icc 1 (n.sqrt ^ 2), (μ k : ℂ)‖ ≤
      2 * (n.sqrt : ℝ) := by
  have hsub : Icc 1 (n.sqrt ^ 2) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (Nat.sqrt_le' n)
  rw [← sum_sdiff_eq_sub hsub]
  refine (sum_bound _).trans ?_
  rw [card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]
  have hn := Nat.sqrt_le_add n
  rw [← pow_two] at hn
  exact_mod_cast (show n + 1 - 1 - (n.sqrt ^ 2 + 1 - 1) ≤ 2 * n.sqrt by omega)

lemma mertens_growth (h : H2) (r : ℝ) (hr : 1 / 2 < r) :
    (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℂ)) =O[atTop] fun x ↦ x ^ r := by
  obtain ⟨C, hC, hsq⟩ := h r hr
  have hr0 : 0 ≤ r := by linarith
  refine IsBigO.of_bound (2 + C) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 := zero_le_one.trans hx
  let n := ⌊x⌋₊
  have hle : ((n.sqrt ^ 2 : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.sqrt_le' n)).trans (Nat.floor_le hx0)
  have hsqrt : (n.sqrt : ℝ) ≤ x ^ r := by
    have hs : (n.sqrt : ℝ) ≤ Real.sqrt x :=
      Real.le_sqrt_of_sq_le (by simpa only [Nat.cast_pow] using hle)
    rw [Real.sqrt_eq_rpow] at hs
    exact hs.trans (Real.rpow_le_rpow_of_exponent_le hx hr.le)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), add_mul]
  refine (norm_le_norm_sub_add _ (∑ k ∈ Icc 1 (n.sqrt ^ 2), (μ k : ℂ))).trans ?_
  exact add_le_add ((between_squares n).trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num)))
    ((hsq n.sqrt).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hr0) hC))

lemma mellin_regular (h : H2) (s : ℂ) (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (mellin (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℂ))) (-s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  refine mellin_differentiableAt_of_isBigO_rpow (a := -r) (b := (-s).re - 1)
    ?_ ?_ ?_ ?_ (by linarith)
  · have hloc : LocallyIntegrableOn (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℂ))
        (Set.Ici 0) := by
      simpa using locallyIntegrableOn_mul_sum_Icc (fun k ↦ (μ k : ℂ)) (m := 1)
        (le_refl (0 : ℝ)) (locallyIntegrableOn_const (1 : ℂ))
    exact hloc.mono_set Set.Ioi_subset_Ici_self
  · rw [neg_neg]
    exact mertens_growth h r hr
  · simpa only [neg_re, neg_lt_neg_iff] using hrs
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx
    simp only [below_one x hx, norm_zero, one_mul]
    exact norm_nonneg _

/-- Removing the pole before applying the identity theorem lets us use a convex domain. -/
lemma reciprocal_continuation (h₁ : H1) (h₂ : H2) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta₁ s * (s * mellin (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℂ)) (-s)) = s - 1 := by
  let M : ℝ → ℂ := fun x ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℂ)
  let U := {z : ℂ | 1 / 2 < z.re}
  have hop : IsOpen U := isOpen_lt continuous_const continuous_re
  have hf : DifferentiableOn ℂ (fun z ↦ riemannZeta₁ z * (z * mellin M (-z))) U := by
    intro z hz
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ mellin M (-w)) z :=
      (mellin_regular h₂ z hz).comp z (differentiableAt_id.neg)
    exact ((differentiable_riemannZeta₁ z).mul (differentiableAt_id.mul hd)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun z : ℂ ↦ z - 1) U := by fun_prop
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  refine (hf.analyticOnNhd hop).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hop)
    (convex_halfSpace_re_gt _).isPreconnected h2 ?_ hs
  have hn : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hn] with z hz
  change 1 < z.re at hz
  have hz1 : z ≠ 1 := by
    intro he
    simp [he] at hz
  have heq := h₁ z hz
  rw [riemannZeta_eq_inv_sub_mul hz1, mul_assoc, inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.mpr hz1),
    mul_one] at heq
  exact heq

lemma right_nonzero (h₁ : H1) (h₂ : H2) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases hs1 : s = 1
  · exact hs1.symm ▸ riemannZeta_one_ne_zero
  have h := reciprocal_continuation h₁ h₂ s hs
  rw [riemannZeta_eq_inv_sub_mul hs1]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs1))
    (left_ne_zero_of_mul (h.trans_ne (sub_ne_zero.mpr hs1)))

theorem main : H1 → H2 → OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R1.H1 := by
  intro h₁ h₂ s hz htriv hs1
  have hs0 : s ≠ 0 := by
    intro he
    rw [he, riemannZeta_zero] at hz
    norm_num at hz
  have hgamma : Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ m => exact htriv ⟨m, by simpa only [Nat.cast_succ, neg_mul] using hn⟩
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
    exact hz.resolve_right hgamma
  apply le_antisymm
  · exact le_of_not_gt (fun h ↦ right_nonzero h₁ h₂ s h hz)
  · by_contra! h
    have hr : 1 / 2 < (1 - s).re := by rw [sub_re, one_re]; linarith
    apply right_nonzero h₁ h₂ (1 - s) hr
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hs1.symm),
      completedRiemannZeta_one_sub, hcomp, zero_div]

end OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R1_H1_R1
