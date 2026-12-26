import OMAReductions.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R2

-- Step Erdos267.erdos_267.variants.generalisation_ratio_limit_to_infinity.R2.H1: hypothesis H1 of reduction Erdos267.erdos_267.variants.generalisation_ratio_limit_to_infinity.R2
-- Credit: @vika527
-- H1 := ∀ n : ℕ → ℕ, StrictMono n →     let c : ℕ → ℤ := fun i => ∑ k ∈ range (i + 1),       if 0 < n k ∧ n k ∣ i ∧ (i / n k) % 2 = 1 then         (-1 : ℤ) ^ (n k * (i / n k / 2)) else 0     HasSum (fun i => (c i : ℝ) * (-ψ) ^ i)       ((∑' k, 1 / (Nat.fib (n k) : ℝ)) * Real.sqrt 5 / 5)

open Finset
open scoped goldenRatio

private lemma neg_psi_pos : (0 : ℝ) < -ψ := by
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  rw [Real.goldenConj]
  linarith

private lemma neg_psi_lt_one : -ψ < (1 : ℝ) := by
  have h5 : Real.sqrt 5 < (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  rw [Real.goldenConj]
  linarith

private lemma fib_inv_hasSum (m : ℕ) :
    HasSum
      (fun r : ℕ => if 0 < m then (-1 : ℝ) ^ (m * r) * (-ψ) ^ (m * (2 * r + 1)) else 0)
      (1 / (Nat.fib m : ℝ) * (Real.sqrt 5 / 5)) := by
  by_cases hm : 0 < m
  · simp only [hm, if_true]
    have hx0 : (0 : ℝ) < -ψ := neg_psi_pos
    have hx1 : -ψ < (1 : ℝ) := neg_psi_lt_one
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hprod : φ * (-ψ) = 1 := by
      have := Real.goldenRatio_mul_goldenConj
      linarith
    have hphi_eq : φ = (-ψ)⁻¹ := eq_inv_of_mul_eq_one_left hprod
    have hq_norm : ‖(-((-ψ) ^ 2)) ^ m‖ < 1 := by
      rw [norm_pow, norm_neg, norm_pow, Real.norm_of_nonneg hx0.le, ← pow_mul]
      exact pow_lt_one₀ hx0.le hx1 (by omega)
    have hgeo := (hasSum_geometric_of_norm_lt_one hq_norm).mul_left ((-ψ) ^ m)
    have hterm : (fun r : ℕ => (-ψ) ^ m * ((-((-ψ) ^ 2)) ^ m) ^ r) =
        fun r : ℕ => (-1 : ℝ) ^ (m * r) * (-ψ) ^ (m * (2 * r + 1)) := by
      funext r
      rw [show -((-ψ) ^ 2) = (-1 : ℝ) * (-ψ) ^ 2 by ring,
        mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [show (-ψ) ^ m * ((-1 : ℝ) ^ (m * r) * (-ψ) ^ (2 * (m * r))) =
        (-1 : ℝ) ^ (m * r) * ((-ψ) ^ m * (-ψ) ^ (2 * (m * r))) by ring, ← pow_add]
      congr 2
      ring
    have hsum_eq : (-ψ) ^ m * (1 - (-((-ψ) ^ 2)) ^ m)⁻¹ =
        1 / (Nat.fib m : ℝ) * (Real.sqrt 5 / 5) := by
      have hfib : (Nat.fib m : ℝ) = (φ ^ m - ψ ^ m) / Real.sqrt 5 := Real.coe_fib_eq m
      have hdenom_ne : 1 - (-((-ψ) ^ 2)) ^ m ≠ 0 := by
        intro h
        have h1 : (-((-ψ) ^ 2)) ^ m = 1 := by linarith
        rw [h1, norm_one] at hq_norm
        linarith
      have hfib_pos : (0 : ℝ) < (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hm
      have hne : φ ^ m - ψ ^ m ≠ 0 := by
        intro hz
        rw [hz, zero_div] at hfib
        linarith
      have hsub : (-ψ) ^ m * (φ ^ m - ψ ^ m) = 1 - (-((-ψ) ^ 2)) ^ m := by
        rw [mul_sub, hphi_eq, ← mul_pow, mul_inv_cancel₀ hx0.ne', ← mul_pow,
          show (-ψ) * ψ = -((-ψ) ^ 2) by ring, one_pow]
      have hrhs : 1 / (Nat.fib m : ℝ) * (Real.sqrt 5 / 5) = 1 / (φ ^ m - ψ ^ m) := by
        rw [hfib]
        have h5 : (5 : ℝ) ≠ 0 := by norm_num
        field_simp [hsqrt_pos.ne', hne, h5]
        exact Real.sq_sqrt (by norm_num)
      rw [hrhs, mul_inv_eq_iff_eq_mul₀ hdenom_ne, one_div_mul_eq_div, eq_div_iff hne]
      exact hsub
    rwa [hterm, hsum_eq] at hgeo
  · have hm0 : m = 0 := by omega
    subst hm0
    simp only [lt_self_iff_false, if_false, Nat.fib_zero, Nat.cast_zero, div_zero, zero_mul]
    exact hasSum_zero

private lemma coeff_eq_fiber_tsum (n : ℕ → ℕ) (hn : StrictMono n) (i : ℕ) :
    (∑' p : ℕ × ℕ,
      if n p.1 * (2 * p.2 + 1) = i then
        (if 0 < n p.1 then (-1 : ℝ) ^ (n p.1 * p.2) * (-ψ) ^ (n p.1 * (2 * p.2 + 1)) else 0)
      else 0) =
    ((∑ k ∈ range (i + 1),
        if 0 < n k ∧ n k ∣ i ∧ (i / n k) % 2 = 1 then
          (-1 : ℤ) ^ (n k * (i / n k / 2)) else 0 : ℤ) : ℝ) * (-ψ) ^ i := by
  let g : ℕ × ℕ → ℝ := fun p =>
    if n p.1 * (2 * p.2 + 1) = i then
      (if 0 < n p.1 then (-1 : ℝ) ^ (n p.1 * p.2) * (-ψ) ^ (n p.1 * (2 * p.2 + 1)) else 0)
    else 0
  let idxMap : ℕ → ℕ × ℕ := fun k => (k, i / n k / 2)
  let T : Finset (ℕ × ℕ) := (range (i + 1)).image idxMap
  have hzero : ∀ p : ℕ × ℕ, p ∉ T → g p = 0 := by
    intro p hp
    dsimp only [g]
    split_ifs with h1 h2
    · exfalso
      apply hp
      have hnk_le : n p.1 ≤ i := by
        calc n p.1 = n p.1 * 1 := (mul_one _).symm
          _ ≤ n p.1 * (2 * p.2 + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = i := h1
      have hk_le : p.1 ≤ i := (hn.id_le p.1).trans hnk_le
      have hdiv : i / n p.1 = 2 * p.2 + 1 := by
        calc i / n p.1 = n p.1 * (2 * p.2 + 1) / n p.1 := by rw [← h1]
          _ = 2 * p.2 + 1 := Nat.mul_div_cancel_left _ h2
      have hdiv2 : i / n p.1 / 2 = p.2 := by rw [hdiv]; omega
      exact Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), by
        dsimp only [idxMap]; rw [hdiv2]⟩
    · rfl
    · rfl
  change ∑' p, g p = _
  rw [tsum_eq_sum hzero]
  have hinj : Set.InjOn idxMap (range (i + 1) : Set ℕ) := by
    intro a _ b _ hab
    exact (Prod.mk.inj hab).1
  rw [Finset.sum_image hinj]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [g, idxMap]
  by_cases hpos : 0 < n k
  · have hcond : n k * (2 * (i / n k / 2) + 1) = i ↔ n k ∣ i ∧ (i / n k) % 2 = 1 := by
      constructor
      · intro heq
        refine ⟨⟨2 * (i / n k / 2) + 1, heq.symm⟩, ?_⟩
        have hq : i / n k = 2 * (i / n k / 2) + 1 := by
          conv_lhs => rw [← heq]
          exact Nat.mul_div_cancel_left _ hpos
        omega
      · rintro ⟨hdvd, hodd⟩
        have hq : 2 * (i / n k / 2) + 1 = i / n k := by omega
        rw [hq]
        exact Nat.mul_div_cancel' hdvd
    by_cases h : n k ∣ i ∧ (i / n k) % 2 = 1
    · rw [if_pos (hcond.mpr h), if_pos hpos, if_pos ⟨hpos, h⟩, hcond.mpr h]
    · rw [if_neg (fun heq => h (hcond.mp heq)), if_neg (fun hc => h hc.2)]
      simp
  · simp [hpos]

private lemma summable_geom_prod {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun p : ℕ × ℕ => x ^ p.1 * (x ^ 2) ^ p.2) := by
  have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_lt : x ^ 2 < 1 := by nlinarith
  exact (summable_geometric_of_lt_one hx0.le hx1).mul_of_nonneg
    (summable_geometric_of_lt_one hx2_nn hx2_lt)
    (fun k => pow_nonneg hx0.le k) (fun r => pow_nonneg hx2_nn r)

theorem OMA.solution :
    OMA.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R2.H1 := by
  intro n hn c
  have hx0 : (0 : ℝ) < -ψ := neg_psi_pos
  have hx1 : -ψ < (1 : ℝ) := neg_psi_lt_one
  let g : ℕ × ℕ → ℝ := fun p =>
    if 0 < n p.1 then (-1 : ℝ) ^ (n p.1 * p.2) * (-ψ) ^ (n p.1 * (2 * p.2 + 1)) else 0
  let f : ℕ × ℕ → ℕ := fun p => n p.1 * (2 * p.2 + 1)
  have hbound_summable : Summable (fun p : ℕ × ℕ => (-ψ) ^ p.1 * ((-ψ) ^ 2) ^ p.2) :=
    summable_geom_prod hx0 hx1
  have hg_summable : Summable g := by
    refine Summable.of_norm_bounded hbound_summable fun p => ?_
    dsimp only [g]
    split_ifs with hp
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, Real.norm_of_nonneg hx0.le, ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one hx0.le hx1.le (by
        have hkn : p.1 ≤ n p.1 := hn.id_le p.1
        nlinarith)
    · rw [norm_zero]
      exact mul_nonneg (pow_nonneg hx0.le _) (pow_nonneg (sq_nonneg _) _)
  have hsum_eq_rhs : ∑' p : ℕ × ℕ, g p = (∑' k, 1 / (Nat.fib (n k) : ℝ)) * Real.sqrt 5 / 5 := by
    rw [hg_summable.tsum_prod' (fun k => (fib_inv_hasSum (n k)).summable)]
    have hrow : (fun k : ℕ => ∑' r : ℕ, g (k, r)) =
        fun k : ℕ => 1 / (Nat.fib (n k) : ℝ) * (Real.sqrt 5 / 5) := by
      funext k
      exact (fib_inv_hasSum (n k)).tsum_eq
    rw [hrow, tsum_mul_right, mul_div_assoc]
  have hfib_hasSum := hg_summable.hasSum.tsum_fiberwise f
  rw [hsum_eq_rhs] at hfib_hasSum
  have hterm : (fun i : ℕ => ∑' p : f ⁻¹' {i}, g p) = fun i : ℕ => (c i : ℝ) * (-ψ) ^ i := by
    funext i
    rw [tsum_subtype (f ⁻¹' {i}) g]
    have hind : (fun p : ℕ × ℕ => Set.indicator (f ⁻¹' {i}) g p) =
        fun p : ℕ × ℕ => if f p = i then g p else 0 := by
      funext p
      simp [Set.indicator]
    rw [hind]
    exact coeff_eq_fiber_tsum n hn i
  rw [hterm] at hfib_hasSum
  exact hfib_hasSum
