import OMAReductions.R_mo_463063_R1

-- Step mo-463063.R1.H1: hypothesis H1 of reduction mo-463063.R1
-- Credit: @ordinarybob

/-!
# Normalization of the dimensionless initial law for mo-463063

We prove `OMA.R_mo_463063_R1.H1`: for every box aspect ratio `r > 0` and Boltzmann-Grad
constants `0 < cMin ≤ cMax`, there exists `N` such that for all `n ≥ N` (`n > 0`) and
`cMin ≤ n * ε ≤ cMax`, the product measure `initialLaw n R ε 1` has total mass `1`.

The proof establishes positive finite measure for both factors:
1. The admissible left-half position set is bounded (contained in a closed ball, hence finite
   Lebesgue measure) and contains an open ball of radius `ε` centered at a `(⌊√n⌋ + 1) × (⌊√n⌋ + 1)`
   grid placement for large `n` (hence positive Lebesgue measure).
2. The velocity sphere of radius `ρ = √(2n)` in `EuclideanSpace ℝ (Fin n × Fin 2)` has positive
   `(2n - 1)`-dimensional Hausdorff measure (via `1`-Lipschitz coordinate projection onto a box)
   and finite `(2n - 1)`-dimensional Hausdorff measure (via `2 * (2n)` clamped Lipschitz cap charts).
-/

namespace OMA.Proof_mo_463063_R1_H1

open OMA.S_mo_463063
open Set MeasureTheory Metric
open scoped ENNReal NNReal BigOperators

private lemma normalize_restrict_univ {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (h0 : μ S ≠ 0) (ht : μ S ≠ ⊤) :
    OMA.S_mo_463063.normalize (μ.restrict S) Set.univ = 1 := by
  simp only [OMA.S_mo_463063.normalize, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel h0 ht

private lemma positions_measure_ne_top {n : ℕ} {r ε : ℝ} (hε : 0 < ε) :
    let R : Fin 2 → ℝ := fun d => if d = 0 then 1 else r
    volume {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε} ≠ ⊤ := by
  intro R
  let M : ℝ := max 1 r
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left 1 r)
  let rad : ℝ := (2 * (n : ℝ) + 1) * M
  have hsub : {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε} ⊆
      Metric.closedBall (0 : Config n) rad := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ p : Fin n × Fin 2, |x p| ≤ M := by
      intro ⟨i, d⟩
      have h1 := hx.1.1 i d
      have hRd : R d ≤ M := by
        fin_cases d
        · simp [R, M]
        · simp [R, M]
      linarith
    have hsq : ‖x‖ ^ 2 ≤ rad ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ p : Fin n × Fin 2, ‖x p‖ ^ 2
          ≤ ∑ _p : Fin n × Fin 2, M ^ 2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord p) 2
        _ = (Fintype.card (Fin n × Fin 2) : ℝ) * M ^ 2 := by simp
        _ = (2 * (n : ℝ)) * M ^ 2 := by
            simp only [Fintype.card_prod, Fintype.card_fin]
            push_cast
            ring
        _ ≤ ((2 * (n : ℝ) + 1) * M) ^ 2 := by
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
            nlinarith
    have hrad0 : 0 ≤ rad := mul_nonneg (by positivity) hM
    nlinarith [norm_nonneg x]
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top)

private lemma positions_measure_ne_zero {r cMax : ℝ} (hr : 0 < r) (hcMax : 0 < cMax) :
    ∃ N : ℕ, ∀ (n : ℕ) (ε : ℝ), N ≤ n → 0 < n → 0 < ε → (n : ℝ) * ε ≤ cMax →
      let R : Fin 2 → ℝ := fun d => if d = 0 then 1 else r
      volume {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε} ≠ 0 := by
  let s : ℝ := min 1 (2 * r)
  have hs_pos : 0 < s := lt_min (by norm_num) (by linarith)
  let M : ℕ := Nat.ceil (8 * cMax / s) + 2
  refine ⟨M * M, fun n ε hnN hn_pos hε_pos hne => ?_⟩
  intro R
  let k : ℕ := Nat.sqrt n + 1
  have hM_le_sqrt : M ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    exact hnN
  have hsqrt_ge2 : 2 ≤ Nat.sqrt n := le_trans (by omega : 2 ≤ M) hM_le_sqrt
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hM_bound : 8 * cMax / s ≤ (M : ℝ) := by
    have h1 : 8 * cMax / s ≤ (Nat.ceil (8 * cMax / s) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 * cMax / s) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (8 * cMax / s) ≤ M)
    linarith
  have h8c : 8 * cMax ≤ s * (M : ℝ) := by
    have h := (div_le_iff₀ hs_pos).mp hM_bound
    linarith
  have h4eps_le : 4 * ε ≤ s / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ hk_pos]
    have hkn : (k : ℝ) + 1 ≤ 2 * (Nat.sqrt n : ℝ) := by
      have : k + 1 ≤ 2 * Nat.sqrt n := by omega
      exact_mod_cast this
    have hsq_le : ((Nat.sqrt n : ℝ)) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
      have : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      exact_mod_cast this
    have hM_le_R : (M : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hM_le_sqrt
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hε_le : ε ≤ cMax / (n : ℝ) := (le_div_iff₀' hnR_pos).mpr hne
    have h1 : 4 * ε * ((k : ℝ) + 1) ≤ 4 * (cMax / (n : ℝ)) * (2 * (Nat.sqrt n : ℝ)) := by
      have h4e : 4 * ε ≤ 4 * (cMax / (n : ℝ)) := by linarith
      exact mul_le_mul h4e hkn (by positivity) (by positivity)
    have h2 : 4 * (cMax / (n : ℝ)) * (2 * (Nat.sqrt n : ℝ)) =
        8 * cMax * (Nat.sqrt n : ℝ) / (n : ℝ) := by ring
    have h3 : 8 * cMax * (Nat.sqrt n : ℝ) ≤ s * (n : ℝ) := by
      calc 8 * cMax * (Nat.sqrt n : ℝ)
          ≤ (s * (M : ℝ)) * (Nat.sqrt n : ℝ) :=
            mul_le_mul_of_nonneg_right h8c (Nat.cast_nonneg _)
        _ ≤ (s * (Nat.sqrt n : ℝ)) * (Nat.sqrt n : ℝ) := by
            have : s * (M : ℝ) ≤ s * (Nat.sqrt n : ℝ) :=
              mul_le_mul_of_nonneg_left hM_le_R hs_pos.le
            exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
        _ = s * ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) := by ring
        _ ≤ s * (n : ℝ) := mul_le_mul_of_nonneg_left hsq_le hs_pos.le
    have h4 : 8 * cMax * (Nat.sqrt n : ℝ) / (n : ℝ) ≤ s := (div_le_iff₀ hnR_pos).mpr h3
    linarith
  let δ : ℝ := s / ((k : ℝ) + 1)
  have hδ_le1 : δ ≤ 1 / ((k : ℝ) + 1) := div_le_div_of_nonneg_right (min_le_left _ _) hk_pos.le
  have hδ_le2r : δ ≤ 2 * r / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_right (min_le_right _ _) hk_pos.le
  let c : Config n := WithLp.toLp 2 fun p : Fin n × Fin 2 =>
    if p.2 = 0 then
      -(((p.1.val / k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1))
    else
      -r + 2 * r * (((p.1.val % k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1))
  have hc0 : ∀ i : Fin n, -1 + δ ≤ c (i, 0) ∧ c (i, 0) ≤ -δ := by
    intro i
    have hlt_kk : i.val < k * k := lt_of_lt_of_le i.isLt (Nat.lt_succ_sqrt n).le
    have hq_lt : i.val / k < k := Nat.div_lt_of_lt_mul hlt_kk
    have hq_le : ((i.val / k : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      have : i.val / k + 1 ≤ k := hq_lt
      exact_mod_cast this
    have hq_ge : (1 : ℝ) ≤ ((i.val / k : ℕ) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (i.val / k)]
    have hval : c (i, 0) = -(((i.val / k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) := by simp [c]
    rw [hval]
    constructor
    · have hdiv : (((i.val / k : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) ≤ (k : ℝ) / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right hq_le hk_pos.le
      have hk1 : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
        field_simp [hk_pos.ne']
        ring
      linarith
    · have hdiv : 1 / ((k : ℝ) + 1) ≤ (((i.val / k : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right hq_ge hk_pos.le
      linarith
  have hc1 : ∀ i : Fin n, -r + δ ≤ c (i, 1) ∧ c (i, 1) ≤ r - δ := by
    intro i
    have hk_nat_pos : 0 < k := by omega
    have hm_lt : i.val % k < k := Nat.mod_lt i.val hk_nat_pos
    have hm_le : ((i.val % k : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      have : i.val % k + 1 ≤ k := hm_lt
      exact_mod_cast this
    have hm_ge : (1 : ℝ) ≤ ((i.val % k : ℕ) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (i.val % k)]
    have hval : c (i, 1) = -r + 2 * r * (((i.val % k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) := by simp [c]
    rw [hval]
    constructor
    · have hdiv : 1 / ((k : ℝ) + 1) ≤ (((i.val % k : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right hm_ge hk_pos.le
      have hmul : 2 * r * (1 / ((k : ℝ) + 1)) ≤
          2 * r * ((((i.val % k : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hdiv (by linarith)
      have hrew : 2 * r * (1 / ((k : ℝ) + 1)) = 2 * r / ((k : ℝ) + 1) := by ring
      linarith
    · have hdiv : (((i.val % k : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) ≤ (k : ℝ) / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right hm_le hk_pos.le
      have hk1 : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
        field_simp [hk_pos.ne']
        ring
      have hmul : 2 * r * ((((i.val % k : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ≤
          2 * r * (1 - 1 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hrew : 2 * r * (1 - 1 / ((k : ℝ) + 1)) = 2 * r - 2 * r / ((k : ℝ) + 1) := by ring
      linarith
  have hc_sep : ∀ i j : Fin n, i ≠ j → ∃ d : Fin 2, δ ≤ |c (i, d) - c (j, d)| := by
    intro i j hij
    have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hq : i.val / k = j.val / k
    · have hm : i.val % k ≠ j.val % k := by
        intro hmeq
        apply hne_val
        rw [← Nat.div_add_mod i.val k, ← Nat.div_add_mod j.val k, hq, hmeq]
      refine ⟨1, ?_⟩
      have hvi : c (i, 1) = -r + 2 * r * (((i.val % k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) := by simp [c]
      have hvj : c (j, 1) = -r + 2 * r * (((j.val % k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) := by simp [c]
      rw [hvi, hvj]
      have hdiff :
          (-r + 2 * r * (((i.val % k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1))) -
          (-r + 2 * r * (((j.val % k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1))) =
          (2 * r / ((k : ℝ) + 1)) * (((i.val % k : ℕ) : ℝ) - ((j.val % k : ℕ) : ℝ)) := by ring
      rw [hdiff, abs_mul, abs_of_pos (div_pos (by linarith) hk_pos)]
      have h1le : (1 : ℝ) ≤ |((i.val % k : ℕ) : ℝ) - ((j.val % k : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · have : (i.val % k : ℕ) + 1 ≤ j.val % k := hlt
          have hR : ((i.val % k : ℕ) : ℝ) + 1 ≤ ((j.val % k : ℕ) : ℝ) := by exact_mod_cast this
          rw [abs_of_neg (by linarith)]
          linarith
        · have : (j.val % k : ℕ) + 1 ≤ i.val % k := hgt
          have hR : ((j.val % k : ℕ) : ℝ) + 1 ≤ ((i.val % k : ℕ) : ℝ) := by exact_mod_cast this
          rw [abs_of_pos (by linarith)]
          linarith
      calc δ ≤ 2 * r / ((k : ℝ) + 1) := hδ_le2r
        _ = (2 * r / ((k : ℝ) + 1)) * 1 := (mul_one _).symm
        _ ≤ (2 * r / ((k : ℝ) + 1)) * |((i.val % k : ℕ) : ℝ) - ((j.val % k : ℕ) : ℝ)| :=
            mul_le_mul_of_nonneg_left h1le (div_nonneg (by linarith) hk_pos.le)
    · refine ⟨0, ?_⟩
      have hvi : c (i, 0) = -(((i.val / k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) := by simp [c]
      have hvj : c (j, 0) = -(((j.val / k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) := by simp [c]
      rw [hvi, hvj]
      have hdiff :
          -(((i.val / k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) -
          -(((j.val / k : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) =
          (1 / ((k : ℝ) + 1)) * (((j.val / k : ℕ) : ℝ) - ((i.val / k : ℕ) : ℝ)) := by ring
      rw [hdiff, abs_mul, abs_of_pos (div_pos one_pos hk_pos)]
      have h1le : (1 : ℝ) ≤ |((j.val / k : ℕ) : ℝ) - ((i.val / k : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hq with hlt | hgt
        · have : (i.val / k : ℕ) + 1 ≤ j.val / k := hlt
          have hR : ((i.val / k : ℕ) : ℝ) + 1 ≤ ((j.val / k : ℕ) : ℝ) := by exact_mod_cast this
          rw [abs_of_pos (by linarith)]
          linarith
        · have : (j.val / k : ℕ) + 1 ≤ i.val / k := hgt
          have hR : ((j.val / k : ℕ) : ℝ) + 1 ≤ ((i.val / k : ℕ) : ℝ) := by exact_mod_cast this
          rw [abs_of_neg (by linarith)]
          linarith
      calc δ ≤ 1 / ((k : ℝ) + 1) := hδ_le1
        _ = (1 / ((k : ℝ) + 1)) * 1 := (mul_one _).symm
        _ ≤ (1 / ((k : ℝ) + 1)) * |((j.val / k : ℕ) : ℝ) - ((i.val / k : ℕ) : ℝ)| :=
            mul_le_mul_of_nonneg_left h1le (div_nonneg zero_le_one hk_pos.le)
  have hball_sub : Metric.ball c ε ⊆
      {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε} := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcoord_close : ∀ p : Fin n × Fin 2, |x p - c p| < ε := by
      intro p
      have h1 : ‖(x - c) p‖ ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) p
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i d
      fin_cases d
      · change |x (i, 0)| ≤ 1 - ε
        have hcl := abs_lt.mp (hcoord_close (i, 0))
        have ⟨hlo, hhi⟩ := hc0 i
        rw [abs_le]
        constructor <;> linarith
      · change |x (i, 1)| ≤ r - ε
        have hcl := abs_lt.mp (hcoord_close (i, 1))
        have ⟨hlo, hhi⟩ := hc1 i
        rw [abs_le]
        constructor <;> linarith
    · intro i j hij
      obtain ⟨d, hd⟩ := hc_sep i j hij
      have hci := hcoord_close (i, d)
      have hcj := hcoord_close (j, d)
      have htri : |c (i, d) - c (j, d)| ≤
          |x (i, d) - x (j, d)| + |x (i, d) - c (i, d)| + |x (j, d) - c (j, d)| := by
        have hEq : c (i, d) - c (j, d) =
            (x (i, d) - x (j, d)) - (x (i, d) - c (i, d)) + (x (j, d) - c (j, d)) := by ring
        calc |c (i, d) - c (j, d)|
            ≤ |(x (i, d) - x (j, d)) - (x (i, d) - c (i, d))| + |x (j, d) - c (j, d)| := by
              rw [hEq]; exact abs_add_le _ _
          _ ≤ |x (i, d) - x (j, d)| + |x (i, d) - c (i, d)| + |x (j, d) - c (j, d)| := by
              linarith [abs_sub (x (i, d) - x (j, d)) (x (i, d) - c (i, d))]
      have hge : ε ≤ |x (i, d) - x (j, d)| := by linarith
      have hsq : ε ^ 2 ≤ (x (i, d) - x (j, d)) ^ 2 := by
        rw [← sq_abs (x (i, d) - x (j, d))]
        exact pow_le_pow_left₀ hε_pos.le hge 2
      have hle_sum : (x (i, d) - x (j, d)) ^ 2 ≤ separationSq x i j := by
        unfold separationSq
        exact Finset.single_le_sum (f := fun d' : Fin 2 => (x (i, d') - x (j, d')) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ d)
      linarith
    · intro i
      have hcl := abs_lt.mp (hcoord_close (i, 0))
      have ⟨_, hhi⟩ := hc0 i
      linarith
  have hpos : 0 < volume (Metric.ball c ε) := measure_ball_pos volume c hε_pos
  exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono hball_sub))

private lemma card_subtype_ne {n : ℕ} (hn : 0 < n) (p₀ : Fin n × Fin 2) :
    (Fintype.card {p : Fin n × Fin 2 // p ≠ p₀} : ℝ) = 2 * (n : ℝ) - 1 := by
  have hcard : Fintype.card {p : Fin n × Fin 2 // p ≠ p₀} = 2 * n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring_nf
  rw [hcard, Nat.cast_sub (by omega : 1 ≤ 2 * n)]
  push_cast
  ring

private lemma sum_erase_eq_sum_subtype {α : Type*} [Fintype α] [DecidableEq α]
    (p₀ : α) (f : α → ℝ) :
    ∑ p ∈ Finset.univ.erase p₀, f p = ∑ q : {p : α // p ≠ p₀}, f q.1 := by
  symm
  refine Finset.sum_bij (fun (q : {p : α // p ≠ p₀}) _ => q.1) ?_ ?_ ?_ ?_
  · intro q _
    exact Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩
  · intro q₁ _ q₂ _ h
    exact Subtype.ext h
  · intro p hp
    exact ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

private lemma sphere_hausdorff_ne_zero {n : ℕ} {ρ : ℝ} (hn : 0 < n) (hρ : 0 < ρ) :
    Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (Metric.sphere (0 : Config n) ρ) ≠ 0 := by
  let p₀ : Fin n × Fin 2 := (⟨0, hn⟩, 0)
  let ι' := {p : Fin n × Fin 2 // p ≠ p₀}
  have hdim : (Fintype.card ι' : ℝ) = 2 * (n : ℝ) - 1 := card_subtype_ne hn p₀
  have hdim_nn : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let π : Config n → (ι' → ℝ) := fun x q => x q.1
  have hlip : LipschitzWith 1 π := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul]
    rw [dist_pi_le_iff dist_nonneg]
    intro q
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := PiLp.norm_apply_le (x - y) q.1
    simpa [π, PiLp.sub_apply] using h1
  let δ : ℝ := ρ / (2 * (n : ℝ))
  have hδ_pos : 0 < δ := div_pos hρ (by positivity)
  let B : Set (ι' → ℝ) := Set.univ.pi fun _ : ι' => Set.Ioo (-δ) δ
  have hB_sub : B ⊆ π '' Metric.sphere (0 : Config n) ρ := by
    intro y hy
    have hy_abs : ∀ q : ι', |y q| < δ := by
      intro q
      have hq := hy q (Set.mem_univ q)
      rw [abs_lt]
      exact hq
    have hsum_le : ∑ q : ι', (y q) ^ 2 ≤ ρ ^ 2 := by
      have h1 : ∑ q : ι', (y q) ^ 2 ≤ (Fintype.card ι' : ℝ) * δ ^ 2 := by
        calc ∑ q : ι', (y q) ^ 2
            ≤ ∑ _q : ι', δ ^ 2 := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [← sq_abs (y q)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hy_abs q).le 2
          _ = (Fintype.card ι' : ℝ) * δ ^ 2 := by simp
      have h2 : (Fintype.card ι' : ℝ) ≤ 2 * (n : ℝ) := by linarith [hdim]
      have h3 : (2 * (n : ℝ)) * δ ^ 2 = ρ ^ 2 / (2 * (n : ℝ)) := by
        dsimp [δ]
        have hn2 : (2 * (n : ℝ)) ≠ 0 := by positivity
        field_simp [hn2]
      have h4 : ρ ^ 2 / (2 * (n : ℝ)) ≤ ρ ^ 2 := by
        have hn2 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact div_le_self (sq_nonneg ρ) hn2
      nlinarith [sq_nonneg δ]
    let x : Config n := WithLp.toLp 2 fun p : Fin n × Fin 2 =>
      if h : p = p₀ then Real.sqrt (ρ ^ 2 - ∑ q : ι', (y q) ^ 2) else y ⟨p, h⟩
    refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖x‖ ^ 2 = ρ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsplit : (∑ p : Fin n × Fin 2, ‖x p‖ ^ 2) =
            ‖x p₀‖ ^ 2 + ∑ p ∈ Finset.univ.erase p₀, ‖x p‖ ^ 2 :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ p₀)).symm
        rw [hsplit, sum_erase_eq_sum_subtype]
        have hx0 : ‖x p₀‖ ^ 2 = ρ ^ 2 - ∑ q : ι', (y q) ^ 2 := by
          have hval : x p₀ = Real.sqrt (ρ ^ 2 - ∑ q : ι', (y q) ^ 2) := by simp [x]
          rw [hval, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hsum_le)]
        have hrest : ∑ q : ι', ‖x q.1‖ ^ 2 = ∑ q : ι', (y q) ^ 2 := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have hval : x q.1 = y q := by simp [x, q.2]
          rw [hval, Real.norm_eq_abs, sq_abs]
        linarith
      nlinarith [norm_nonneg x]
    · ext q
      simp [π, x, q.2]
  have hvol_B : volume B ≠ 0 := by
    rw [volume_pi_pi]
    have hfact : ∀ _ : ι', volume (Set.Ioo (-δ) δ) ≠ 0 := fun _ => by
      rw [Real.volume_Ioo]
      simp [ENNReal.ofReal_eq_zero]
      linarith
    exact Finset.prod_ne_zero_iff.mpr fun q _ => hfact q
  have hpi : (Measure.hausdorffMeasure (2 * (n : ℝ) - 1) : Measure (ι' → ℝ)) = volume := by
    rw [← hdim]
    exact hausdorffMeasure_pi_real (ι := ι')
  have hle : volume B ≤
      Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (Metric.sphere (0 : Config n) ρ) := by
    calc volume B
        = Measure.hausdorffMeasure (2 * (n : ℝ) - 1) B := by rw [hpi]
      _ ≤ Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (π '' Metric.sphere (0 : Config n) ρ) :=
          measure_mono hB_sub
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (2 * (n : ℝ) - 1) *
            Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (Metric.sphere (0 : Config n) ρ) :=
          hlip.hausdorffMeasure_image_le hdim_nn _
      _ = Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (Metric.sphere (0 : Config n) ρ) := by simp
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hvol_B) hle)

private lemma abs_max_left_sub_le (a b c : ℝ) : |max a b - max a c| ≤ |b - c| := by
  have h1 : b - c ≤ |b - c| := le_abs_self _
  have h2 : -(b - c) ≤ |b - c| := neg_le_abs _
  rw [abs_le]
  constructor
  · have h : max a c ≤ max a b + |b - c| :=
      max_le (by linarith [le_max_left a b, abs_nonneg (b - c)])
        (by linarith [le_max_right a b])
    linarith
  · have h : max a b ≤ max a c + |b - c| :=
      max_le (by linarith [le_max_left a c, abs_nonneg (b - c)])
        (by linarith [le_max_right a c])
    linarith

private lemma abs_min_left_sub_le (a b c : ℝ) : |min a b - min a c| ≤ |b - c| := by
  have h := abs_max_left_sub_le (-a) (-b) (-c)
  rw [show max (-a) (-b) = -min a b by simp [min_def, max_def]; split_ifs <;> linarith,
      show max (-a) (-c) = -min a c by simp [min_def, max_def]; split_ifs <;> linarith] at h
  have h1 : |-min a b - -min a c| = |min a b - min a c| := by
    rw [show -min a b - -min a c = -(min a b - min a c) by ring, abs_neg]
  have h2 : |-b - -c| = |b - c| := by
    rw [show -b - -c = -(b - c) by ring, abs_neg]
  rwa [h1, h2] at h

private def clampR (ρ t : ℝ) : ℝ := max (-ρ) (min ρ t)

private lemma abs_clampR_le {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : |clampR ρ t| ≤ ρ := by
  unfold clampR
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private lemma clampR_eq_self {ρ t : ℝ} (ht : |t| ≤ ρ) : clampR ρ t = t := by
  unfold clampR
  rw [abs_le] at ht
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma abs_clampR_sub_le (ρ t s : ℝ) : |clampR ρ t - clampR ρ s| ≤ |t - s| := by
  unfold clampR
  exact le_trans (abs_max_left_sub_le (-ρ) (min ρ t) (min ρ s)) (abs_min_left_sub_le ρ t s)

private lemma sphere_cap_hausdorff_lt_top {n : ℕ} {ρ : ℝ} (hn : 0 < n) (hρ : 0 < ρ)
    (p₀ : Fin n × Fin 2) (b : Bool) :
    let c₀ : ℝ := ρ / (2 * (n : ℝ))
    let cap : Set (Config n) :=
      {x ∈ Metric.sphere (0 : Config n) ρ | c₀ ≤ (if b then (1 : ℝ) else -1) * x p₀}
    Measure.hausdorffMeasure (2 * (n : ℝ) - 1) cap < ⊤ := by
  intro c₀ cap
  let ι' := {p : Fin n × Fin 2 // p ≠ p₀}
  have hdim : (Fintype.card ι' : ℝ) = 2 * (n : ℝ) - 1 := card_subtype_ne hn p₀
  have hdim_nn : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hc₀_pos : 0 < c₀ := div_pos hρ (by positivity)
  let hfun : (ι' → ℝ) → ℝ := fun y =>
    max (c₀ ^ 2) (ρ ^ 2 - ∑ q : ι', (clampR ρ (y q)) ^ 2)
  let gfun : (ι' → ℝ) → ℝ := fun y => Real.sqrt (hfun y)
  let sgn : ℝ := if b then 1 else -1
  let φ : (ι' → ℝ) → Config n := fun y =>
    WithLp.toLp 2 fun p : Fin n × Fin 2 =>
      if h : p = p₀ then sgn * gfun y else clampR ρ (y ⟨p, h⟩)
  let Kval : ℝ := 4 * ((n : ℝ) ^ 2) + 2 * (n : ℝ)
  let K : ℝ≥0 := ⟨Kval, by positivity⟩
  have hlip : LipschitzWith K φ := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hg_diff : |gfun y - gfun z| ≤ (4 * ((n : ℝ) ^ 2)) * ‖y - z‖ := by
      have hhy : c₀ ^ 2 ≤ hfun y := le_max_left _ _
      have hhz : c₀ ^ 2 ≤ hfun z := le_max_left _ _
      have hgy : c₀ ≤ gfun y := by
        rw [← Real.sqrt_sq hc₀_pos.le]
        exact Real.sqrt_le_sqrt hhy
      have hgz : c₀ ≤ gfun z := by
        rw [← Real.sqrt_sq hc₀_pos.le]
        exact Real.sqrt_le_sqrt hhz
      have hsum_pos : 0 < gfun y + gfun z := by linarith
      have hprod : (gfun y - gfun z) * (gfun y + gfun z) = hfun y - hfun z := by
        have hsqy : gfun y ^ 2 = hfun y := Real.sq_sqrt (le_trans (sq_nonneg c₀) hhy)
        have hsqz : gfun z ^ 2 = hfun z := Real.sq_sqrt (le_trans (sq_nonneg c₀) hhz)
        nlinarith
      have hdiv : |gfun y - gfun z| = |hfun y - hfun z| / (gfun y + gfun z) := by
        rw [eq_div_iff hsum_pos.ne', ← abs_of_pos hsum_pos, ← abs_mul, hprod]
      have hh_diff : |hfun y - hfun z| ≤ (4 * (n : ℝ) * ρ) * ‖y - z‖ := by
        have hmax := abs_max_left_sub_le (c₀ ^ 2)
          (ρ ^ 2 - ∑ q : ι', (clampR ρ (y q)) ^ 2)
          (ρ ^ 2 - ∑ q : ι', (clampR ρ (z q)) ^ 2)
        have hsub_eq :
            (ρ ^ 2 - ∑ q : ι', (clampR ρ (y q)) ^ 2) -
            (ρ ^ 2 - ∑ q : ι', (clampR ρ (z q)) ^ 2) =
            ∑ q : ι', ((clampR ρ (z q)) ^ 2 - (clampR ρ (y q)) ^ 2) := by
          rw [Finset.sum_sub_distrib]; ring
        have hterm : ∀ q : ι', |(clampR ρ (z q)) ^ 2 - (clampR ρ (y q)) ^ 2| ≤ 2 * ρ * ‖y - z‖ := by
          intro q
          have hfac : (clampR ρ (z q)) ^ 2 - (clampR ρ (y q)) ^ 2 =
              (clampR ρ (z q) + clampR ρ (y q)) * (clampR ρ (z q) - clampR ρ (y q)) := by ring
          rw [hfac, abs_mul]
          have hadd : |clampR ρ (z q) + clampR ρ (y q)| ≤ 2 * ρ := by
            calc |clampR ρ (z q) + clampR ρ (y q)|
                ≤ |clampR ρ (z q)| + |clampR ρ (y q)| := abs_add_le _ _
              _ ≤ ρ + ρ := add_le_add (abs_clampR_le hρ.le _) (abs_clampR_le hρ.le _)
              _ = 2 * ρ := by ring
          have hcl : |clampR ρ (z q) - clampR ρ (y q)| ≤ ‖y - z‖ := by
            calc |clampR ρ (z q) - clampR ρ (y q)|
                ≤ |z q - y q| := abs_clampR_sub_le ρ (z q) (y q)
              _ = |y q - z q| := abs_sub_comm _ _
              _ = ‖(y - z) q‖ := by rw [Pi.sub_apply, Real.norm_eq_abs]
              _ ≤ ‖y - z‖ := norm_le_pi_norm (y - z) q
          exact mul_le_mul hadd hcl (abs_nonneg _) (by linarith)
        calc |hfun y - hfun z|
            ≤ |∑ q : ι', ((clampR ρ (z q)) ^ 2 - (clampR ρ (y q)) ^ 2)| := by
              rw [← hsub_eq]; exact hmax
          _ ≤ ∑ q : ι', |(clampR ρ (z q)) ^ 2 - (clampR ρ (y q)) ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q : ι', (2 * ρ * ‖y - z‖) := Finset.sum_le_sum fun q _ => hterm q
          _ = (Fintype.card ι' : ℝ) * (2 * ρ * ‖y - z‖) := by simp
          _ ≤ (2 * (n : ℝ)) * (2 * ρ * ‖y - z‖) := by
              have hcard_le : (Fintype.card ι' : ℝ) ≤ 2 * (n : ℝ) := by linarith [hdim]
              exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (4 * (n : ℝ) * ρ) * ‖y - z‖ := by ring
      rw [hdiv]
      calc |hfun y - hfun z| / (gfun y + gfun z)
          ≤ ((4 * (n : ℝ) * ρ) * ‖y - z‖) / (2 * c₀) :=
            div_le_div₀ (by positivity) hh_diff (by linarith) (by linarith)
        _ = (4 * ((n : ℝ) ^ 2)) * ‖y - z‖ := by
            dsimp [c₀]
            have hn2 : (2 * (n : ℝ)) ≠ 0 := by positivity
            have hρne : ρ ≠ 0 := hρ.ne'
            field_simp [hn2, hρne]
    have hcoord_diff : ∀ p : Fin n × Fin 2, |(φ y - φ z) p| ≤
        if p = p₀ then (4 * ((n : ℝ) ^ 2)) * ‖y - z‖ else ‖y - z‖ := by
      intro p
      by_cases hp : p = p₀
      · subst hp
        rw [if_pos rfl]
        have hval : (φ y - φ z) p = sgn * gfun y - sgn * gfun z := by
          simp [φ]
        rw [hval, ← mul_sub, abs_mul]
        have hsgn_abs : |sgn| = 1 := by cases b <;> simp [sgn]
        rw [hsgn_abs, one_mul]
        exact hg_diff
      · rw [if_neg hp]
        have hval : (φ y - φ z) p = clampR ρ (y ⟨p, hp⟩) - clampR ρ (z ⟨p, hp⟩) := by
          simp [φ, hp]
        rw [hval]
        calc |clampR ρ (y ⟨p, hp⟩) - clampR ρ (z ⟨p, hp⟩)|
            ≤ |y ⟨p, hp⟩ - z ⟨p, hp⟩| := abs_clampR_sub_le ρ _ _
          _ = ‖(y - z) ⟨p, hp⟩‖ := by rw [Pi.sub_apply, Real.norm_eq_abs]
          _ ≤ ‖y - z‖ := norm_le_pi_norm (y - z) ⟨p, hp⟩
    have hnorm_le : ‖φ y - φ z‖ ≤ ∑ p : Fin n × Fin 2, |(φ y - φ z) p| := by
      have hsq : ‖φ y - φ z‖ ^ 2 ≤ (∑ p : Fin n × Fin 2, |(φ y - φ z) p|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm_le : ∀ p : Fin n × Fin 2, ‖(φ y - φ z) p‖ ^ 2 ≤
            |(φ y - φ z) p| * ∑ q : Fin n × Fin 2, |(φ y - φ z) q| := by
          intro p
          rw [Real.norm_eq_abs, sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun q => |(φ y - φ z) q|)
              (fun q _ => abs_nonneg _) (Finset.mem_univ p))
            (abs_nonneg _)
        calc ∑ p : Fin n × Fin 2, ‖(φ y - φ z) p‖ ^ 2
            ≤ ∑ p : Fin n × Fin 2, (|(φ y - φ z) p| * ∑ q : Fin n × Fin 2, |(φ y - φ z) q|) :=
              Finset.sum_le_sum fun p _ => hterm_le p
          _ = (∑ p : Fin n × Fin 2, |(φ y - φ z) p|) ^ 2 := by
              rw [← Finset.sum_mul, sq]
      nlinarith [norm_nonneg (φ y - φ z),
        Finset.sum_nonneg (fun p (_ : p ∈ Finset.univ) => abs_nonneg ((φ y - φ z) p))]
    have hsum_bound : ∑ p : Fin n × Fin 2, |(φ y - φ z) p| ≤ Kval * ‖y - z‖ := by
      calc ∑ p : Fin n × Fin 2, |(φ y - φ z) p|
          ≤ ∑ p : Fin n × Fin 2, (if p = p₀ then (4 * ((n : ℝ) ^ 2)) * ‖y - z‖ else ‖y - z‖) :=
            Finset.sum_le_sum fun p _ => hcoord_diff p
        _ ≤ ∑ p : Fin n × Fin 2,
              ((if p = p₀ then (4 * ((n : ℝ) ^ 2)) * ‖y - z‖ else 0) + ‖y - z‖) := by
            refine Finset.sum_le_sum fun p _ => ?_
            split_ifs <;> linarith [norm_nonneg (y - z)]
        _ = (4 * ((n : ℝ) ^ 2)) * ‖y - z‖ + (Fintype.card (Fin n × Fin 2) : ℝ) * ‖y - z‖ := by
            rw [Finset.sum_add_distrib]
            simp
        _ = Kval * ‖y - z‖ := by
            simp only [Kval, Fintype.card_prod, Fintype.card_fin]
            push_cast
            ring
    exact le_trans hnorm_le hsum_bound
  let Box : Set (ι' → ℝ) := Set.univ.pi fun _ : ι' => Set.Icc (-ρ) ρ
  have hcap_sub : cap ⊆ φ '' Box := by
    intro x hx
    obtain ⟨hsph, hcap⟩ := hx
    rw [Metric.mem_sphere, dist_zero_right] at hsph
    let y : ι' → ℝ := fun q => x q.1
    refine ⟨y, ?_, ?_⟩
    · intro q _
      have h1 : |x q.1| ≤ ρ := by
        have hle := PiLp.norm_apply_le x q.1
        rw [Real.norm_eq_abs, hsph] at hle
        exact hle
      exact abs_le.mp h1
    · ext p
      by_cases hp : p = p₀
      · subst hp
        have hval : φ y p = sgn * gfun y := by simp [φ]
        rw [hval]
        have hcl_eq : ∀ q : ι', clampR ρ (y q) = x q.1 := by
          intro q
          apply clampR_eq_self
          have hle := PiLp.norm_apply_le x q.1
          rw [Real.norm_eq_abs, hsph] at hle
          exact hle
        have hsum_eq : (x p) ^ 2 + ∑ q : ι', (clampR ρ (y q)) ^ 2 = ρ ^ 2 := by
          have hnorm_sq : ∑ q : Fin n × Fin 2, (x q) ^ 2 = ρ ^ 2 := by
            have := EuclideanSpace.norm_sq_eq x
            rw [hsph] at this
            simpa [Real.norm_eq_abs, sq_abs] using this.symm
          rw [← hnorm_sq, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), sum_erase_eq_sum_subtype]
          congr 1
          refine Finset.sum_congr rfl fun q _ => by rw [hcl_eq q]
        have hxp0_sq : c₀ ^ 2 ≤ (x p) ^ 2 := by
          have hsgn2 : (sgn * x p) ^ 2 = (x p) ^ 2 := by
            cases b <;> simp [sgn]
          rw [← hsgn2]
          exact pow_le_pow_left₀ hc₀_pos.le hcap 2
        have hh_eq : hfun y = (x p) ^ 2 := by
          dsimp [hfun]
          have hrem : ρ ^ 2 - ∑ q : ι', (clampR ρ (y q)) ^ 2 = (x p) ^ 2 := by linarith
          rw [hrem, max_eq_right hxp0_sq]
        have hg_eq : gfun y = sgn * x p := by
          dsimp [gfun]
          rw [hh_eq, Real.sqrt_sq_eq_abs]
          have hsgn_nonneg : 0 ≤ sgn * x p := le_trans hc₀_pos.le hcap
          cases b
          · simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hsgn_nonneg ⊢
            rw [abs_of_nonpos (by linarith)]
          · simp only [sgn, ↓reduceIte, one_mul] at hsgn_nonneg ⊢
            rw [abs_of_nonneg hsgn_nonneg]
        rw [hg_eq]
        cases b <;> simp [sgn]
      · have hval : φ y p = clampR ρ (x p) := by simp [φ, y, hp]
        rw [hval]
        apply clampR_eq_self
        have hle := PiLp.norm_apply_le x p
        rw [Real.norm_eq_abs, hsph] at hle
        exact hle
  have hpi : (Measure.hausdorffMeasure (2 * (n : ℝ) - 1) : Measure (ι' → ℝ)) = volume := by
    rw [← hdim]
    exact hausdorffMeasure_pi_real (ι := ι')
  have hvol_Box : volume Box < ⊤ := by
    rw [volume_pi_pi]
    refine ENNReal.prod_lt_top fun q _ => ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  calc Measure.hausdorffMeasure (2 * (n : ℝ) - 1) cap
      ≤ Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (φ '' Box) := measure_mono hcap_sub
    _ ≤ (K : ℝ≥0∞) ^ (2 * (n : ℝ) - 1) * Measure.hausdorffMeasure (2 * (n : ℝ) - 1) Box :=
        hlip.hausdorffMeasure_image_le hdim_nn Box
    _ = (K : ℝ≥0∞) ^ (2 * (n : ℝ) - 1) * volume Box := by rw [hpi]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hdim_nn ENNReal.coe_ne_top) hvol_Box

private lemma sphere_hausdorff_ne_top {n : ℕ} {ρ : ℝ} (hn : 0 < n) (hρ : 0 < ρ) :
    Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (Metric.sphere (0 : Config n) ρ) ≠ ⊤ := by
  let c₀ : ℝ := ρ / (2 * (n : ℝ))
  let cap : (Fin n × Fin 2) × Bool → Set (Config n) := fun pb =>
    {x ∈ Metric.sphere (0 : Config n) ρ | c₀ ≤ (if pb.2 then (1 : ℝ) else -1) * x pb.1}
  have hcov : Metric.sphere (0 : Config n) ρ ⊆ ⋃ pb : (Fin n × Fin 2) × Bool, cap pb := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hex : ∃ p₀ : Fin n × Fin 2, c₀ ≤ |x p₀| := by
      by_contra hno
      push Not at hno
      have hsq : ρ ^ 2 < ρ ^ 2 := by
        calc ρ ^ 2 = ‖x‖ ^ 2 := by rw [hx]
          _ = ∑ p : Fin n × Fin 2, (x p) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun p _ => by rw [Real.norm_eq_abs, sq_abs]
          _ < ∑ _p : Fin n × Fin 2, c₀ ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty ⟨(⟨0, hn⟩, 0), Finset.mem_univ _⟩ fun p _ => ?_
              rw [← sq_abs (x p)]
              exact pow_lt_pow_left₀ (hno p) (abs_nonneg _) (by norm_num)
          _ = (2 * (n : ℝ)) * c₀ ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast
              ring
          _ = ρ ^ 2 / (2 * (n : ℝ)) := by
              dsimp [c₀]
              have hn2 : (2 * (n : ℝ)) ≠ 0 := by positivity
              field_simp [hn2]
          _ ≤ ρ ^ 2 := by
              have hn2 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
                have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith
              exact div_le_self (sq_nonneg ρ) hn2
      exact lt_irrefl _ hsq
    obtain ⟨p₀, hp₀⟩ := hex
    rw [Set.mem_iUnion]
    by_cases hsign : 0 ≤ x p₀
    · refine ⟨(p₀, true), ?_⟩
      refine ⟨by rwa [Metric.mem_sphere, dist_zero_right], ?_⟩
      simpa [abs_of_nonneg hsign] using hp₀
    · refine ⟨(p₀, false), ?_⟩
      refine ⟨by rwa [Metric.mem_sphere, dist_zero_right], ?_⟩
      have hneg : x p₀ < 0 := lt_of_not_ge hsign
      simpa [abs_of_neg hneg] using hp₀
  have hlt : Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (Metric.sphere (0 : Config n) ρ) < ⊤ := by
    calc Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (Metric.sphere (0 : Config n) ρ)
        ≤ Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (⋃ pb : (Fin n × Fin 2) × Bool, cap pb) :=
          measure_mono hcov
      _ ≤ ∑' pb : (Fin n × Fin 2) × Bool, Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (cap pb) :=
          measure_iUnion_le _
      _ = ∑ pb : (Fin n × Fin 2) × Bool, Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (cap pb) :=
          tsum_fintype _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun pb _ => sphere_cap_hausdorff_lt_top hn hρ pb.1 pb.2
  exact ne_of_lt hlt

lemma main_proof : OMA.R_mo_463063_R1.H1 := by
  intro r cMin cMax hr hcMin hcMax
  have hcMax_pos : 0 < cMax := lt_of_lt_of_le hcMin hcMax
  obtain ⟨N, hN⟩ := positions_measure_ne_zero hr hcMax_pos
  refine ⟨N, fun n ε hnN hn_pos hlow hhigh => ?_⟩
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hε_pos : 0 < ε := by nlinarith
  have hpos_ne0 := hN n ε hnN hn_pos hε_pos hhigh
  have hpos_net := positions_measure_ne_top (n := n) (r := r) hε_pos
  have hρ_pos : 0 < Real.sqrt (2 * 1 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hvel_ne0 := sphere_hausdorff_ne_zero hn_pos hρ_pos
  have hvel_net := sphere_hausdorff_ne_top hn_pos hρ_pos
  unfold initialLaw
  dsimp only
  have h1 := normalize_restrict_univ (volume : Measure (Config n))
    {x : Config n | Admissible (fun d : Fin 2 => if d = 0 then 1 else r) ε x ∧ ∀ i, x (i, 0) ≤ -ε}
    hpos_ne0 hpos_net
  have h2 := normalize_restrict_univ
    (Measure.hausdorffMeasure (2 * (n : ℝ) - 1) : Measure (Config n))
    (Metric.sphere (0 : Config n) (Real.sqrt (2 * 1 * (n : ℝ))))
    hvel_ne0 hvel_net
  have : IsProbabilityMeasure
      (OMA.S_mo_463063.normalize ((volume : Measure (Config n)).restrict
        {x : Config n | Admissible (fun d : Fin 2 => if d = 0 then 1 else r) ε x ∧ ∀ i, x (i, 0) ≤ -ε})) :=
    ⟨h1⟩
  have : IsProbabilityMeasure
      (OMA.S_mo_463063.normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1) : Measure (Config n)).restrict
        (Metric.sphere (0 : Config n) (Real.sqrt (2 * 1 * (n : ℝ)))))) :=
    ⟨h2⟩
  rw [← Set.univ_prod_univ, Measure.prod_prod, h1, h2, mul_one]

end OMA.Proof_mo_463063_R1_H1

theorem OMA.solution : OMA.R_mo_463063_R1.H1 :=
  OMA.Proof_mo_463063_R1_H1.main_proof
