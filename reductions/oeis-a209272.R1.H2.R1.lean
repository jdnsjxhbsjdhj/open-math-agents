import OMAReductions.R_oeis_a209272_R1
import Mathlib

/-!
# A209272: clipped empirical means and a gap for the Khinchin product

Credit: @Zihanbubu. Source: Benoit Cloitre, https://oeis.org/A209272.
Separate the estimates involving the greedy sequence from a finite
telescoping certificate. Three dyadic thresholds already suffice to
exclude every geometric mean in (1, 2]. No assumption about a decimal
approximation of the Khinchin constant is used.
-/

namespace OMA.R_oeis_a209272_R1_H2_R1
open OMA.S_oeis_a209272 Filter Topology Finset

def H1 : Prop :=
  ∀ v : ℝ, 0 < v → v ≤ Real.log 2 → Real.exp v ≠ khinchin

/-- Each bounded observable has a limiting mean, with uniform bounds. -/
def H2 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ M : ℕ, 1 ≤ M → ∃ b : ℝ, η ≤ b ∧ b ≤ Real.log 2 ∧
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Icc 1 n, min (Real.log (a i)) (M : ℝ)) / n) atTop (𝓝 b)

/-- A uniform bound on the empirical second log moment. -/
def H3 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, (∑ i ∈ Icc 1 n, (Real.log (a i))^2) ≤ B * n

theorem product_gap : H1 := by
  intro v hv hv2 he
  let w (k : ℕ) := Real.logb 2 ((k:ℝ)+1)
  let f (k : ℕ) := Real.log (1 + 1 / (((k:ℝ)+1) * (k+3)))
  let g (k : ℕ) := Real.log (((k:ℝ)+1)/(k+2))
  have e : v = ∑' k : ℕ, w k * f k := Real.exp_injective he
  have hs : Summable (fun k => w k * f k) := by
    by_contra bad
    rw [tsum_eq_zero_of_not_summable bad] at e
    linarith
  have pos (k : ℕ) : 0 ≤ f k := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have lb (k d : ℕ) (h : 2^d ≤ k+1) : (d:ℝ) ≤ w k := by
    unfold w Real.logb
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h)
  have nn (k : ℕ) : 0 ≤ w k := by simpa using lb k 0 (by simp)
  have diff (k : ℕ) : f k = g (k+1) - g k := by
    unfold g f
    rw [← Real.log_div (by positivity) (by positivity)]
    push_cast
    congr 1
    field_simp
    ring
  let band (j k : ℕ) := if j ≤ k then f k else 0
  have part (j : ℕ) (hj : j ≤ 128) :
      (∑ k ∈ range 128, band j k) = g 128 - g j := by
    have filt : (range 128).filter (fun k => j ≤ k) = Ico j 128 := by
      ext k
      simp [and_comm]
    unfold band
    rw [← sum_filter, filt]
    simp_rw [diff]
    exact sum_Ico_sub g hj
  have bound (k : ℕ) : band 1 k + band 3 k + band 7 k ≤ w k * f k := by
    have aux : (if 1 ≤ k then (1:ℝ) else 0) + (if 3 ≤ k then 1 else 0) +
        (if 7 ≤ k then 1 else 0) ≤ w k := by
      by_cases c : 7 ≤ k
      · have r := lb k 3 (by norm_num; omega)
        norm_num [c, show 1 ≤ k by omega, show 3 ≤ k by omega] at r ⊢
        exact r
      by_cases b : 3 ≤ k
      · have r := lb k 2 (by norm_num; omega)
        norm_num [c, b, show 1 ≤ k by omega] at r ⊢
        exact r
      by_cases a1 : 1 ≤ k
      · have r := lb k 1 (by norm_num; omega)
        norm_num [c, b, a1] at r ⊢
        exact r
      simpa [a1,b,c] using nn k
    have r := mul_le_mul_of_nonneg_right aux (pos k)
    simpa only [add_mul, ite_mul, one_mul, zero_mul, band] using r
  have finish : g 128 - g 1 + (g 128 - g 3) + (g 128 - g 7) ≤ v := by
    rw [← part 1 (by decide), ← part 3 (by decide), ← part 7 (by decide),
      ← sum_add_distrib, ← sum_add_distrib, e]
    exact (sum_le_sum (fun k _ => bound k)).trans
      (hs.sum_le_tsum _ (fun k _ => mul_nonneg (nn k) (pos k)))
  have strict : Real.log 2 < g 128 - g 1 + (g 128 - g 3) + (g 128 - g 7) := by
    unfold g
    rw [← Real.log_div (by positivity) (by positivity),
        ← Real.log_div (by positivity) (by positivity),
        ← Real.log_div (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact (not_lt_of_ge hv2) (strict.trans_le finish)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a209272_R1.H2 := by
  intro gap clipped moments
  obtain ⟨η, hη, stats⟩ := clipped
  obtain ⟨B, hB, bound⟩ := moments
  let X (i : ℕ) := Real.log (a i)
  let Y (n : ℕ) := (∑ i ∈ Icc 1 n, X i) / (n:ℝ)
  let cap (m : ℕ) := ((m+1:ℕ):ℝ)
  let A (m n : ℕ) := (∑ i ∈ Icc 1 n, min (X i) (cap m)) / (n:ℝ)
  have stat (m : ℕ) : ∃ z : ℝ, η ≤ z ∧ z ≤ Real.log 2 ∧ Tendsto (A m) atTop (𝓝 z) :=
    stats (m+1) (by omega)
  choose b lo hi lim using stat
  have ub : BddAbove (Set.range b) := ⟨Real.log 2, by rintro _ ⟨m,rfl⟩; exact hi m⟩
  let v := sSup (Set.range b)
  have bv (m : ℕ) : b m ≤ v := le_csSup ub (Set.mem_range_self m)
  have high : v ≤ Real.log 2 :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨m,rfl⟩; exact hi m)
  refine ⟨v, gap v ((hη.trans_le (lo 0)).trans_le (bv 0)) high, ?_⟩
  change Tendsto Y atTop (𝓝 v)
  rw [Metric.tendsto_nhds]
  intro ε he
  have half : 0 < ε/2 := half_pos he
  obtain ⟨_, ⟨j,rfl⟩, near⟩ := exists_lt_of_lt_csSup (Set.range_nonempty b)
    (show v - ε/2 < sSup (Set.range b) from sub_lt_self _ half)
  obtain ⟨m, hm⟩ := exists_nat_gt (B / (ε/2))
  have hp : 0 < cap m := by unfold cap; positivity
  have small : B < ε/2 * cap m := by
    have h := (div_lt_iff₀ half).mp hm
    unfold cap
    push_cast
    linarith
  filter_upwards [eventually_gt_atTop (0:ℕ), bound,
    (lim j).eventually (Ioi_mem_nhds (sub_lt_self (b j) half)),
    (lim m).eventually (Iio_mem_nhds (lt_add_of_pos_right (b m) half))]
      with n hn hnB left right
  have np : (0:ℝ) < n := by positivity
  have left' : b j - ε/2 < A j n := left
  have right' : A m n < b m + ε/2 := right
  have below : A j n ≤ Y n :=
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => min_le_left (X i) _) np.le
  have trunc (x : ℝ) : (x - min x (cap m)) * cap m ≤ x^2 := by
    rcases le_total x (cap m) with h|h
    · rw [min_eq_left h, sub_self, zero_mul]; exact sq_nonneg _
    rw [min_eq_right h]
    nlinarith [sq_nonneg (x - cap m), mul_nonneg (sub_nonneg.mpr h) hp.le]
  have tail : Y n - A m n < ε/2 := by
    unfold Y A
    rw [← sub_div, div_lt_iff₀ np]
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [← sum_sub_distrib, sum_mul]
    refine lt_of_le_of_lt (sum_le_sum (fun i _ => trunc (X i))) ?_
    exact lt_of_le_of_lt hnB (by linarith [mul_lt_mul_of_pos_right small np])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [bv m]

end OMA.R_oeis_a209272_R1_H2_R1
