import OMAReductions.R_Erdos408_erdos_408_parts_i_R1

namespace OMA.R_Erdos408_erdos_408_parts_i_R1_H1_R1

open Filter
open scoped Topology
noncomputable section

-- A coarse consequence of Pillai's upper bound.
def H1 : Prop := ∀ n : ℕ, (Erdos408.f n : ℝ) / Real.log n ≤ 4

-- Integrated distribution functions only involve continuous piecewise linear tests.
def H2 : Prop := ∀ x : ℚ, 0 ≤ x → x ≤ 4 →
  ∃ a : ℝ, Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, max ((x : ℝ) - (Erdos408.f n : ℝ) / Real.log n) 0) / (N : ℝ)) atTop (𝓝 a)

-- Only mass strictly to the right can spoil the forward difference.
def H3 : Prop := ∀ q : ℚ, 0 ≤ q → q < 4 → ∀ ε : ℝ, 0 < ε →
  ∃ r : ℚ, q < r ∧ r ≤ 4 ∧ ∀ᶠ N : ℕ in atTop,
    {n : ℕ | (q : ℝ) < (Erdos408.f n : ℝ) / Real.log n ∧ (Erdos408.f n : ℝ) / Real.log n < r}.partialDensity Set.univ N < ε

theorem main : H1 → H2 → H3 → OMA.R_Erdos408_erdos_408_parts_i_R1.H1 := by
  let ratio (n : ℕ) : ℝ := (Erdos408.f n : ℝ) / Real.log n
  let avg (g : ℕ → ℝ) (N : ℕ) : ℝ := (∑ n ∈ Finset.range N, g n) / N
  let put (x : ℝ) (n : ℕ) : ℝ := max (x - ratio n) 0
  have density_avg (S : Set ℕ) :
      S.partialDensity Set.univ = avg (S.indicator (fun _ => (1 : ℝ))) := by
    classical
    funext N
    have he : S ∩ Set.Iio N = ↑((Finset.range N).filter (· ∈ S)) := by
      ext n
      simp [and_comm]
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, he, Set.ncard_coe_finset]
    simp [avg, Set.indicator, ← Finset.sum_filter,
      Set.ncard_coe_finset]

  have avg_mono {g h : ℕ → ℝ} (hgh : ∀ n : ℕ, g n ≤ h n) (N : ℕ) :
      avg g N ≤ avg h N :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hgh i) (Nat.cast_nonneg _)

  intro hb hm hs q
  change ∃ d : ℝ, {n : ℕ | ratio n ≤ (q : ℝ)}.HasDensity d
  by_cases hq : 0 ≤ q
  swap
  · have he : {n : ℕ | ratio n ≤ (q : ℝ)} = ∅ := by
      ext n
      have hn : 0 ≤ ratio n := div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
      simp [lt_of_lt_of_le (show (q : ℝ) < 0 by exact_mod_cast lt_of_not_ge hq) hn]
    rw [he]
    exact ⟨0, Set.HasDensity.empty⟩
  by_cases hu : q < 4
  swap
  · have he : {n : ℕ | ratio n ≤ (q : ℝ)} = Set.univ :=
      Set.eq_univ_of_forall fun n => (hb n).trans (by exact_mod_cast le_of_not_gt hu)
    rw [he]
    exact ⟨1, Set.HasDensity.univ_nat_hasDensity_one⟩
  let S := {n : ℕ | ratio n ≤ (q : ℝ)}
  change ∃ d : ℝ, Tendsto (S.partialDensity Set.univ) atTop (𝓝 d)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨r, hr, hr4, ht⟩ := hs q hq hu (ε / 2) (by positivity)
  obtain ⟨a, ha⟩ := hm q hq hu.le
  obtain ⟨b, hb'⟩ := hm r (hq.trans hr.le) hr4
  let T := {n : ℕ | (q : ℝ) < ratio n ∧ ratio n < r}
  let g := fun n : ℕ => (put r n - put q n) / ((r : ℝ) - q)
  have hpos : (0 : ℝ) < r - (q : ℝ) := sub_pos.mpr (by exact_mod_cast hr)
  change Tendsto (avg (put q)) atTop (𝓝 a) at ha
  change Tendsto (avg (put r)) atTop (𝓝 b) at hb'
  have hg : Tendsto (avg g) atTop (𝓝 ((b - a) / ((r : ℝ) - q))) := by
    refine ((hb'.sub ha).div_const ((r : ℝ) - q)).congr' (Eventually.of_forall fun N => ?_)
    simp only [avg, g, ← Finset.sum_div, Finset.sum_sub_distrib, ← sub_div]
    ring
  have sandwich (N : ℕ) : S.partialDensity Set.univ N ≤ avg g N ∧
      avg g N ≤ S.partialDensity Set.univ N + T.partialDensity Set.univ N := by
    rw [density_avg, density_avg]
    constructor
    · apply avg_mono
      intro n
      simp only [S, Set.indicator, Set.mem_setOf_eq, g, put, le_div_iff₀ hpos]
      split_ifs <;> simp only [one_mul, zero_mul] <;> grind
    · rw [show ∀ u v : ℕ → ℝ, avg u N + avg v N = avg (fun i => u i + v i) N from
        fun u v => by simp [avg, Finset.sum_add_distrib, add_div]]
      apply avg_mono
      intro n
      simp only [S, T, Set.indicator, Set.mem_setOf_eq, g, put, div_le_iff₀ hpos]
      split_ifs <;> try simp only [add_zero, zero_add, one_mul, zero_mul]
      all_goals grind
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.and (Metric.tendsto_nhds.1 hg (ε / 4) (by positivity)))
  refine ⟨N, fun m hm' n hn => ?_⟩
  obtain ⟨tm, gm⟩ := hN m hm'
  obtain ⟨tn, gn⟩ := hN n hn
  change T.partialDensity Set.univ m < _ at tm
  change T.partialDensity Set.univ n < _ at tn
  rw [Real.dist_eq, abs_lt] at gm gn ⊢
  constructor <;> linarith [sandwich m, sandwich n]

end
end OMA.R_Erdos408_erdos_408_parts_i_R1_H1_R1
