import OMAReductions.R_oeis_a269513_R1
import Mathlib

/-!
# A drift and dispersion criterion for record gaps in 5 mod 8

Credit: @Zihanbubu. Source: Alexei Kourbatov, https://oeis.org/A269513.
See also arXiv:1610.03340, (1)-(3), for the heuristic trend and scale.
Parent reduction: @perturbedmuffin.

Measure the signed margin below 4 log^2(q) in units of 1 + |log(q)|.
The trend motivates growing positive drift on this scale. We ask only
for bounded mean absolute deviation, without a limiting law or any
independence assumptions. Both moment estimates remain hypotheses.
An undefined predecessor contributes zero and is charged as a failure.
-/

namespace OMA.R_oeis_a269513_R1_H2_R1
open Filter Finset OMA.S_oeis_a269513
open scoped Topology

def H1 : Prop :=
  let D : ℕ → ℝ := fun k => by
    classical
    let q := endpoint k
    exact if h : ∃ p, Adjacent p q then
      (4 * Real.log q ^ 2 - ((q - h.choose : ℕ) : ℝ)) / (1 + |Real.log q|)
    else (0 : ℝ)
  let m := fun N : ℕ => (∑ k ∈ range N, D k) / (N : ℝ)
  Tendsto m atTop atTop

def H2 : Prop :=
  let D : ℕ → ℝ := fun k => by
    classical
    let q := endpoint k
    exact if h : ∃ p, Adjacent p q then
      (4 * Real.log q ^ 2 - ((q - h.choose : ℕ) : ℝ)) / (1 + |Real.log q|)
    else (0 : ℝ)
  let m := fun N : ℕ => (∑ k ∈ range N, D k) / (N : ℝ)
  ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, |D k - m N|) ≤ C * N

theorem main : H1 → H2 → OMA.R_oeis_a269513_R1.H2 := by
  classical
  intro ha hb
  let D : ℕ → ℝ := fun k => by
    classical
    let q := endpoint k
    exact if h : ∃ p, Adjacent p q then
      (4 * Real.log q ^ 2 - ((q - h.choose : ℕ) : ℝ)) / (1 + |Real.log q|)
    else (0 : ℝ)
  let m := fun N : ℕ => (∑ k ∈ range N, D k) / (N : ℝ)
  change Tendsto m atTop atTop at ha
  change ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, |D k - m N|) ≤ C * N at hb
  obtain ⟨C, hc⟩ := hb
  have hit (k : ℕ) (h : 0 < D k) : BoundedGap (endpoint k) := by
    dsimp only [D] at h
    split at h
    · rename_i e
      refine ⟨e.choose, e.choose_spec, ?_⟩
      exact sub_pos.mp ((div_pos_iff_of_pos_right (by positivity)).mp h)
    · exact (lt_irrefl _ h).elim
  let B := fun N => (range N).filter fun k => ¬ BoundedGap (endpoint k)
  have vanish : Tendsto (fun N => ((B N).card : ℝ) / N) atTop (𝓝 0) := by
    have lim : Tendsto (fun N => C / m N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun N => by positivity) ?_
    filter_upwards [hc, ha.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
      with N hC hm hn
    apply (div_le_div_iff₀ (by exact_mod_cast hn) hm).2
    calc
      ((B N).card : ℝ) * m N = ∑ _k ∈ B N, m N := by simp
      _ ≤ ∑ k ∈ B N, |D k - m N| := by
        apply sum_le_sum
        intro k hk
        have hD : D k ≤ 0 := le_of_not_gt fun h => (mem_filter.mp hk).2 (hit k h)
        exact le_trans (by linarith : m N ≤ -(D k - m N)) (neg_le_abs _)
      _ ≤ ∑ k ∈ range N, |D k - m N| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
      _ ≤ C * N := hC
  have res := tendsto_const_nhds (x := (1 : ℝ)) |>.sub vanish
  rw [sub_zero] at res
  apply res.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hc' : goodCount N + (B N).card = N := by
    unfold goodCount B
    rw [card_filter_add_card_filter_not, card_range]
  have hR : (goodCount N : ℝ) + (B N).card = N := by exact_mod_cast hc'
  have hpos : (0 : ℝ) < N := by exact_mod_cast hn
  field_simp
  linarith

end OMA.R_oeis_a269513_R1_H2_R1
