import OMAStatements.S_mo_314877
import Mathlib

namespace OMA_Helpers
open Filter Topology OMA.S_mo_314877

lemma count (q g : ℕ) : ((q : ℝ) - 1) * (projPoints q g : ℝ) = (q : ℝ) ^ g - 1 := by
  unfold projPoints
  push_cast
  exact mul_geom_sum _ _

lemma count_atTop (q : ℕ) (hq : 2 ≤ q) : Tendsto (fun g => projPoints q g) atTop atTop := by
  refine tendsto_atTop_mono (fun g => ?_) tendsto_id
  unfold projPoints
  calc g = ∑ i ∈ Finset.range g, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Nat.one_le_pow _ _ (by omega))

/-- the point probability as a function of the number of trials -/
noncomputable def pr (q n : ℕ) : ℝ := (q : ℝ) ^ 2 / (((q : ℝ) - 1) * n + 1)

lemma prob_eq (q g : ℕ) (hq : 2 ≤ q) (hg : 2 ≤ g) : pointProb q g = pr q (projPoints q g) := by
  have h0 : (q : ℝ) ≠ 0 := by positivity
  unfold pr pointProb
  rw [count]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [show 2 + m - 2 = m by omega, pow_add]
  field_simp
  ring

lemma lim (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ => (n : ℝ) * pr q n) atTop (𝓝 (poissonMean q)) := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < q - 1 := by linarith
  have h1 : Tendsto (fun n : ℕ => ((q : ℝ) - 1) * n + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hpos)
  have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1.inv_tendsto_atTop).const_mul (poissonMean q)
  rw [sub_zero, mul_one] at h3
  refine h3.congr (fun n => ?_)
  have h4 : ((q : ℝ) - 1) * n + 1 ≠ 0 := by positivity
  have h5 := hpos.ne'
  simp only [Pi.inv_apply, pr, poissonMean]
  field_simp
  ring

end OMA_Helpers

open Filter Topology OMA.S_mo_314877 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_314877.main := by
  intro q hq
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < q - 1 := by linarith
  have h0 : (q : ℝ) ≠ 0 := by positivity
  have h5 := hpos.ne'
  have hev : ∀ᶠ g in atTop, pr q (projPoints q g) = pointProb q g := by
    filter_upwards [eventually_ge_atTop 2] with g hg using (prob_eq q g hq hg).symm
  have hmean : Tendsto (fun g => (projPoints q g : ℝ) * pointProb q g) atTop
      (nhds (poissonMean q)) := by
    refine ((lim q hq).comp (count_atTop q hq)).congr' ?_
    filter_upwards [hev] with g hg
    simp only [Function.comp, hg]
  have hp0 : Tendsto (fun g => pointProb q g) atTop (nhds 0) := by
    refine ((ProbabilityTheory.tendsto_zero_of_tendsto_mul_atTop (lim q hq)).comp
      (count_atTop q hq)).congr' ?_
    filter_upwards [hev] with g hg
    simp only [Function.comp, hg]
  refine ⟨by field_simp, ⟨?_, ?_⟩, count q, ?_, ?_, hmean, ?_, ?_⟩
  · have h := (hasSum_geometric_of_lt_one (r := 1 / (q : ℝ)) (by positivity)
      (by rw [div_lt_one (by linarith)]; linarith)).mul_left (1 / (q : ℝ))
    have e1 : (fun i : ℕ => 1 / (q : ℝ) ^ (i + 1)) =
        fun i : ℕ => 1 / (q : ℝ) * (1 / (q : ℝ)) ^ i := by
      funext i
      rw [← pow_succ', one_div_pow]
    have e2 : 1 / ((q : ℝ) - 1) = 1 / (q : ℝ) * (1 - 1 / (q : ℝ))⁻¹ := by
      rw [one_sub_div h0, inv_div]
      field_simp
    rw [e1, e2]
    exact h
  · unfold poissonMean
    field_simp
    ring
  · intro g hg
    rw [prob_eq q g hq hg]
    unfold pr poissonMean
    rw [count]
    have h6 : (q : ℝ) ^ g ≠ 0 := pow_ne_zero _ h0
    have h7 := count q g
    have h8 : (projPoints q g : ℝ) = ((q : ℝ) ^ g - 1) / (q - 1) := by
      rw [← h7]; field_simp
    rw [h8, sub_add_cancel]
    field_simp
  · intro g hg
    have hp : 0 < pointProb q g := by unfold pointProb; positivity
    have hN : (0 : ℝ) < projPoints q g := by
      have h7 := count q g
      have h9 : (1 : ℝ) < (q : ℝ) ^ g := one_lt_pow₀ (by linarith) (by omega)
      by_contra hc
      nlinarith
    nlinarith [mul_pos (mul_pos hN hp) hp]
  · simpa using hmean.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hp0)
  · intro k
    refine ((ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k (lim q hq)).comp
      (count_atTop q hq)).congr' ?_
    filter_upwards [hev] with g hg
    simp only [Function.comp, hg, binomPMF]
