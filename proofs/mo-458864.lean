import OMAStatements.S_mo_458864
import Mathlib

open Filter Topology

namespace OMA_Helpers

lemma coeff_zero (r : ℕ) : ∀ c : ℕ → ℝ,
    Tendsto (fun t : ℝ => (∑ k ∈ Finset.range (r + 1), c k * t ^ k) / t ^ r) (𝓝[>] 0) (𝓝 0) →
    ∀ k ≤ r, c k = 0 := by
  have key : ∀ (r : ℕ) (c : ℕ → ℝ),
      Tendsto (fun t : ℝ => (∑ k ∈ Finset.range (r + 1), c k * t ^ k) / t ^ r) (𝓝[>] 0) (𝓝 0) →
      c 0 = 0 := by
    intro r c h
    have h1 : Tendsto (fun t : ℝ => t ^ r) (𝓝[>] 0) (𝓝 ((0:ℝ) ^ r)) :=
      ((continuous_pow r).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := h.mul h1
    rw [zero_mul] at h2
    have h3 : Tendsto (fun t : ℝ => ∑ k ∈ Finset.range (r + 1), c k * t ^ k) (𝓝[>] 0)
        (𝓝 (∑ k ∈ Finset.range (r + 1), c k * (0:ℝ) ^ k)) := by
      have hc : Continuous (fun t : ℝ => ∑ k ∈ Finset.range (r + 1), c k * t ^ k) := by
        fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 : ∑ k ∈ Finset.range (r + 1), c k * (0:ℝ) ^ k = c 0 := by
      rw [Finset.sum_range_succ']
      simp
    rw [h4] at h3
    refine tendsto_nhds_unique h3 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    exact div_mul_cancel₀ _ (pow_ne_zero r ht')
  induction r with
  | zero =>
    intro c h k hk
    obtain rfl : k = 0 := by omega
    exact key 0 c h
  | succ r ih =>
    intro c h k hk
    have h0 := key _ c h
    cases k with
    | zero => exact h0
    | succ k =>
      refine ih (fun j => c (j + 1)) (h.congr' ?_) k (by omega)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ne_of_gt ht
      have e : ∑ k ∈ Finset.range (r + 1 + 1), c k * t ^ k
          = (∑ k ∈ Finset.range (r + 1), c (k + 1) * t ^ k) * t := by
        rw [Finset.sum_range_succ', h0, Finset.sum_mul]
        simp [pow_succ, mul_assoc]
      rw [e, pow_succ, mul_div_mul_right _ _ ht']

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_458864.main := by
  refine ⟨fun r => ⟨fun H => ?_, fun {H K} h => ?_, fun {H K L} h1 h2 => ?_⟩, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_458864.jetEquiv]
  · unfold OMA.S_mo_458864.jetEquiv at *
    have := h.neg
    rw [neg_zero] at this
    exact this.congr fun t => by ring
  · unfold OMA.S_mo_458864.jetEquiv at *
    have := h1.add h2
    rw [add_zero] at this
    exact this.congr fun t => by ring
  · intro r a b
    unfold OMA.S_mo_458864.jetEquiv
    constructor
    · intro h k hk
      refine sub_eq_zero.mp (OMA_Helpers.coeff_zero r (fun j => a j - b j) (h.congr fun t => ?_) k hk)
      simp only [sub_mul, Finset.sum_sub_distrib]
    · intro h
      refine tendsto_const_nhds.congr fun t => ?_
      have e : ∑ k ∈ Finset.range (r + 1), a k * t ^ k
          = ∑ k ∈ Finset.range (r + 1), b k * t ^ k :=
        Finset.sum_congr rfl fun k hk => by
          rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      simp only [e, sub_self, zero_div]
  · intro f η c a hc h
    have hm : Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 (c * 0)) :=
          (continuous_const_mul c).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hc ht
    refine ((h.comp hm).const_mul (c ^ (-η))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0:ℝ) < t := ht
    have hcc : c ^ (-η) * c ^ η = 1 := by
      rw [← Real.rpow_add hc]; simp
    simp only [Function.comp]
    rw [Real.mul_rpow hc.le ht'.le]
    linear_combination (t ^ η * f (c * t)) * hcc
  · intro f g η1 η2 a b ha hb hf hg
    refine ⟨(hf.mul hg).congr' ?_, mul_ne_zero ha hb, fun hlt => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.rpow_add ht]; ring
    · have hp : 0 < η1 - η2 := sub_pos.mpr hlt
      have h0 : Tendsto (fun t : ℝ => t ^ (η1 - η2)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (η1 - η2) (Or.inr hp.le)).tendsto
        rw [Real.zero_rpow hp.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h1 := hf.add (h0.mul hg)
      rw [zero_mul, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have e : t ^ η1 = t ^ (η1 - η2) * t ^ η2 := by
        rw [← Real.rpow_add ht]; simp
      linear_combination (-g t) * e
