import OMAStatements.S_mo_507293
import Mathlib

open OMA.S_mo_507293

private lemma inner_line_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : ‖a‖ = s * ‖b‖) (h2 : ‖b - a‖ = (1 - s) * ‖b‖) : a = s • b := by
  have hnorm_sq : ‖a - s • b‖ ^ 2 = 0 := by
    have hba : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * inner ℝ b a + ‖a‖ ^ 2 := by
      rw [norm_sub_sq_real]
    have h1s : ‖a‖ ^ 2 = s ^ 2 * ‖b‖ ^ 2 := by rw [h1, mul_pow]
    have h2s : ‖b - a‖ ^ 2 = (1 - s) ^ 2 * ‖b‖ ^ 2 := by rw [h2, mul_pow]
    have hinner : inner ℝ b a = s * ‖b‖ ^ 2 := by linarith
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm b a, hinner, h1s,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, mul_pow]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

theorem OMA.solution : type_of% @OMA.S_mo_507293.main := by
  refine ⟨?_, ?_⟩
  · -- (1) Lipschitz straight-line contraction on closed ball B(x_0, r)
    intro E _ _ x₀ r hr
    refine ⟨?_, fun y => by simp [straightHomotopy], fun y => by simp [straightHomotopy], ?_⟩
    · intro t ht y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      have hdiff : straightHomotopy x₀ t y - x₀ = (1 - t) • (y - x₀) := by
        unfold straightHomotopy; module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      nlinarith [ht.1, ht.2, norm_nonneg (y - x₀)]
    · intro t₁ ht₁ t₂ ht₂ y₁ hy₁ y₂ hy₂
      rw [Metric.mem_closedBall, dist_eq_norm] at hy₁ hy₂
      have hdiff : straightHomotopy x₀ t₁ y₁ - straightHomotopy x₀ t₂ y₂ =
          (t₂ - t₁) • (y₂ - x₀) + (1 - t₁) • (y₁ - y₂) := by
        unfold straightHomotopy; module
      rw [hdiff]
      calc ‖(t₂ - t₁) • (y₂ - x₀) + (1 - t₁) • (y₁ - y₂)‖
          ≤ ‖(t₂ - t₁) • (y₂ - x₀)‖ + ‖(1 - t₁) • (y₁ - y₂)‖ := norm_add_le _ _
        _ = |t₂ - t₁| * ‖y₂ - x₀‖ + |1 - t₁| * ‖y₁ - y₂‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ |t₁ - t₂| * r + 1 * ‖y₁ - y₂‖ := by
            rw [abs_sub_comm t₂ t₁, abs_of_nonneg (show 0 ≤ 1 - t₁ by linarith [ht₁.2])]
            gcongr
            linarith [ht₁.1]
        _ = r * |t₁ - t₂| + ‖y₁ - y₂‖ := by ring
  · -- (2) Geodesic nonbranching in inner product spaces
    intro E _ _ d γ₁ γ₂ ε hd hε0 hε1 hgeo h0 hε
    have hline : ∀ (γ : ℝ → E),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ s - γ t‖ = |s - t| * d) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γ 0 + t • (γ 1 - γ 0) := by
      intro γ hg t ht
      have h1 : ‖γ t - γ 0‖ = t * ‖γ 1 - γ 0‖ := by
        have ht0 := hg t ht 0 ⟨le_rfl, zero_le_one⟩
        have h10 := hg 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
        simp only [sub_zero, abs_of_nonneg ht.1, abs_of_nonneg zero_le_one, one_mul] at ht0 h10
        rw [ht0, h10]
      have h2 : ‖(γ 1 - γ 0) - (γ t - γ 0)‖ = (1 - t) * ‖γ 1 - γ 0‖ := by
        rw [show (γ 1 - γ 0) - (γ t - γ 0) = γ 1 - γ t by abel]
        have h1t := hg 1 ⟨zero_le_one, le_rfl⟩ t ht
        have h10 := hg 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
        rw [abs_of_nonneg (by linarith [ht.2])] at h1t
        simp only [sub_zero, abs_of_nonneg zero_le_one, one_mul] at h10
        rw [h1t, h10]
      have heq := inner_line_eq (γ t - γ 0) (γ 1 - γ 0) t ht.1 ht.2 h1 h2
      calc γ t = γ 0 + (γ t - γ 0) := by abel
        _ = γ 0 + t • (γ 1 - γ 0) := by rw [heq]
    have hl1 := hline γ₁ (fun s hs t ht => (hgeo s hs t ht).1)
    have hl2 := hline γ₂ (fun s hs t ht => (hgeo s hs t ht).2)
    have h1_eq : γ₁ 1 = γ₂ 1 := by
      have he1 := hl1 ε ⟨hε0.le, hε1⟩
      have he2 := hl2 ε ⟨hε0.le, hε1⟩
      rw [hε, h0] at he1
      have hsm : ε • (γ₁ 1 - γ₂ 0) = ε • (γ₂ 1 - γ₂ 0) := by
        have := he1.symm.trans he2
        exact add_left_cancel this
      have hsub := smul_right_injective E hε0.ne' hsm
      exact sub_left_inj.mp hsub
    intro t ht
    rw [hl1 t ht, hl2 t ht, h0, h1_eq]
