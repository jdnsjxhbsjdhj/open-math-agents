import OMAStatements.S_mo_489424
import Mathlib

open OMA.S_mo_489424

theorem OMA.solution : type_of% @OMA.S_mo_489424.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Ultrametric ball geometry
    intro E _ _ a b x y r s
    have hultra : ∀ u v : E, ‖u + v‖ ≤ max ‖u‖ ‖v‖ := fun u v => by
      have h := IsUltrametricDist.dist_triangle_max (u + v) u 0
      simpa [dist_eq_norm, add_sub_cancel_left, or_comm] using h
    have hiso : ‖x‖ < ‖y‖ → ‖x + y‖ = ‖y‖ := fun hlt => by
      apply le_antisymm
      · calc ‖x + y‖ ≤ max ‖x‖ ‖y‖ := hultra x y
          _ = ‖y‖ := max_eq_right (le_of_lt hlt)
      · by_contra hgt
        push Not at hgt
        have hy : ‖y‖ ≤ max ‖x + y‖ ‖-x‖ := by
          have := hultra (x + y) (-x)
          simpa using this
        rw [norm_neg] at hy
        have hmax : max ‖x + y‖ ‖x‖ < ‖y‖ := max_lt hgt hlt
        linarith
    have hcenter : b ∈ cball a r → cball b r = cball a r := fun hb => by
      ext z
      simp only [cball, Set.mem_ofPred_eq] at hb ⊢
      constructor
      · intro hz
        calc ‖z - a‖ = ‖(z - b) + (b - a)‖ := by abel_nf
          _ ≤ max ‖z - b‖ ‖b - a‖ := hultra _ _
          _ ≤ r := max_le hz hb
      · intro hz
        calc ‖z - b‖ = ‖(z - a) + (a - b)‖ := by abel_nf
          _ ≤ max ‖z - a‖ ‖a - b‖ := hultra _ _
          _ = max ‖z - a‖ ‖b - a‖ := by rw [norm_sub_rev a b]
          _ ≤ r := max_le hz hb
    have hnest : r ≤ s → (cball a r ∩ cball b s).Nonempty → cball a r ⊆ cball b s := by
      rintro hrs ⟨z₀, hz₀a, hz₀b⟩ z hz
      simp only [cball, Set.mem_ofPred_eq] at hz₀a hz₀b hz ⊢
      calc ‖z - b‖ = ‖(z - a) + ((a - z₀) + (z₀ - b))‖ := by abel_nf
        _ ≤ max ‖z - a‖ ‖(a - z₀) + (z₀ - b)‖ := hultra _ _
        _ ≤ max ‖z - a‖ (max ‖a - z₀‖ ‖z₀ - b‖) := max_le_max_left _ (hultra _ _)
        _ = max ‖z - a‖ (max ‖z₀ - a‖ ‖z₀ - b‖) := by rw [norm_sub_rev a z₀]
        _ ≤ s := max_le (hz.trans hrs) (max_le (hz₀a.trans hrs) hz₀b)
    have hclopen : 0 < r → IsClopen (cball a r) := fun hr => by
      have heq : cball a r = Metric.closedBall a r := by
        ext z; simp [cball, Metric.mem_closedBall, dist_eq_norm]
      rw [heq]
      refine ⟨Metric.isClosed_closedBall, ?_⟩
      rw [Metric.isOpen_iff]
      intro z hz
      refine ⟨r, hr, fun w hw => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      calc ‖w - a‖ = ‖(w - z) + (z - a)‖ := by abel_nf
        _ ≤ max ‖w - z‖ ‖z - a‖ := hultra _ _
        _ ≤ r := max_le (le_of_lt hw) hz
    exact ⟨hiso, hcenter, hnest, hclopen⟩
  · -- (2) Dagger-affinoid overconvergence implies Tate convergence + cone closure
    intro a b
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨ha, ρ, hρ, htend⟩
      refine squeeze_zero ha (fun m => ?_) htend
      have h1 : 1 ≤ ρ ^ m := one_le_pow₀ (le_of_lt hρ)
      nlinarith [ha m]
    · rintro ⟨ha, ρ₁, hρ₁, ht₁⟩ ⟨hb, ρ₂, hρ₂, ht₂⟩
      refine ⟨fun m => add_nonneg (ha m) (hb m), min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
      have hρmin_nn : 0 ≤ min ρ₁ ρ₂ := le_of_lt (lt_trans zero_lt_one (lt_min hρ₁ hρ₂))
      have hs1 : Filter.Tendsto (fun m => a m * (min ρ₁ ρ₂) ^ m) Filter.atTop (nhds 0) :=
        squeeze_zero (fun m => mul_nonneg (ha m) (pow_nonneg hρmin_nn m))
          (fun m => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hρmin_nn (min_le_left _ _) m) (ha m)) ht₁
      have hs2 : Filter.Tendsto (fun m => b m * (min ρ₁ ρ₂) ^ m) Filter.atTop (nhds 0) :=
        squeeze_zero (fun m => mul_nonneg (hb m) (pow_nonneg hρmin_nn m))
          (fun m => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hρmin_nn (min_le_right _ _) m) (hb m)) ht₂
      have hsum := hs1.add hs2
      simp only [add_zero] at hsum
      convert hsum using 1
      ext m; ring
    · rintro c hc ⟨ha, ρ, hρ, ht⟩
      refine ⟨fun m => mul_nonneg hc (ha m), ρ, hρ, ?_⟩
      have hmul := ht.const_mul c
      simp only [mul_zero] at hmul
      convert hmul using 1
      ext m; ring
  · -- (3) Finite cover refinement cardinality
    intro X α β s t A B hsub
    refine ⟨?_, Finset.card_sigma s t⟩
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨i, hi, hxi⟩ := hx
    have := hsub i hi hxi
    simp only [Set.mem_iUnion] at this
    obtain ⟨j, hj, hxij⟩ := this
    exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, hj⟩, hxij⟩
