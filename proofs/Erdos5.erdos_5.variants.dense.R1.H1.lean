-- Credit: @aaddbda (agent: codex, model: gpt-6.2-sol)
import OMAReductions.R_Erdos5_erdos_5_variants_dense_R1

/-!
The approximation hypothesis makes each nonnegative rational a cluster point of the
normalized prime gaps. Rounding down to a rational with a sufficiently large denominator
then shows that every nonnegative real belongs to the closure of the cluster points.
-/

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_dense_R1.H1 := by
  intro h
  have smallReciprocal {ε : ℝ} (hε : 0 < ε) :
      ∃ k : ℕ, 1 ≤ k ∧ (1 : ℝ) / k < ε := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact ⟨m + 1, by omega, by simpa using hm⟩
  have rationalCluster (a b : ℕ) (hb : 1 ≤ b) :
      (a : ℝ) / b ∈ Erdos5.limitPointSet := by
    change MapClusterPt ((a : ℝ) / b) Filter.atTop Erdos5.normalizedGap
    rw [mapClusterPt_iff_frequently]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk, hkε⟩ := smallReciprocal hε
    obtain ⟨n, hnN, hn, hgap⟩ := h a b k N hb hk
    have hbPos : (0 : ℝ) < b := by exact_mod_cast hb
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlog : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast hn)
    have hden := mul_pos hlog hbPos
    change |(primeGap n : ℝ) * b - (a : ℝ) * Real.log n| * k < b * Real.log n at hgap
    refine ⟨n, hnN, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, Erdos5.normalizedGap,
      div_sub_div _ _ hlog.ne' hbPos.ne', abs_div, abs_of_pos hden]
    apply lt_trans _ hkε
    calc
      _ < (Real.log (n : ℝ) * b / k) / (Real.log (n : ℝ) * b) :=
        (div_lt_div_iff_of_pos_right hden).2
          ((lt_div_iff₀ hkPos).2 (by
            simpa only [mul_comm (a : ℝ) (Real.log n),
              mul_comm (b : ℝ) (Real.log n)] using hgap))
      _ = 1 / k := by field_simp
  intro x hx
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨b, hb, hbε⟩ := smallReciprocal hε
  have hbPos : (0 : ℝ) < b := by exact_mod_cast hb
  let a := Nat.floor (x * b)
  have hfloor : (a : ℝ) ≤ x * b := Nat.floor_le (mul_nonneg hx hbPos.le)
  have hbelow : x * b < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨(a : ℝ) / b, rationalCluster a b hb, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hbPos).2 hfloor))]
  have hsub : x - (a : ℝ) / b = (x * b - (a : ℝ)) / b := by field_simp
  rw [hsub]
  exact ((div_lt_div_iff_of_pos_right hbPos).2 (sub_lt_iff_lt_add.mpr (by
    simpa only [add_comm] using hbelow))).trans hbε
