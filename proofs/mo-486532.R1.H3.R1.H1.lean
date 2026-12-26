-- Credit: @bigdegenenergy
import OMAReductions.R_mo_486532_R1_H3_R1

-- Credit: @longvvy

theorem OMA.solution : OMA.R_mo_486532_R1_H3_R1.H1 := by
  intro n K
  apply Set.Subset.antisymm
  · intro x hx
    have hcont : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hmem : (1 : ℝ) • x ∈ interior K.points := by simpa using hx
    have hopen : IsOpen {t : ℝ | t • x ∈ interior K.points} :=
      isOpen_interior.preimage hcont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 1 hmem
    let t := 1 + ε / 2
    have ht : 1 < t := by dsimp [t]; linarith
    have hb : t ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht)]
      dsimp [t]
      linarith
    have htx : t • x ∈ interior K.points := hball hb
    have hle : t • x ∈ K.points := interior_subset htx
    change K.gauge (t • x) ≤ 1 at hle
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [K.homogeneous, abs_of_pos ht0] at hle
    exact (mul_lt_mul_iff_right₀ ht0).mp (by rw [mul_one]; exact hle.trans_lt ht)
  · refine interior_maximal ?_ (isOpen_lt K.continuous continuous_const)
    intro x hx
    change K.gauge x < 1 at hx
    change K.gauge x ≤ 1
    exact hx.le
