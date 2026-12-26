import OMAStatements.S_mo_315927

open OMA.S_mo_315927

theorem OMA.solution : type_of% @OMA.S_mo_315927.main := by
  intro V _ _ dV dE hsym hdiag
  have hsymM : (linkingMatrix dV dE).IsSymm := by
    ext v w
    simp only [Matrix.transpose_apply, linkingMatrix]
    by_cases h : v = w
    · subst h; simp
    · have h' : w ≠ v := Ne.symm h
      simp [h, h', hsym w v]
  have hrow : ∀ v : V, ∑ w : V, linkingMatrix dV dE v w = dV v := by
    intro v
    have hsplit : ∀ w : V,
        linkingMatrix dV dE v w = (if v = w then framing dV dE v else 0) - dE v w := by
      intro w
      simp only [linkingMatrix]
      split_ifs with h
      · subst h; simp [hdiag]
      · ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
    simp [framing]
  have hquad : ∀ x : V → ℝ,
      2 * (∑ v : V, ∑ w : V, (linkingMatrix dV dE v w : ℝ) * x v * x w) =
      2 * (∑ v : V, (dV v : ℝ) * (x v) ^ 2) +
      ∑ v : V, ∑ w : V, (dE v w : ℝ) * (x v - x w) ^ 2 := by
    intro x
    have hlhs : ∀ v w : V,
        (linkingMatrix dV dE v w : ℝ) * x v * x w =
        (if v = w then (framing dV dE v : ℝ) * (x v) ^ 2 else 0) -
        (dE v w : ℝ) * x v * x w := by
      intro v w
      simp only [linkingMatrix]
      split_ifs with h
      · subst h; simp [hdiag]; ring
      · push_cast; ring
    have hL : ∑ v : V, ∑ w : V, (linkingMatrix dV dE v w : ℝ) * x v * x w =
        (∑ v : V, (dV v : ℝ) * (x v) ^ 2) +
        (∑ v : V, ∑ w : V, (dE v w : ℝ) * (x v) ^ 2) -
        ∑ v : V, ∑ w : V, (dE v w : ℝ) * x v * x w := by
      simp_rw [hlhs, Finset.sum_sub_distrib]
      simp [framing, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have hswap : ∑ v : V, ∑ w : V, (dE v w : ℝ) * (x w) ^ 2 =
        ∑ v : V, ∑ w : V, (dE v w : ℝ) * (x v) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hsym w v]
    have hR : ∑ v : V, ∑ w : V, (dE v w : ℝ) * (x v - x w) ^ 2 =
        (∑ v : V, ∑ w : V, (dE v w : ℝ) * (x v) ^ 2) -
        2 * (∑ v : V, ∑ w : V, (dE v w : ℝ) * x v * x w) +
        (∑ v : V, ∑ w : V, (dE v w : ℝ) * (x w) ^ 2) := by
      calc ∑ v : V, ∑ w : V, (dE v w : ℝ) * (x v - x w) ^ 2
          = ∑ v : V, ∑ w : V, ((dE v w : ℝ) * (x v) ^ 2 - 2 * ((dE v w : ℝ) * x v * x w) +
              (dE v w : ℝ) * (x w) ^ 2) := by
                refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
        _ = (∑ v : V, ∑ w : V, (dE v w : ℝ) * (x v) ^ 2) -
            2 * (∑ v : V, ∑ w : V, (dE v w : ℝ) * x v * x w) +
            (∑ v : V, ∑ w : V, (dE v w : ℝ) * (x w) ^ 2) := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hL, hR, hswap]
    ring
  refine ⟨hsymM, hrow, hquad, ?_⟩
  intro hdV hdE x hx
  have hzero_sum : ∑ v : V, ∑ w : V, (linkingMatrix dV dE v w : ℝ) * x v * x w = 0 := by
    calc ∑ v : V, ∑ w : V, (linkingMatrix dV dE v w : ℝ) * x v * x w
        = ∑ v : V, x v * (∑ w : V, (linkingMatrix dV dE v w : ℝ) * x w) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => by ring
      _ = 0 := by simp [hx]
  have hq := hquad x
  rw [hzero_sum, mul_zero] at hq
  have hE_nonneg : 0 ≤ ∑ v : V, ∑ w : V, (dE v w : ℝ) * (x v - x w) ^ 2 :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (by exact_mod_cast hdE v w) (sq_nonneg _)
  have hV_nonneg : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ (dV v : ℝ) * (x v) ^ 2 :=
    fun v _ => mul_nonneg (by exact_mod_cast le_of_lt (hdV v)) (sq_nonneg _)
  have hV_sum_zero : ∑ v : V, (dV v : ℝ) * (x v) ^ 2 = 0 := by
    have hV_ge : 0 ≤ ∑ v : V, (dV v : ℝ) * (x v) ^ 2 := Finset.sum_nonneg hV_nonneg
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hV_nonneg).mp hV_sum_zero
  funext v
  have hv := hall v (Finset.mem_univ v)
  have hpos : (0 : ℝ) < (dV v : ℝ) := Int.cast_pos.mpr (hdV v)
  have hsq : (x v) ^ 2 = 0 := (mul_eq_zero.mp hv).resolve_left (ne_of_gt hpos)
  exact sq_eq_zero_iff.mp hsq
