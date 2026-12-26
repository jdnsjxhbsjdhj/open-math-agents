import OMAStatements.S_mo_239179

open OMA.S_mo_239179

theorem OMA.solution : type_of% @OMA.S_mo_239179.main := by
  intro p hp
  dsimp only
  have hclosed (x y : ℤ_[p]) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
      ‖x + y + x * y‖ < 1 := by
    have hxy : ‖x * y‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hy.le)]
    exact (PadicInt.nonarchimedean _ _).trans_lt
      (max_lt ( (PadicInt.nonarchimedean _ _).trans_lt (max_lt hx hy)) hxy)
  refine ⟨by simp, hclosed, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros
    ring
  · intros
    ring
  · simp
  · intro x hx
    have hnorm : ‖1 + x‖ = 1 := by
      have hle : ‖1 + x‖ ≤ 1 := by
        simpa [max_eq_left hx.le] using (PadicInt.nonarchimedean (1 : ℤ_[p]) x)
      have hge : 1 ≤ ‖1 + x‖ := by
        have h := PadicInt.nonarchimedean (1 + x) (-x)
        rw [add_neg_cancel_right, norm_one, norm_neg] at h
        exact (le_max_iff.mp h).resolve_right (not_le.mpr hx)
      exact le_antisymm hle hge
    have hu : IsUnit (1 + x) := PadicInt.isUnit_iff.mpr hnorm
    obtain ⟨u, hu⟩ := hu
    refine ⟨-x * ↑u⁻¹, ?_, ?_⟩
    · rw [norm_mul, norm_neg, PadicInt.isUnit_iff.mp (u⁻¹).isUnit, mul_one]
      exact hx
    · have h := u.mul_inv
      linear_combination -x * h - (-x * ↑u⁻¹) * hu
  · intro x y
    rw [show 1 + (x + y + x * y) = (1 + x) * (1 + y) by ring, mul_pow]
    ring
  · intro x hx
    have hn : ∀ n : ℕ, ‖(1 + x) ^ n - 1‖ < 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, show ∀ a : ℤ_[p], a * (1 + x) - 1 =
          (a - 1) + x + (a - 1) * x by intro a; ring]
        exact hclosed _ _ ih hx
    exact hn p
  · intro x
    have hd : (p : ℤ_[p]) ∣ ((1 + x) ^ p - 1) - x ^ p := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker]
      simp only [map_sub, map_pow, map_add, map_one]
      rw [add_pow_char]
      simp
    refine ⟨hd, ?_⟩
    obtain ⟨z, hz⟩ := hd
    rw [hz, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one z)
