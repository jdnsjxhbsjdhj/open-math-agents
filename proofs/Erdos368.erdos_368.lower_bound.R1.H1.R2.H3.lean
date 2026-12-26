import OMAReductions.R_Erdos368_erdos_368_lower_bound_R1_H1_R2

open Pell Pell.Solution₁

theorem OMA.solution : OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R2.H3 := by
  rintro d x y _ ⟨hx, hy, he⟩
  let D : ℤ := 4 * (d : ℤ)
  let sol (r s : ℕ) (h : r ^ 2 = 1 + 4 * d * s ^ 2) : Solution₁ D :=
    Solution₁.mk r s (by
      apply sub_eq_of_eq_add
      unfold D
      exact_mod_cast h)
  let a := sol x y he
  have ax : 1 < a.x := by change 1 < (x : ℤ); omega
  have ay : 0 ≤ a.y := by change 0 ≤ (y : ℤ); omega
  obtain ⟨b, hb⟩ := IsFundamental.exists_of_not_isSquare
    (d_pos_of_one_lt_x ax) (d_nonsquare_of_one_lt_x ax)
  have bx := hb.1
  have by' := hb.2.1
  refine ⟨b.x.toNat, b.y.toNat, ⟨by omega, by omega, ?_⟩, ?_, ?_⟩
  · have h := b.prop_x
    unfold D at h
    rw [← Int.toNat_of_nonneg hb.x_pos.le, ← Int.toNat_of_nonneg by'.le] at h
    exact_mod_cast h
  · intro r s hr _ hrs
    have h : b.x ≤ (r : ℤ) :=
      hb.x_le_x (a := sol r s hrs) (by change 1 < (r : ℤ); omega)
    omega
  · obtain ⟨n, hn⟩ := hb.eq_pow_of_nonneg (show 0 < a.x by omega) ay
    have div : ∀ k : ℕ, b.y ∣ (b ^ k).y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, y_mul]
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)
    have h : b.y ∣ (y : ℤ) := by
      change b.y ∣ a.y
      rw [hn]
      exact div n
    rw [← Int.toNat_of_nonneg by'.le] at h
    exact_mod_cast h
