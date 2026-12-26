import OMAStatements.S_mo_506273

theorem OMA.solution : type_of% @OMA.S_mo_506273.main := by
  intro R S _ _ q d f c
  have htri : ∀ m n : ℤ,
      (m + n) * (m + n - 1) / 2 = m * (m - 1) / 2 + n * (n - 1) / 2 + m * n := by
    intro m n
    have h1 : 2 ∣ m * (m - 1) := by
      rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
    have h2 : 2 ∣ n * (n - 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
    rcases h1 with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    have h3 : (m + n) * (m + n - 1) = 2 * (a + b + m * n) := by
      calc (m + n) * (m + n - 1) = m * (m - 1) + n * (n - 1) + 2 * (m * n) := by ring
        _ = 2 * a + 2 * b + 2 * (m * n) := by rw [ha, hb]
        _ = 2 * (a + b + m * n) := by ring
    rw [h3, ha, hb]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    simp [c]
  · intro m n u
    change q ^ (-(d * ((m + n) * (m + n - 1) / 2))) * u ^ (-(d * (m + n))) =
      q ^ (-(d * (m * (m - 1) / 2))) * (q ^ n * u) ^ (-(d * m)) *
        (q ^ (-(d * (n * (n - 1) / 2))) * u ^ (-(d * n)))
    rw [mul_zpow, ← zpow_mul]
    have hq_exp : -(d * ((m + n) * (m + n - 1) / 2)) =
        -(d * (m * (m - 1) / 2)) + (n * -(d * m) + -(d * (n * (n - 1) / 2))) := by
      rw [htri m n]; ring
    have hu_exp : -(d * (m + n)) = -(d * m) + -(d * n) := by ring
    rw [hq_exp, hu_exp, zpow_add, zpow_add, zpow_add]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  · intro n u
    simp [c, map_mul, map_zpow]
  · intro hd a ha k m
    induction m using Int.induction_on with
    | zero => simp
    | succ r ih =>
      have hstep : a (k + (↑r + 1) * d) = ((q ^ (k + ↑r * d) : Rˣ) : R) * a (k + ↑r * d) := by
        have heq : k + (↑r + 1) * d = (k + ↑r * d) + d := by ring
        rw [heq, ha]
      rw [hstep, ih, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      congr 2
      have htri_s : ∀ n : ℤ, (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
        intro n
        simpa using htri n 1
      rw [htri_s (↑r)]; ring
    | pred r ih =>
      have hstep : a (k + (-↑r : ℤ) * d) =
          ((q ^ (k + (-↑r - 1) * d) : Rˣ) : R) * a (k + (-↑r - 1) * d) := by
        have heq : k + (-↑r : ℤ) * d = (k + (-↑r - 1) * d) + d := by ring
        rw [heq, ha]
      have hinv : a (k + (-↑r - 1) * d) =
          ((q ^ (-(k + (-↑r - 1) * d)) : Rˣ) : R) * a (k + (-↑r : ℤ) * d) := by
        rw [hstep, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_mul]
      rw [hinv, ih, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      congr 2
      have htri_p : ∀ n : ℤ, (n - 1) * (n - 1 - 1) / 2 = n * (n - 1) / 2 - (n - 1) := by
        intro n
        have h := htri (n - 1) 1
        rw [sub_add_cancel] at h
        norm_num at h
        exact eq_sub_iff_add_eq.mpr h.symm
      rw [htri_p (-↑r)]; ring
