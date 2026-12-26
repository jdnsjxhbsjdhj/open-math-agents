import OMAStatements.S_mo_279991

open OMA.S_mo_279991 Real

theorem OMA.solution : type_of% @OMA.S_mo_279991.main := by
  have hpi := pi_pos
  have c3 := cos_pi_div_three
  have c4 : cos (2 * (2 * π)) = 1 := by rw [cos_two_mul]; norm_num
  have c5 : cos (5 * π / 3) = 1 / 2 := by
    rw [show 5 * π / 3 = 2 * π - π / 3 by ring, cos_two_pi_sub, c3]
  have c6 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring]; simp
  have d1 : ∀ x, deriv f1 x = 2 * cos (2 * x) := fun x => by
    simp [show f1 = fun x => sin (2 * x) from rfl, mul_comm]
  have d2 : ∀ x, deriv f2 x = -2 * cos (2 * x) + cos x := fun x => by
    rw [show f2 = fun x => -sin (2 * x) + sin x from rfl, deriv_fun_add (by fun_prop) (by fun_prop)]
    simp [mul_comm]
  refine ⟨fun _ _ => by ring, ⟨?_, ?_, fun x h0 h1 => ?_, ?_, fun x h0 h1 => ?_, ?_, fun p => ?_,
    fun x h0 h1 => ?_, by simp, by simp⟩, fun ⟨a, b, c⟩ => ?_,
    fun p hp => by simp [rotX90, hp]⟩
  · simp [f1, c4]
  · simp only [f2]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [c4]
  · rw [f1, sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      obtain rfl : x = k * π / 2 := by linarith
      have : 0 ≤ k := by exact_mod_cast (by nlinarith : (0 : ℝ) ≤ k)
      have : k < 4 := by exact_mod_cast (by nlinarith : (k : ℝ) < 4)
      interval_cases k <;> norm_num
    · rintro (rfl | rfl | rfl | rfl) <;> [use 0; use 1; use 2; use 3] <;> push_cast <;> ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, d1]
    rintro x (rfl | rfl | rfl | rfl) <;> rw [cos_two_mul] <;> norm_num [c6]
  · rw [f2, neg_add_eq_zero, sin_eq_sin_iff]
    constructor
    · rintro ⟨k, h | h⟩
      · obtain rfl : x = -(2 * k * π) := by linarith
        have : -1 < k := by exact_mod_cast (by nlinarith : (-1 : ℝ) < k)
        have : k < 1 := by exact_mod_cast (by nlinarith : (k : ℝ) < 1)
        interval_cases k <;> norm_num
      · obtain rfl : x = (2 * k + 1) * π / 3 := by linarith
        have : -1 < k := by exact_mod_cast (by nlinarith : (-1 : ℝ) < k)
        have : k < 3 := by exact_mod_cast (by nlinarith : (k : ℝ) < 3)
        interval_cases k <;> norm_num
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, .inl (by simp)⟩, ⟨0, .inr (by push_cast; ring)⟩, ⟨1, .inr (by push_cast; ring)⟩,
        ⟨2, .inr (by push_cast; ring)⟩]
  · simp only [Finset.mem_insert, Finset.mem_singleton, d2]
    rintro x (rfl | rfl | rfl | rfl) <;> rw [cos_two_mul] <;> norm_num [c3, c5]
  · ext <;> simp [vShear, f1, f2]
    ring
  · rw [sin_eq_zero_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have : 0 ≤ k := by exact_mod_cast (by nlinarith : (0 : ℝ) ≤ k)
      have : k < 2 := by exact_mod_cast (by nlinarith : (k : ℝ) < 2)
      interval_cases k <;> simp
    · rintro (rfl | rfl)
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  · simp [rotX90]
    constructor
    · rintro ⟨h, rfl, rfl⟩
      simpa using h
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
