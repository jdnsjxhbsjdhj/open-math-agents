import OMAReductions.R_Erdos324_erdos_324_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos324_erdos_324_R1_H2_R1.H1 := by
  intro x y k hxy hk
  have expand (t : ℕ) :
      (t + k)^5 = t^5 + (5*t^4*k + 10*t^3*k^2 + 10*t^2*k^3 + 5*t*k^4 + k^5) := by
    ring
  rw [expand x, expand y]
  have inc : 5*x*k^4 < 5*y*k^4 :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hxy (by decide)) (by positivity)
  have mono (a i j : ℕ) : a*x^i*k^j ≤ a*y^i*k^j :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy.le i))
  have h4 := mono 5 4 1
  simp only [pow_one] at h4
  have h3 := mono 10 3 2
  have h2 := mono 10 2 3
  omega
