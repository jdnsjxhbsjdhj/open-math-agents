import OMAReductions.R_Erdos1146_erdos_1146_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1146_erdos_1146_R1_H2_R1.H1 := by
  classical
  intro f g m K hm hfm hK hfg gain
  let s := 2 * m * K
  let P := fun r : ℕ => ∃ N : ℕ, 1 ≤ N ∧ s * f N < r * N
  -- The cutoff (s - K) / s already strictly exceeds f m / m.
  have hs : K ≤ s := Nat.le_mul_of_pos_left K (by omega)
  have cutoff : P (s - K) := by
    refine ⟨m, hm, ?_⟩
    have h := Nat.mul_le_mul_left s (show f m + 1 ≤ m from hfm)
    rw [Nat.sub_mul]
    have margin : s * f m + K * m < s * m := by
      unfold s at *
      nlinarith [Nat.mul_pos hm hK]
    omega
  have ex : ∃ r, P r := ⟨_, cutoff⟩
  let r := Nat.find ex
  have hr : r ≤ s - K := Nat.find_min' ex cutoff
  refine ⟨r, s, hK.trans_le hs, Nat.find_spec ex, ?_⟩
  intro n hn
  have sub := hfg n hn
  by_cases holes : n ≤ 2 * m * (n - f n)
  · -- Minimality leaves at most one grid step to cover.
    have prev : (r - 1) * n ≤ s * f n := by
      by_cases pos : 0 < r
      · exact le_of_not_gt fun h =>
          Nat.find_min ex (show r - 1 < r by omega) ⟨n, hn, h⟩
      · simp [show r = 0 by omega]
    have inc : n ≤ s * (g n - f n) :=
      (gain n hn holes).trans (Nat.mul_le_mul_right _ hs)
    rw [Nat.sub_mul, one_mul] at prev
    rw [Nat.mul_sub] at inc
    omega
  · have bound := Nat.mul_le_mul_right n hr
    rw [Nat.sub_mul] at bound
    rw [Nat.mul_sub] at holes
    have h := Nat.mul_le_mul_left K (show 2 * m * n ≤ n + 2 * m * f n by omega)
    have mono := Nat.mul_le_mul_left s sub
    have upper : s * n ≤ K * n + s * f n := by
      unfold s
      linarith only [h]
    omega
