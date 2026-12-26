import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The smaller exclusive part is at most half their total size. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n m x y k hsize hpad
  let p := min x y
  let q := min m (max x y)
  let f := k^2/4
  have hp : 2*p ≤ x+y := by
    have hpx : p ≤ x := min_le_left _ _
    have hpy : p ≤ y := min_le_right _ _
    omega
  have hq : q ≤ m := min_le_left _ _
  have hf : 4*f ≤ k^2 := by dsimp [f]; omega
  have hpq : p*q ≤ p*m := Nat.mul_le_mul_left _ hq
  have hp' : 2*p*m ≤ (x+y)*m := Nat.mul_le_mul_right _ hp
  have hsize' : 2*(x+y+m+k)*m ≤ n*m := Nat.mul_le_mul_right _ hsize
  change n^2 < 50*(p*q+k*(2*m)+f) at hpad
  nlinarith only [hf, hpq, hp', hsize', hpad]
