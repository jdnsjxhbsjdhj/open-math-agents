import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the padding polynomial when both the codegree and the number of added vertices are small. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n m x y k hsize hm hk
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
  have hsum : 8*(p*q+k*(2*m)+f)+4*m^2 ≤ 2*n*m+12*m*k+2*k^2 := by
    nlinarith only [hf, hpq, hp', hsize']
  have hmk : 240*(m*k) ≤ n*n := by
    calc
      240*(m*k) = (20*m)*(12*k) := by ring
      _ ≤ n*n := Nat.mul_le_mul hm hk
  have hkk : 144*(k*k) ≤ n*n := by
    calc
      144*(k*k) = (12*k)*(12*k) := by ring
      _ ≤ n*n := Nat.mul_le_mul hk hk
  have hquad : 200*n*m ≤ 9*n^2+400*m^2 := by
    have hm' : (20:ℤ)*m ≤ n := by exact_mod_cast hm
    have hn' : 0 ≤ (n:ℤ) := Int.natCast_nonneg _
    have h1 : 0 ≤ (n:ℤ)-20*m := by omega
    have h2 : 0 ≤ 9*(n:ℤ)-20*m := by omega
    have h3 : (200:ℤ)*n*m ≤ 9*(n:ℤ)^2+400*(m:ℤ)^2 := by
      nlinarith only [mul_nonneg h1 h2]
    exact_mod_cast h3
  change 50*(p*q+k*(2*m)+f) ≤ n^2
  nlinarith only [hsum, hmk, hkk, hquad, Nat.zero_le (n^2)]
