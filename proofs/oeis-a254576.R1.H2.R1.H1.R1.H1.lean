-- Credit: @Qwer2077
import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a254576_R1_H2_R1_H1_R1.H1 := by
  intro p c hp _ _ _ hg heq
  have hd : Nat.gcd (p - 2) (Nat.totient (p - 2)) ∣ p - 1 := by
    rw [heq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) c
  have hd' := Nat.dvd_sub hd (Nat.gcd_dvd_left _ _)
  have hp2 := hp.two_le
  have h : Nat.gcd (p - 2) (Nat.totient (p - 2)) = 1 :=
    Nat.dvd_one.mp (by
      simpa [show p - 1 - (p - 2) = 1 by omega] using hd')
  omega
