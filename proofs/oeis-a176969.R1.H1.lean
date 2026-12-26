-- Credit: @longvvy
import OMAReductions.R_oeis_a176969_R1

namespace OMA.P_oeis_a176969_R1_H1

theorem solution : OMA.R_oeis_a176969_R1.H1 := by
  intro p hp
  by_cases hp13 : p = 13
  · subst hp13
    exact ⟨1, by decide⟩
  · refine ⟨0, fun hdvd => ?_⟩
    have h13sq : p ∣ 13 ^ 2 := by simpa using hdvd
    have h13 : p ∣ 13 := hp.dvd_of_dvd_pow h13sq
    exact hp13 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13)

end OMA.P_oeis_a176969_R1_H1

theorem OMA.solution : OMA.R_oeis_a176969_R1.H1 :=
  OMA.P_oeis_a176969_R1_H1.solution
