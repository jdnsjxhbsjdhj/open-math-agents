import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R1.H1 := by
  refine ⟨40, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h : m < 80
    · have hs := Nat.mul_le_mul h.le h.le
      exact (Nat.mul_le_mul hs hs).trans
        ((by decide : 80 * 80 * (80 * 80) ≤ primorial 40).trans (primorial_mono hm))
    -- Use the lower half for Bertrand and the induction hypothesis.
    let t := m / 2
    have ht : 40 ≤ t := by unfold t; omega
    obtain ⟨p, hp, htp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul t (by omega)
    have hc : Nat.Coprime p (primorial t) :=
      hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr htp) (hp.dvd_primorial_iff.mp hd))
    have hd : p * primorial t ∣ primorial m :=
      hc.mul_dvd_of_dvd_of_dvd (hp.dvd_primorial_iff.mpr (by omega))
        (primorial_dvd_primorial (by unfold t; omega))
    have hscale : 2 * m ≤ 5 * t := by unfold t; omega
    have hs := Nat.mul_le_mul hscale hscale
    have hb : m * m * (m * m) ≤ 40 * (t * t * (t * t)) := by
      nlinarith only [Nat.mul_le_mul hs hs, Nat.zero_le (t * t * (t * t))]
    exact hb.trans ((Nat.mul_le_mul (by omega : 40 ≤ p)
      (ih t (by unfold t; omega) ht)).trans (Nat.le_of_dvd (primorial_pos _) hd))
