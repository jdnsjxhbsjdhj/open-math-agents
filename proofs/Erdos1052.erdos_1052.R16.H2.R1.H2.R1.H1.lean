import OMAReductions.R_Erdos1052_erdos_1052_R16_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R16_H2_R1_H2_R1.H1 := by
  intro a P M hm eq
  rw [mul_assoc 3] at eq
  have h9 : ¬ 9 ∣ (1 + 2 ^ a) * P := by
    rw [eq]
    intro h
    have hd := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      (show 3 * 3 ∣ 3 * (2 ^ (a - 1) * M) from h))
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow
      ((Nat.prime_three.dvd_mul.mp hd).resolve_right hm))
  rcases Nat.even_or_odd a with he | ho
  · left
    refine ⟨he, ?_, fun h => h9 (dvd_mul_of_dvd_right h _)⟩
    have hd : 3 ∣ (1 + 2 ^ a) * P := eq.symm ▸ dvd_mul_right 3 _
    apply (Nat.prime_three.dvd_mul.mp hd).resolve_left
    obtain ⟨k, hk⟩ := he
    rw [hk, ← two_mul, pow_mul]
    have h := (show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow k
    rw [one_pow] at h
    unfold Nat.ModEq at h
    omega
  · right
    refine ⟨ho, ?_, ?_⟩
    · rintro ⟨k, rfl⟩
      have hk : Odd k := (Nat.odd_mul.mp ho).2
      apply h9
      apply dvd_mul_of_dvd_left
      rw [pow_mul]
      have hd := hk.nat_add_dvd_pow_add_pow (x := 1) (y := 2 ^ 3)
      rw [one_pow] at hd
      exact hd
    · intro hp
      have hd : 3 ∣ 1 + 2 ^ a := by
        simpa using ho.nat_add_dvd_pow_add_pow (x := 1) (y := 2)
      exact h9 (mul_dvd_mul hd hp)
