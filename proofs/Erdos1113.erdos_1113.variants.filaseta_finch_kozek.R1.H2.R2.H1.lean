import OMAReductions.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1_H2_R2.H1 := by
  intro k B i j hij hi p hB hp hd
  by_cases h₂ : p = 2
  · subst p
    rw [pow_succ, ← mul_assoc] at hd
    omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h₂)
  have hdiv : p.totient ∣ B.factorial :=
    Nat.dvd_factorial (Nat.totient_pos.mpr hp.pos) ((Nat.totient_le p).trans hB)
  have hexp := (hij.of_dvd hdiv).add_right 1
  have hpow : 2 ^ (i + 1) ≡ 2 ^ (j + 1) [MOD p] := by
    unfold Nat.ModEq at hexp ⊢
    rw [Nat.pow_totient_mod (k := i + 1) hp.one_lt hcop,
        Nat.pow_totient_mod (k := j + 1) hp.one_lt hcop, hexp]
  exact hi p hB hp ((((hpow.mul_left k).add_right 1).dvd_iff (dvd_refl p)).mpr hd)
