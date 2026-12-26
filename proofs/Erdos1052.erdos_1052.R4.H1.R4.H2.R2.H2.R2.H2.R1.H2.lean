import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2.R2.H2.R1
-- Credit: @derek1403
-- Split the factor at 3 off the balance prod (1 + p^e) = 2n (balance_eq of reduction
-- Erdos1052.erdos_1052.R4): with n = 3^a m, (1 + 3^a) s = 2 * 3^a * m, so s = 3^a (2m - s).

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1.H2
  intro n hn h3
  have hpos : 0 < n := hn.2
  have hmem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hpos.ne'⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac : (n / 3 ^ n.factorization 3).factorization = n.factorization.erase 3 :=
    Nat.factorization_ordCompl n 3
  have hpf : (n / 3 ^ n.factorization 3).primeFactors = n.primeFactors.erase 3 := by
    rw [← Nat.support_factorization, hfac, Finsupp.support_erase, Nat.support_factorization]
  have hm : 3 ^ n.factorization 3 * (n / 3 ^ n.factorization 3) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 3
  have hs : ∏ p ∈ (n / 3 ^ n.factorization 3).primeFactors,
      (1 + p ^ (n / 3 ^ n.factorization 3).factorization p) =
      ∏ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p) := by
    rw [hpf]
    apply Finset.prod_congr rfl
    intro p hp
    rw [hfac, Finsupp.erase_ne (Finset.ne_of_mem_erase hp)]
  rw [← Finset.mul_prod_erase _ _ hmem] at hbal
  have hnd : ¬ 3 ∣ n / 3 ^ n.factorization 3 := Nat.not_dvd_ordCompl Nat.prime_three hpos.ne'
  have hMpos : 0 < n / 3 ^ n.factorization 3 := Nat.ordCompl_pos 3 hpos.ne'
  dsimp only
  rw [hs]
  refine ⟨hnd, ?_⟩
  have key : (1 + 3 ^ n.factorization 3) * ∏ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p)
      = 2 * (3 ^ n.factorization 3 * (n / 3 ^ n.factorization 3)) := by rw [hm]; exact hbal
  have hA : 0 < 3 ^ n.factorization 3 := by positivity
  generalize ∏ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p) = S at key ⊢
  generalize n / 3 ^ n.factorization 3 = M at key hMpos ⊢
  generalize 3 ^ n.factorization 3 = A at key hA ⊢
  have k2 : S + A * S = 2 * (A * M) := by rw [← key]; ring
  have hAM : 0 < A * M := Nat.mul_pos hA hMpos
  constructor
  · by_contra hc
    push_neg at hc
    have : A * (2 * M) ≤ A * S := Nat.mul_le_mul_left A hc
    have e : A * (2 * M) = 2 * (A * M) := by ring
    omega
  · rw [Nat.mul_sub, show A * (2 * M) = 2 * (A * M) by ring]
    omega
