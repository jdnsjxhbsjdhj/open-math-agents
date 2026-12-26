import OMAReductions.R_Erdos935_erdos_935_parts_iii_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R2_H2_R1.H2 := by
  intro n ℓ a p hn ha hp hl hd hs
  let S := Finset.Icc n (n + ℓ)
  let N := ∏ m ∈ S, m
  have hN : N ≠ 0 := (Finset.prod_pos fun m (hm : m ∈ S) =>
    hn.trans_le (Finset.mem_Icc.mp hm).1).ne'
  have hrest : ¬ p ∣ ∏ m ∈ S.erase a, m := by
    intro h
    obtain ⟨m, hm, hd'⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
    have hma := Finset.mem_Icc.mp hm
    have haa := Finset.mem_Icc.mp ha
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hd hd')
      omega
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hd' hd)
      omega
  have heq : N = a * ∏ m ∈ S.erase a, m :=
    (Finset.mul_prod_erase S (fun m => m) ha).symm
  have hdN : p ∣ N := heq.symm ▸ dvd_mul_of_dvd_left hd _
  have hsq : ¬ p ^ 2 ∣ N := by
    rw [heq]
    exact fun h => hs (((hp.coprime_iff_not_dvd.mpr hrest).pow_left 2).dvd_of_dvd_mul_right h)
  have hexp : N.factorization p = 1 := by
    have h1 := (hp.pow_dvd_iff_le_factorization (k := 1) hN).mp (by simpa using hdN)
    rw [hp.pow_dvd_iff_le_factorization hN] at hsq
    omega
  let T := N.factorization.support.filter fun q => 2 ≤ N.factorization q
  have hsub : insert p T ⊆ N.primeFactors := by
    apply Finset.insert_subset
    · exact Nat.mem_primeFactors.mpr ⟨hp, hdN, hN⟩
    · exact Finset.filter_subset _ _
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ N.factorization q) hsub
  rw [Finset.prod_insert (by simp [T, hexp]), hexp, pow_one,
    ← Nat.prod_primeFactors_pow_factorization hN] at h
  exact h
