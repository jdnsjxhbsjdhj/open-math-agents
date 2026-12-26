import OMAReductions.R_arxiv_1908_04125_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_1908_04125_R1_H2_R1.H1 := by
  intro G _ _ hsimple hnprime
  haveI : Nontrivial G := hsimple.toNontrivial
  have hgt1 : 1 < Nat.card G := Finite.one_lt_card
  by_contra hlt2
  have hle1 : (Nat.card G).primeFactors.card ≤ 1 := by omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card G ≠ 1)
  have hmem : p ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
  have hcard1 : (Nat.card G).primeFactors.card = 1 :=
    le_antisymm hle1 (Finset.card_pos.mpr ⟨p, hmem⟩)
  obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp hcard1
  have hpq : p = q := Finset.mem_singleton.mp (hqeq ▸ hmem)
  subst hpq
  have hppow : ∃ k : ℕ, Nat.card G = p ^ k := by
    refine ⟨(Nat.card G).factorization p, ?_⟩
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : Nat.card G ≠ 0)
    rw [Finsupp.prod] at hprod
    have hsupp : (Nat.card G).factorization.support = {p} := by
      rwa [Nat.support_factorization]
    rw [hsupp, Finset.prod_singleton] at hprod
    exact hprod.symm
  haveI : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.iff_card.mpr hppow
  rcases hsimple.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with hbot | htop
  · obtain ⟨⟨z, hz⟩, ⟨w, hw⟩, hne⟩ := hpg.center_nontrivial
    rw [hbot, Subgroup.mem_bot] at hz hw
    exact hne (Subtype.ext (hz.trans hw.symm))
  · rcases hppow with ⟨k, hk⟩
    have hk_ge1 : 1 ≤ k := by
      by_cases hk0 : k = 0
      · subst hk0; simp at hk; omega
      · omega
    have hdvd_p : p ^ 1 ∣ Nat.card G := ⟨p ^ (k - 1), by
      rw [pow_one, hk, ← pow_succ', Nat.sub_add_cancel hk_ge1]⟩
    obtain ⟨H, hHcard⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd_p
    have hHnorm : H.Normal := by
      constructor
      intro n hn g
      have hg : g ∈ Subgroup.center G := by rw [htop]; trivial
      have hcomm : g * n = n * g := (Subgroup.mem_center_iff.mp hg n).symm
      have : g * n * g⁻¹ = n := by rw [hcomm, mul_inv_cancel_right]
      rwa [this]
    rcases hsimple.eq_bot_or_eq_top_of_normal H hHnorm with hHb | hHt
    · subst hHb
      simp [pow_one] at hHcard
      exact hp.ne_one hHcard.symm
    · subst hHt
      simp only [Subgroup.card_top, pow_one] at hHcard
      exact hnprime (hHcard ▸ hp)
