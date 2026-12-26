import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R2

/-! Split the unitary divisor product into the factor at two, repeated odd prime
factors, and odd primes of exponent one. -/

open Finset

private lemma two_mem_factors {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) : 2 ∈ n.primeFactors := by
  by_contra htwo
  have hodd : ¬ 2 ∣ n := fun hd => htwo (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩)
  have hall : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors :=
    filter_eq_self.mpr fun p hp (heq : p = 2) => htwo (heq ▸ hp)
  have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  rw [hall, padicValNat.eq_zero_of_not_dvd hodd] at hcard
  have hsingle : n.primeFactors = {z} :=
    Subset.antisymm (subset_singleton_iff'.mpr fun _ hp => card_le_one_iff.mp hcard hp hz)
      (singleton_subset_iff.mpr hz)
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hvalue := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  rw [hsingle, prod_singleton] at hprod hvalue
  have hone : n = 1 := by omega
  simp [hone] at hz

private lemma exponent_one {n p : ℕ} (hp : p ∈ n.primeFactors) (hs : ¬ p ^ 2 ∣ n) :
    n.factorization p = 1 := by
  obtain ⟨hprime, hdvd, hn⟩ := Nat.mem_primeFactors.mp hp
  have hpos := hprime.factorization_pos_of_dvd hn hdvd
  rw [hprime.pow_dvd_iff_le_factorization hn] at hs
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R2.H1 := by
  intro K z e a n hn _ S hS _ hK hz ha he
  subst a
  subst e
  have mem_factors (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors := by
    obtain ⟨hprime, _, hsquare⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨hprime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsquare, hn.2.ne'⟩
  obtain ⟨hzPrime, hzOdd, hzSquare⟩ := (hS z).mp hz
  have htwo := Nat.dvd_of_mem_primeFactors (two_mem_factors hn (mem_factors z hz))
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (hodd : p ≠ 2) (hout : p ∉ S) :
      n.factorization p = 1 := by
    apply exponent_one hp
    exact fun hs => hout ((hS p).mpr ⟨Nat.prime_of_mem_primeFactors hp, hodd, hs⟩)
  refine ⟨(card_pos.mpr ⟨z, hz⟩).trans_le hK, hzPrime, hzOdd,
    (hzPrime.pow_dvd_iff_le_factorization hn.2.ne').mp hzSquare,
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp htwo, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpf, hout⟩ := mem_sdiff.mp hp
    have hparts : p ≠ 2 ∧ p ∉ S := by simpa only [mem_insert, not_or] using hout
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hparts.1, simple p hpf hparts.1 hparts.2⟩
  · have repeated : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
      ext p
      exact ⟨fun hp => (mem_filter.mp hp).2, fun hp => mem_filter.mpr
        ⟨mem_erase.mpr ⟨((hS p).mp hp).2.1, mem_factors p hp⟩, hp⟩⟩
    have remaining : (n.primeFactors.erase 2).filter (fun p => p ∉ S) =
        n.primeFactors \ insert 2 S := by
      ext p
      simp only [mem_filter, mem_erase, mem_sdiff, mem_insert, not_or]
      tauto
    simpa only [repeated, remaining] using
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn htwo simple
