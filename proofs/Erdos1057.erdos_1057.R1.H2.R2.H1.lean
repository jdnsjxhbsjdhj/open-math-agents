import OMAReductions.R_Erdos1057_erdos_1057_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_R1_H2_R2.H1 := by
  intro L S hcard hS hmod b _ hcop
  have hf := Nat.primeFactors_prod (s := S) (fun p hp => (hS p hp).1)
  refine ⟨?_, ?_, ?_⟩
  · apply prod_primes_dvd _ (fun p hp => (hS p hp).1.prime)
    intro p hp
    have hd : p ∣ ∏ q ∈ S, q := dvd_prod_of_mem (fun q => q) hp
    have fermat := Nat.ModEq.pow_card_sub_one_eq_one (hS p hp).1
      (hcop.of_dvd_left hd).symm
    obtain ⟨k, hk⟩ := (hS p hp).2.trans hmod.symm.dvd'
    rw [hk, pow_mul]
    exact (show 1 ≡ (b ^ (p - 1)) ^ k [MOD p] by
      simpa using (fermat.pow k).symm).dvd'
  · intro hprime
    rw [← hf, hprime.primeFactors, card_singleton] at hcard
    omega
  · by_contra! h
    have he : (∏ p ∈ S, p) = 0 ∨ (∏ p ∈ S, p) = 1 := by omega
    rw [← hf] at hcard
    rcases he with he | he <;> simp [he] at hcard
