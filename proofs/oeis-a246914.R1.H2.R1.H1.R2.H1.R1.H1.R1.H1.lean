import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Even after removing 3 there would be four prime factors, each at least 5.
theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro p hp _ hthree hcard
  let s := (2 * p + 1).primeFactors.erase 3
  have hsize : 4 ≤ s.card := by
    have hmem := Nat.prime_three.mem_primeFactors hthree (by omega)
    unfold s
    rw [Finset.card_erase_of_mem hmem]
    omega
  have hdvd : (∏ q ∈ s, q) ∣ 2 * p + 1 :=
    (Finset.prod_dvd_prod_of_subset s _ (fun q => q) (Finset.erase_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
  have hmin : 5 ^ 4 ≤ 2 * p + 1 := by
    calc
      5 ^ 4 ≤ 5 ^ s.card := Nat.pow_le_pow_right (by decide) hsize
      _ = ∏ _q ∈ s, 5 := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ s, q := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro q hq
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
        apply (Nat.prime_of_mem_primeFactors hmem).five_le_of_ne_two_of_ne_three _ hne
        rintro rfl
        have := Nat.dvd_of_mem_primeFactors hmem
        omega
      _ ≤ 2 * p + 1 := Nat.le_of_dvd (by omega) hdvd
  omega
