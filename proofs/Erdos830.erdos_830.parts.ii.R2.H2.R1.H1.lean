import OMAReductions.R_Erdos830_erdos_830_parts_ii_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_ii_R2_H2_R1.H1 := by
  intro j x d _ hx hd hdx P hP
  let S := P.filter fun p => p ∣ d
  have hdiv : (∏ p ∈ S, p) ∣ d :=
    prod_primes_dvd d (fun p hp => (hP p (mem_filter.mp hp).1).1.prime)
      (fun _ hp => (mem_filter.mp hp).2)
  have bound : x ^ S.card ≤ x ^ (2 * j) := calc
    x ^ S.card = ∏ _ ∈ S, x := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p ^ j := by
      exact prod_le_prod' fun p hp => (hP p (mem_filter.mp hp).1).2.le
    _ = (∏ p ∈ S, p) ^ j := by rw [prod_pow]
    _ ≤ (x ^ 2) ^ j := Nat.pow_le_pow_left ((Nat.le_of_dvd hd hdiv).trans hdx) j
    _ = x ^ (2 * j) := (pow_mul x 2 j).symm
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_right (show 1 < x from hx) h).not_ge bound
