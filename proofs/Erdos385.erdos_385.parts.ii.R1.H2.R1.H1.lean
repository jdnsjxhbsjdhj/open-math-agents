import OMAReductions.R_Erdos385_erdos_385_parts_ii_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos385_erdos_385_parts_ii_R1_H2_R1.H1 := by
  intro m S hm good
  by_contra! hcard
  have hS : S.Nonempty := card_pos.mp (by omega)
  let p := S.min' hS
  have hp : p ∈ S := S.min'_mem hS
  have hdvd : (∏ r ∈ S, r) ∣ m :=
    prod_primes_dvd m (fun r hr => (good r hr).1.prime) (fun r hr => (good r hr).2.2)
  apply (not_le.mpr (good p hp).2.1)
  calc
    p ^ 3 ≤ p ^ #S := Nat.pow_le_pow_right (good p hp).1.pos hcard
    _ = ∏ _r ∈ S, p := (prod_const p).symm
    _ ≤ ∏ r ∈ S, r := prod_le_prod' fun r hr => S.min'_le r hr
    _ ≤ m := Nat.le_of_dvd hm hdvd
