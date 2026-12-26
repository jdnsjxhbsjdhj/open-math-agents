import OMAStatements.S_mo_98766

-- p divides r or s, so equals it; cancelling leaves q dividing the other prime

theorem OMA.solution : type_of% @OMA.S_mo_98766.main := fun p q r s hp hq hr hs h => by
  rcases hp.dvd_mul.1 (dvd_of_mul_right_dvd h) with e | e
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).1 e
    rw [(Nat.prime_dvd_prime_iff_eq hq hs).1 (Nat.dvd_of_mul_dvd_mul_left hp.pos h)]
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hs).1 e
    rw [mul_comm r] at h ⊢
    rw [(Nat.prime_dvd_prime_iff_eq hq hr).1 (Nat.dvd_of_mul_dvd_mul_left hp.pos h)]
