import OMAStatements.S_oeis_a363798

/-!
k = 320000 is a term: p^320000 + 640000 = X^4 + 4 * 20^4 with X = p^80000, and by Sophie Germain's
identity X^2 + 40X + 800 is a proper factor. It is not of Israel's form: with q = 2r + 1 the form gives
2k + 1 = q (q + 4jr), so q divides 640001 = 29^2 * 761, and q = 29 or q = 761 leave no j.
Shorter version of the merged proof, with the Germain step written as in the merged proof of A363796.
-/

open OMA.S_oeis_a363798 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a363798.main) := fun h => by
  obtain ⟨q, hq, hq2, j, hk, -⟩ := h 320000 (by norm_num) fun p _ hp => by
    rw [show p ^ 320000 + 2 * 320000 = (p ^ 80000) ^ 4 + 640000 by rw [← pow_mul]] at hp
    generalize p ^ 80000 = X at hp
    rcases hp.eq_one_or_self_of_dvd (X ^ 2 + 40 * X + 800)
      (Int.natCast_dvd_natCast.1 ⟨X ^ 2 - 40 * X + 800, by push_cast; ring⟩) with h | h <;>
      nlinarith [sq_nonneg ((X : ℤ) ^ 2 - 1), sq_nonneg ((X : ℤ) - 20)]
  obtain ⟨r, rfl⟩ := hq.odd_of_ne_two hq2
  rw [Nat.sub_eq_of_eq_add (by ring : (2 * r + 1) ^ 2 = 2 * (2 * r * (r + 1)) + 1),
    Nat.sub_eq_of_eq_add (by ring : (2 * r + 1) ^ 2 = 2 * r * (2 * r + 1) + (2 * r + 1)),
    Nat.mul_div_cancel_left _ two_pos] at hk
  have hd : 2 * r + 1 ∣ 29 ^ 2 * 761 := ⟨2 * r + 1 + 4 * j * r, by
    rw [show 29 ^ 2 * 761 = 2 * 320000 + 1 by rfl, hk]; ring⟩
  rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
  · obtain rfl : r = 14 := by have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h); omega
    omega
  · obtain rfl : r = 380 := by have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h; omega
    omega
