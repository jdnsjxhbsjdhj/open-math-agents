import OMAReductions.R_oeis_a323250_R3_H2_R1

namespace WangTernaryCofactor

private def Test (a m : ℕ) : Prop :=
  m ^ 6 ≡ 27 * (2 * a + 1) * (m ^ 2).divisors.card
    [MOD ∑ j ∈ Finset.range (2 * a + 1), 3 ^ j]

private theorem linear_bound (a : ℕ) (ha : 6 ≤ a) : 27 * (2 * a + 1) ≤ 3 ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 6 + k.succ = (6 + k) + 1 by omega, pow_succ]
    omega

private theorem large {a m : ℕ} (ha : 6 ≤ a) (hm : 0 < m) (hm3 : ¬ 3 ∣ m)
    (hpow : m ^ 3 ≤ 3 ^ a) : ¬ Test a m := by
  let S := ∑ j ∈ Finset.range (2 * a + 1), (3 : ℕ) ^ j
  have hlast : (3 : ℕ) ^ (2 * a) < S := by
    change (3 : ℕ) ^ (2 * a) < ∑ j ∈ Finset.range (2 * a + 1), 3 ^ j
    rw [Finset.sum_range_succ]
    have hfirst : 1 ≤ ∑ j ∈ Finset.range (2 * a), (3 : ℕ) ^ j := calc
      1 = (3 : ℕ) ^ (0 : ℕ) := rfl
      _ ≤ _ := Finset.single_le_sum (fun j _ => Nat.zero_le ((3 : ℕ) ^ j))
        (Finset.mem_range.mpr (by omega))
    omega
  have hleft : m ^ 6 < S := calc
    m ^ 6 = (m ^ 3) ^ 2 := by rw [← pow_mul]
    _ ≤ ((3 : ℕ) ^ a) ^ 2 := Nat.pow_le_pow_left hpow 2
    _ = (3 : ℕ) ^ (2 * a) := by rw [← pow_mul, Nat.mul_comm a 2]
    _ < S := hlast
  have hcard : (m ^ 2).divisors.card ≤ 3 ^ a :=
    (Nat.card_divisors_le_self _).trans ((Nat.pow_le_pow_right hm (by decide : 2 ≤ 3)).trans hpow)
  have hright : 27 * (2 * a + 1) * (m ^ 2).divisors.card < S := calc
    _ ≤ (3 : ℕ) ^ a * 3 ^ a := Nat.mul_le_mul (linear_bound a ha) hcard
    _ = (3 : ℕ) ^ (2 * a) := by rw [← pow_add, two_mul]
    _ < S := hlast
  intro h
  change m ^ 6 % S = (27 * (2 * a + 1) * (m ^ 2).divisors.card) % S at h
  rw [Nat.mod_eq_of_lt hleft, Nat.mod_eq_of_lt hright] at h
  apply hm3
  apply Nat.prime_three.dvd_of_dvd_pow (n := 6)
  rw [h]
  exact ⟨9 * (2 * a + 1) * (m ^ 2).divisors.card, by ring⟩

private theorem prime_square_card {p : ℕ} (hp : p.Prime) : (p ^ 2).divisors.card = 3 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private theorem smallSubstitution (a m t : ℕ) (hcard : (m ^ 2).divisors.card = t)
    (h : ¬ (m ^ 6 ≡ 27 * (2 * a + 1) * t [MOD ∑ j ∈ Finset.range (2 * a + 1), 3 ^ j])) :
    ¬ Test a m := by
  unfold Test
  rw [hcard]
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small {a m : ℕ} (ha : 0 < a) (ha10 : a < 10) (hm : 0 < m) (hm34 : m ≤ 34)
    (ho : Odd m) (hm3 : ¬ 3 ∣ m) : ¬ Test a m := by
  have hodd := Nat.odd_iff.mp ho
  have hmod : m % 3 ≠ 0 := fun h => hm3 (Nat.dvd_of_mod_eq_zero h)
  have casesM : m = 1 ∨ m = 5 ∨ m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 ∨
      m = 19 ∨ m = 23 ∨ m = 25 ∨ m = 29 ∨ m = 31 := by omega
  rcases casesM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine smallSubstitution a 1 1 (by decide) ?_
    interval_cases a <;> decide
  · refine smallSubstitution a 5 3 (prime_square_card (by decide)) ?_
    interval_cases a <;> decide
  · refine smallSubstitution a 7 3 (prime_square_card (by decide)) ?_
    interval_cases a <;> decide
  · refine smallSubstitution a 11 3 (prime_square_card (by decide)) ?_
    interval_cases a <;> decide
  · refine smallSubstitution a 13 3 (prime_square_card (by decide)) ?_
    interval_cases a <;> decide
  · refine smallSubstitution a 17 3 (prime_square_card (by decide)) ?_
    interval_cases a <;> decide
  · refine smallSubstitution a 19 3 (prime_square_card (by decide)) ?_
    interval_cases a <;> decide
  · refine smallSubstitution a 23 3 (prime_square_card (by decide)) ?_
    interval_cases a <;> decide
  · have hc : ((25 : ℕ) ^ 2).divisors.card = 5 := by
      rw [show (25 : ℕ) ^ 2 = 5 ^ 4 by decide, Nat.divisors_prime_pow (by decide : Nat.Prime 5),
        Finset.card_map, Finset.card_range]
    refine smallSubstitution a 25 5 hc ?_
    interval_cases a <;> decide
  · refine smallSubstitution a 29 3 (prime_square_card (by decide)) ?_
    interval_cases a <;> decide
  · refine smallSubstitution a 31 3 (prime_square_card (by decide)) ?_
    interval_cases a <;> decide

theorem cofactor : OMA.R_oeis_a323250_R3_H2_R1.H1 := by
  intro a m ha hm ho hm3 hcase
  by_cases ha10 : a < 10
  · have hb : m ≤ 34 := by
      rcases hcase with hb | hb
      · exact hb
      · by_contra! hgt
        have hhigh : (35 : ℕ) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have hlow : (3 : ℕ) ^ a ≤ 3 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
        change 42875 ≤ m ^ 3 at hhigh
        change (3 : ℕ) ^ a ≤ 19683 at hlow
        omega
    exact small ha ha10 hm hb ho hm3
  · have hb : m ^ 3 ≤ 3 ^ a := by
      rcases hcase with hb | hb
      · exact (Nat.pow_le_pow_left hb 3).trans
          ((by decide : (34 : ℕ) ^ 3 ≤ 3 ^ 10).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact hb
    exact large (by omega) hm hm3 hb

end WangTernaryCofactor

theorem OMA.solution : OMA.R_oeis_a323250_R3_H2_R1.H1 := WangTernaryCofactor.cofactor
