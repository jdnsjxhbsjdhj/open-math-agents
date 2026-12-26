import OMAReductions.R_oeis_a218469_R1_H1_R1

-- Step oeis-a218469.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a218469.R1.H1.R1
-- Credit: @justinehler

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p => decide (n ≤ p) || decide (n % p ≠ 0))

private lemma prime_of_isPrimeB {n : ℕ} (hlt : n < 324) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, smallPrimes, Bool.and_eq_true, List.all_cons, List.all_nil,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_true] at h
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    rwa [sq] at this
  have hd := Nat.minFac_dvd n
  have hmd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hd
  have hm2 := hm.two_le
  have hmlt : n.minFac < 18 := by
    by_contra hge
    have : 18 * 18 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmn : n.minFac < n := by
    have : 2 * n.minFac ≤ n.minFac * n.minFac := Nat.mul_le_mul_right _ hm2
    omega
  have hcases : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 5 ∨ n.minFac = 7 ∨
      n.minFac = 11 ∨ n.minFac = 13 ∨ n.minFac = 17 := by
    have aux : ∀ m : ℕ, m < 18 → m.Prime →
        m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 := by
      intro m hm18 hmp
      match m with
      | 2 | 3 | 5 | 7 | 11 | 13 | 17 => simp
      | 4 => exact absurd hmp (by decide)
      | 6 => exact absurd hmp (by decide)
      | 8 => exact absurd hmp (by decide)
      | 9 => exact absurd hmp (by decide)
      | 10 => exact absurd hmp (by decide)
      | 12 => exact absurd hmp (by decide)
      | 14 => exact absurd hmp (by decide)
      | 15 => exact absurd hmp (by decide)
      | 16 => exact absurd hmp (by decide)
      | 0 | 1 => have := hmp.two_le; omega
      | m + 18 => omega
    exact aux n.minFac hmlt hm
  rcases h with ⟨_, h2, h3, h5, h7, h11, h13, h17⟩
  rcases hcases with hmv | hmv | hmv | hmv | hmv | hmv | hmv <;>
    (rw [hmv] at hmd hmn; omega)

private def hasWitnessB (e : ℕ) : Bool :=
  ([3, 5, 7, 11] : List ℕ).any fun a =>
    (decide (a < e - a) && isPrimeB (e - a)) ||
    (decide (a < e - 2 - a) && isPrimeB (e - 2 - a))

private def okE (e : ℕ) : Bool :=
  isPrimeB (e - 1) || isPrimeB (e - 3) || hasWitnessB e

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => okE (8 + 2 * k) && checkAll k

private lemma checkAll_sound {k n : ℕ} (h : checkAll n = true) (hk : k < n) :
    okE (8 + 2 * k) = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private lemma checkAll_151 : checkAll 151 = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a218469_R1_H1_R1.H1 := by
  intro e hlo hhi heven h1 h3
  have hk : (e - 8) / 2 < 151 := by omega
  have hok : okE e = true := by
    have := checkAll_sound checkAll_151 hk
    have heq : 8 + 2 * ((e - 8) / 2) = e := by omega
    rw [heq] at this
    exact this
  simp only [okE, Bool.or_eq_true] at hok
  rcases hok with (hp1 | hp3) | hw
  · exact absurd (prime_of_isPrimeB (by omega) hp1) h1
  · exact absurd (prime_of_isPrimeB (by omega) hp3) h3
  · simp only [hasWitnessB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hw
    obtain ⟨a, ha_mem, ha_ok⟩ := hw
    have ha_prime : a.Prime ∧ 3 ≤ a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by omega⟩
    rcases ha_ok with ⟨hlt, hb⟩ | ⟨hlt, hb⟩
    · exact ⟨a, e - a, ha_prime.1, prime_of_isPrimeB (by omega) hb, ha_prime.2, hlt, by omega⟩
    · exact ⟨a, e - 2 - a, ha_prime.1, prime_of_isPrimeB (by omega) hb, ha_prime.2, hlt, by omega⟩
