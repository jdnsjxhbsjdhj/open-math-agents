import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H1_R1

private def witnessP : ℕ → ℕ
  | 0 => 19
  | 1 => 5
  | 2 => 5
  | 3 => 3
  | 4 => 5
  | 5 => 11
  | 6 => 3
  | 7 => 5
  | 8 => 3
  | 9 => 7
  | 10 => 5
  | 11 => 5
  | 12 => 3
  | 13 => 7
  | 14 => 3
  | 15 => 7
  | 16 => 11
  | 17 => 3
  | 18 => 3
  | 19 => 5
  | 20 => 11
  | 21 => 13
  | 22 => 5
  | 23 => 23
  | 24 => 13
  | 25 => 5
  | 26 => 3
  | 27 => 3
  | 28 => 7
  | 29 => 3
  | 30 => 7
  | 31 => 11
  | 32 => 5
  | 33 => 3
  | 34 => 7
  | 35 => 5
  | 36 => 3
  | 37 => 5
  | 38 => 3
  | 39 => 3
  | 40 => 5
  | 41 => 11
  | 42 => 3
  | 43 => 7
  | 44 => 11
  | 45 => 31
  | 46 => 5
  | 47 => 3
  | 48 => 3
  | 49 => 7
  | 50 => 11
  | 51 => 19
  | 52 => 5
  | 53 => 3
  | 54 => 7
  | 55 => 11
  | 56 => 3
  | 57 => 3
  | 58 => 7
  | 59 => 5
  | 60 => 19
  | 61 => 5
  | 62 => 3
  | 63 => 7
  | 64 => 5
  | 65 => 5
  | 66 => 3
  | 67 => 7
  | 68 => 3
  | 69 => 3
  | 70 => 7
  | 71 => 3
  | 72 => 7
  | 73 => 11
  | 74 => 3
  | 75 => 7
  | _ => 3

private def checkPrime22 (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 484) &&
    (List.range 22).all (fun d => decide (d < 2 ∨ n < d * d ∨ n % d ≠ 0))

private lemma prime_of_checkPrime22 (n : ℕ) (hc : checkPrime22 n = true) : Nat.Prime n := by
  simp only [checkPrime22, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  rcases hc with ⟨⟨h2, hn⟩, hd⟩
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm2 hmlt hdiv => ?_⟩
  have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdiv
  by_cases h1 : m ≤ n / m
  · have hsq : m * m ≤ n := by nlinarith
    have hlt22 : m < 22 := by nlinarith
    have h := hd m hlt22
    have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hdiv
    omega
  · have hdiv' : n / m ∣ n := Nat.div_dvd_of_dvd hdiv
    have hge2 : 2 ≤ n / m := by nlinarith
    have hsq : (n / m) * (n / m) ≤ n := by nlinarith
    have hlt22 : n / m < 22 := by nlinarith
    have h := hd (n / m) hlt22
    have hmod : n % (n / m) = 0 := Nat.mod_eq_zero_of_dvd hdiv'
    omega

private def checkAt (i : ℕ) : Bool :=
  let m := 129 + 4 * i
  let p := witnessP i
  let q := m - 1 - p
  checkPrime22 p && checkPrime22 q && decide (p < q ∧ m = 1 + p + q)

private lemma all_check : (List.range 76).all checkAt = true := by decide

theorem OMA.solution :
    OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro m hlo hhi hmod _
  have hi : (m - 129) / 4 < 76 := by omega
  have hm : m = 129 + 4 * ((m - 129) / 4) := by omega
  have h := List.all_eq_true.mp all_check ((m - 129) / 4) (List.mem_range.mpr hi)
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hp, hq⟩, hlt, heq⟩
  rw [← hm] at hq hlt heq
  exact ⟨witnessP ((m - 129) / 4), m - 1 - witnessP ((m - 129) / 4),
    prime_of_checkPrime22 _ hp, prime_of_checkPrime22 _ hq, hlt, heq⟩
