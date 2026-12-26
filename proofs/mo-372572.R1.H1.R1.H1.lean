import OMAReductions.R_mo_372572_R1_H1_R1

-- Step mo-372572.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

open OMA.S_mo_372572

private def primes63 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

private def countP : ℕ → ℕ
  | 0 => 0
  | k + 1 => countP k + if k.Prime then 1 else 0

private lemma nat_count_eq_countP : ∀ k, Nat.count Nat.Prime k = countP k
  | 0 => by simp [Nat.count_zero, countP]
  | k + 1 => by
    rw [Nat.count_succ, countP, nat_count_eq_countP k]

private lemma countP_eq_of_not_prime (a : ℕ) :
    ∀ d, (∀ j < d, ¬ (a + j).Prime) → countP (a + d) = countP a
  | 0, _ => rfl
  | d + 1, h => by
    have hd : ¬ (a + d).Prime := h d (by omega)
    have ih := countP_eq_of_not_prime a d (fun j hj => h j (by omega))
    rw [show a + (d + 1) = (a + d) + 1 by omega, countP, if_neg hd, ih]
    omega

private lemma countP_step {a b : ℕ} (hab : a < b) (ha : a.Prime)
    (hmid : ∀ j < b - (a + 1), ¬ (a + 1 + j).Prime) :
    countP b = countP a + 1 := by
  have h1 : countP (a + 1) = countP a + 1 := by simp [countP, ha]
  have h2 := countP_eq_of_not_prime (a + 1) (b - (a + 1)) hmid
  rw [show a + 1 + (b - (a + 1)) = b by omega] at h2
  omega

private abbrev CheckStep (i : ℕ) : Prop :=
  (primes63.getD i 0).Prime ∧
  primes63.getD i 0 < primes63.getD (i + 1) 0 ∧
  ∀ j < primes63.getD (i + 1) 0 - (primes63.getD i 0 + 1), ¬ (primes63.getD i 0 + 1 + j).Prime

private lemma check_steps : ∀ i < 62, CheckStep i := by decide +kernel
private lemma prime_62 : (primes63.getD 62 0).Prime := by decide +kernel
private lemma countP_base : countP (primes63.getD 0 0) = 0 := by decide +kernel

private lemma countP_primes : ∀ i < 63, countP (primes63.getD i 0) = i
  | 0, _ => countP_base
  | i + 1, hi => by
    have hstep := check_steps i (by omega)
    have ih := countP_primes i (by omega)
    have h := countP_step hstep.2.1 hstep.1 hstep.2.2
    omega

private lemma p_eq_primes63 (i : ℕ) (hi : i < 63) : p i = primes63.getD i 0 := by
  have hpq : (primes63.getD i 0).Prime := by
    by_cases h : i < 62
    · exact (check_steps i h).1
    · rw [show i = 62 by omega]
      exact prime_62
  have hc : Nat.count Nat.Prime (primes63.getD i 0) = i := by
    rw [nat_count_eq_countP, countP_primes i hi]
  unfold p
  have hnth := Nat.nth_count hpq
  rw [hc] at hnth
  exact hnth

private lemma p_ge_307 (i : ℕ) (hi : 62 ≤ i) : 307 ≤ p i := by
  have h62 : p 62 = 307 := p_eq_primes63 62 (by omega)
  have hmono : Nat.nth Nat.Prime 62 ≤ Nat.nth Nat.Prime i :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi
  change p 62 ≤ p i at hmono
  omega

private lemma lt_next_prime : ∀ i < 61, i < primes63.getD (i + 1) 0 := by decide +kernel

private abbrev f1c (n : ℕ) : ℕ :=
  ((Finset.range 61).filter fun i =>
    primes63.getD (i + 1) 0 ≤ n ∧ primes63.getD i 0 % 3 ≠ primes63.getD (i + 1) 0 % 3).card

private abbrev f2c (n : ℕ) : ℕ :=
  ((Finset.range 61).filter fun i =>
    primes63.getD (i + 1) 0 ≤ n ∧ primes63.getD i 0 % 3 = primes63.getD (i + 1) 0 % 3).card

private lemma f1_eq_f1c (n : ℕ) (hn : n ≤ 300) : f1 n = f1c n := by
  unfold f1 f1c
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hle, hne⟩
    have hi61 : i < 61 := by
      by_contra hge
      have h307 := p_ge_307 (i + 1) (by omega)
      omega
    rw [p_eq_primes63 (i + 1) (by omega)] at hle hne
    rw [p_eq_primes63 i (by omega)] at hne
    exact ⟨hi61, hle, hne⟩
  · rintro ⟨hi61, hle, hne⟩
    have hin : i < n := lt_of_lt_of_le (lt_next_prime i hi61) hle
    rw [p_eq_primes63 i (by omega), p_eq_primes63 (i + 1) (by omega)]
    exact ⟨hin, hle, hne⟩

private lemma f2_eq_f2c (n : ℕ) (hn : n ≤ 300) : f2 n = f2c n := by
  unfold f2 f2c
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hle, heq⟩
    have hi61 : i < 61 := by
      by_contra hge
      have h307 := p_ge_307 (i + 1) (by omega)
      omega
    rw [p_eq_primes63 (i + 1) (by omega)] at hle heq
    rw [p_eq_primes63 i (by omega)] at heq
    exact ⟨hi61, hle, heq⟩
  · rintro ⟨hi61, hle, heq⟩
    have hin : i < n := lt_of_lt_of_le (lt_next_prime i hi61) hle
    rw [p_eq_primes63 i (by omega), p_eq_primes63 (i + 1) (by omega)]
    exact ⟨hin, hle, heq⟩

private lemma chk_0 : ∀ k < 50, f2c (0 + k) ≤ f1c (0 + k) := by decide +kernel
private lemma chk_1 : ∀ k < 50, f2c (50 + k) ≤ f1c (50 + k) := by decide +kernel
private lemma chk_2 : ∀ k < 50, f2c (100 + k) ≤ f1c (100 + k) := by decide +kernel
private lemma chk_3 : ∀ k < 50, f2c (150 + k) ≤ f1c (150 + k) := by decide +kernel
private lemma chk_4 : ∀ k < 50, f2c (200 + k) ≤ f1c (200 + k) := by decide +kernel
private lemma chk_5 : ∀ k < 51, f2c (250 + k) ≤ f1c (250 + k) := by decide +kernel

theorem OMA.solution : OMA.R_mo_372572_R1_H1_R1.H1 := by
  intro n hn
  rw [f1_eq_f1c n hn, f2_eq_f2c n hn]
  by_cases h0 : n < 50
  · have := chk_0 n h0; simpa using this
  · by_cases h1 : n < 100
    · have := chk_1 (n - 50) (by omega); rwa [show 50 + (n - 50) = n by omega] at this
    · by_cases h2 : n < 150
      · have := chk_2 (n - 100) (by omega); rwa [show 100 + (n - 100) = n by omega] at this
      · by_cases h3 : n < 200
        · have := chk_3 (n - 150) (by omega); rwa [show 150 + (n - 150) = n by omega] at this
        · by_cases h4 : n < 250
          · have := chk_4 (n - 200) (by omega); rwa [show 200 + (n - 200) = n by omega] at this
          · have := chk_5 (n - 250) (by omega); rwa [show 250 + (n - 250) = n by omega] at this
