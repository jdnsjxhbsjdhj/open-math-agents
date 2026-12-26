import OMAReductions.R_oeis_a361301_R2_H2_R1

private def validPair (a r : ℕ) : Prop :=
  1 ≤ a ∧ Odd r ∧ Squarefree r ∧
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1)

private lemma prime_dvd_two_primes {q p₁ p₂ : ℕ} (hq : q.Prime) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hd : q ∣ p₁ * p₂) : q = p₁ ∨ q = p₂ := by
  rcases hq.dvd_mul.mp hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp₁).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hp₂).mp h)

private lemma valid_1_1 : validPair 1 1 := by
  refine ⟨by norm_num, ⟨0, by norm_num⟩, squarefree_one, by intro h; omega, ?_⟩
  intro q hq hd; exact absurd (Nat.le_of_dvd (by norm_num) hd) (by have := hq.two_le; omega)

private lemma filter_primeFactors_single {r : ℕ} (hr : r.Prime) :
    r.primeFactors.filter (· < r) = ∅ := by
  ext s
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false, not_and]
  intro ⟨hs, hd, _⟩ hlt
  have := (Nat.prime_dvd_prime_iff_eq hs hr).mp hd
  omega

private lemma filter_primeFactors_double_lo {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hlt : p₁ < p₂) : (p₁ * p₂).primeFactors.filter (· < p₁) = ∅ := by
  ext s
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false, not_and]
  intro ⟨hs, hd, _⟩ h
  rcases prime_dvd_two_primes hs hp₁ hp₂ hd with rfl | rfl <;> omega

private lemma filter_primeFactors_double_hi {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hlt : p₁ < p₂) : (p₁ * p₂).primeFactors.filter (· < p₂) = {p₁} := by
  ext s
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hs, hd, _⟩, h⟩
    rcases prime_dvd_two_primes hs hp₁ hp₂ hd with rfl | rfl
    · rfl
    · omega
  · intro hs
    rw [hs]
    exact ⟨⟨hp₁, dvd_mul_right p₁ p₂, mul_ne_zero hp₁.ne_zero hp₂.ne_zero⟩, hlt⟩

private lemma valid_single {a r : ℕ} (ha : 1 ≤ a) (hr : r.Prime) (hodd : Odd r)
    (h2a : 2 ≤ a → 2 ^ a < r)
    (hchain : r ≤ (∑ d ∈ (2 ^ a).divisors, d) + 1) :
    validPair a r := by
  refine ⟨ha, hodd, hr.squarefree, ?_, ?_⟩
  · intro h2
    refine ⟨hr.one_lt, fun q hq hd => ?_⟩
    have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hd
    subst hqr; exact h2a h2
  · intro q hq hd
    have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hd
    subst hqr
    rw [filter_primeFactors_single hr, Finset.prod_empty, mul_one]
    exact hchain

private lemma valid_double {a p₁ p₂ : ℕ} (ha : 1 ≤ a) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hlt : p₁ < p₂) (hodd : Odd (p₁ * p₂))
    (h2a : 2 ≤ a → 2 ^ a < p₁ ∧ 2 ^ a < p₂)
    (hc₁ : p₁ ≤ (∑ d ∈ (2 ^ a).divisors, d) + 1)
    (hc₂ : p₂ ≤ (∑ d ∈ (2 ^ a * p₁).divisors, d) + 1) :
    validPair a (p₁ * p₂) := by
  have hsf : Squarefree (p₁ * p₂) :=
    (Nat.squarefree_mul ((Nat.coprime_primes hp₁ hp₂).mpr (ne_of_lt hlt))).mpr
      ⟨hp₁.squarefree, hp₂.squarefree⟩
  refine ⟨ha, hodd, hsf, ?_, ?_⟩
  · intro h2
    refine ⟨by have := hp₁.two_le; have := hp₂.two_le; nlinarith, fun q hq hd => ?_⟩
    rcases prime_dvd_two_primes hq hp₁ hp₂ hd with rfl | rfl
    · exact (h2a h2).1
    · exact (h2a h2).2
  · intro q hq hd
    rcases prime_dvd_two_primes hq hp₁ hp₂ hd with rfl | rfl
    · rw [filter_primeFactors_double_lo hp₁ hp₂ hlt, Finset.prod_empty, mul_one]
      exact hc₁
    · rw [filter_primeFactors_double_hi hp₁ hp₂ hlt, Finset.prod_singleton]
      exact hc₂

private def pairs : List (ℕ × ℕ) :=
  [(1, 1), (1, 3), (2, 5), (2, 7), (1, 15), (1, 21), (1, 33), (1, 39), (3, 11), (3, 13), (2, 35)]

private lemma pairs_valid (idx : Fin pairs.length) :
    validPair (pairs.get idx).1 (pairs.get idx).2 := by
  fin_cases idx
  · exact valid_1_1
  · exact valid_single (a := 1) (r := 3) (by norm_num) (by decide) ⟨1, by norm_num⟩ (by intro _; norm_num) (by decide)
  · exact valid_single (a := 2) (r := 5) (by norm_num) (by decide) ⟨2, by norm_num⟩ (by intro _; norm_num) (by decide)
  · exact valid_single (a := 2) (r := 7) (by norm_num) (by decide) ⟨3, by norm_num⟩ (by intro _; norm_num) (by decide)
  · exact valid_double (a := 1) (p₁ := 3) (p₂ := 5) (by norm_num) (by decide) (by decide) (by norm_num) ⟨7, by norm_num⟩ (by intro _; norm_num) (by decide) (by decide)
  · exact valid_double (a := 1) (p₁ := 3) (p₂ := 7) (by norm_num) (by decide) (by decide) (by norm_num) ⟨10, by norm_num⟩ (by intro _; norm_num) (by decide) (by decide)
  · exact valid_double (a := 1) (p₁ := 3) (p₂ := 11) (by norm_num) (by decide) (by decide) (by norm_num) ⟨16, by norm_num⟩ (by intro _; norm_num) (by decide) (by decide)
  · exact valid_double (a := 1) (p₁ := 3) (p₂ := 13) (by norm_num) (by decide) (by decide) (by norm_num) ⟨19, by norm_num⟩ (by intro _; norm_num) (by decide) (by decide)
  · exact valid_single (a := 3) (r := 11) (by norm_num) (by decide) ⟨5, by norm_num⟩ (by intro _; norm_num) (by decide)
  · exact valid_single (a := 3) (r := 13) (by norm_num) (by decide) ⟨6, by norm_num⟩ (by intro _; norm_num) (by decide)
  · exact valid_double (a := 2) (p₁ := 5) (p₂ := 7) (by norm_num) (by decide) (by decide) (by norm_num) ⟨17, by norm_num⟩ (by intro _; norm_num) (by decide) (by decide)

private def checkPair (n idx : ℕ) : Bool :=
  if h : idx < pairs.length then
    let ar := pairs.get ⟨idx, h⟩
    let m := 2 ^ ar.1 * ar.2
    let t := 2 * n + 1
    decide (m < t) && decide (Nat.Prime (t - m))
  else false

private def checkList : ℕ → List ℕ → Bool
  | _, [] => true
  | n, idx :: rest => checkPair n idx && checkList (n + 1) rest

private lemma checkList_spec :
    ∀ (start : ℕ) (L : List ℕ) (k : ℕ),
      k < L.length → checkList start L = true → ∃ idx, checkPair (start + k) idx = true
  | _, [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | start, idx :: rest, 0, _, h => by
    simp only [checkList, Bool.and_eq_true, Nat.add_zero] at h ⊢
    exact ⟨idx, h.1⟩
  | start, _ :: rest, k + 1, hk, h => by
    simp only [checkList, Bool.and_eq_true] at h
    have hk' : k < rest.length := by simpa using hk
    have := checkList_spec (start + 1) rest k hk' h.2
    rwa [show start + 1 + k = start + (k + 1) by omega] at this

private def w1 : List ℕ := [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 0, 3, 0, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 1, 1, 0, 3, 0, 0, 1, 1, 0, 4, 0, 2, 1, 0, 2, 1, 4, 0, 3, 0, 0, 1, 0, 0, 1, 0, 2, 1, 2, 2, 3, 2, 0, 3, 0, 3, 1, 0, 0, 1, 1, 2, 5, 0, 0, 1, 1, 0, 4, 1, 0, 3, 0, 2, 1, 0, 2, 1, 0, 0, 1, 1, 8, 3, 0, 0, 1, 0, 0, 1]
private def w2 : List ℕ := [1, 3, 3, 2, 0, 5, 1, 2, 3, 4, 0, 3, 0, 0, 1, 0, 8, 1, 0, 0, 1, 1, 2, 3, 0, 3, 1, 0, 2, 1, 0, 3, 1, 0, 0, 1, 1, 0, 4, 0, 0, 1, 1, 2, 4, 0, 2, 1, 2, 2, 3, 4, 0, 3, 0, 0, 1, 0, 3, 1, 5, 2, 6, 2, 0, 3, 1, 0, 3, 1, 3, 4, 0, 0, 1, 0, 2, 1, 0, 10, 1, 2, 0, 7, 1, 0, 3, 1, 0, 4, 0, 2, 1, 0, 2, 1, 4, 0, 3, 0]
private def w3 : List ℕ := [8, 1, 2, 0, 4, 1, 2, 4, 0, 0, 1, 1, 2, 4, 0, 0, 1, 1, 0, 5, 0, 3, 1, 0, 2, 1, 7, 0, 3, 0, 0, 1, 0, 3, 1, 5, 2, 4, 0, 2, 1, 2, 0, 3, 0, 3, 1, 2, 0, 5, 0, 2, 1, 0, 9, 1, 4, 2, 4, 0, 0, 1, 1, 3, 4, 7, 3, 4, 2, 0, 5, 1, 0, 3, 1, 8, 6, 0, 2, 1, 0, 2, 1, 0, 0, 1, 1, 0, 7, 1, 3, 4, 0, 2, 1, 0, 2, 1, 0, 0, 1]

set_option maxRecDepth 4000 in
private lemma check_w1 : checkList 2 w1 = true := by decide +kernel
set_option maxRecDepth 4000 in
private lemma check_w2 : checkList 102 w2 = true := by decide +kernel
set_option maxRecDepth 4000 in
private lemma check_w3 : checkList 202 w3 = true := by decide +kernel

private lemma exists_of_checkPair {n idx : ℕ} (hc : checkPair n idx = true) :
    ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
      (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
      (∀ q : ℕ, q.Prime → q ∣ r →
        q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
      2 * n + 1 = 2 ^ a * r + p := by
  simp only [checkPair] at hc
  split at hc
  · rename_i hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    set ar := pairs.get ⟨idx, hlt⟩
    have hv := pairs_valid ⟨idx, hlt⟩
    refine ⟨2 * n + 1 - 2 ^ ar.1 * ar.2, ar.1, ar.2, hc.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2, ?_⟩
    omega
  · simp at hc

theorem OMA.solution : OMA.R_oeis_a361301_R2_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h1 : n < 102
  · obtain ⟨idx, hc⟩ := checkList_spec 2 w1 (n - 2) (by have : w1.length = 100 := rfl; omega) check_w1
    rw [show 2 + (n - 2) = n by omega] at hc
    exact exists_of_checkPair hc
  · by_cases h2 : n < 202
    · obtain ⟨idx, hc⟩ := checkList_spec 102 w2 (n - 102) (by have : w2.length = 100 := rfl; omega) check_w2
      rw [show 102 + (n - 102) = n by omega] at hc
      exact exists_of_checkPair hc
    · obtain ⟨idx, hc⟩ := checkList_spec 202 w3 (n - 202) (by have : w3.length = 101 := rfl; omega) check_w3
      rw [show 202 + (n - 202) = n by omega] at hc
      exact exists_of_checkPair hc
