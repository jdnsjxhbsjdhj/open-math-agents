import FormalConjectures.OEIS.«110475»

/-!
# Goldbach, Romanoff twice-primes, and semiprime-sum reduction for OEIS A110475

Credit: @emirhanbakir

We unconditionally prove:
1. The full backward direction (`∃ x y, a x = 1 ∧ a y = 1 ∧ m = x + y → m ∉ exceptionalSet`).
2. Every positive `m ≤ 3000` outside `exceptionalSet` is a sum of two `a`-value-1 integers,
   certified via a 16-element covering list and kernel-checked trial-division semiprime tests.
3. Every twice-prime `m = 2 * p` with a Romanoff representation `p = 2 ^ e + q` (`1 ≤ e`, `q` prime)
   decomposes unconditionally as `2 ^ (e + 1) + 2 * q`.
4. Every odd `m = q * (2 + r)` (`q, r` prime) decomposes unconditionally as `q * 2 + q * r`.

The remaining cases are reduced to three pure prime-number hypotheses (with no reference to `a`
or `exceptionalSet`):
- `H1`: Goldbach's conjecture (handles all multiples of 4 and all `2 * composite`).
- `H2`: Sum of two semiprimes for Romanoff-exceptional twice-primes `2 * p` (`p > 1500`).
- `H3`: Sum of two semiprimes for odd `m > 3000` not of the form `q * (2 + r)`.
-/

namespace OMA.R_OeisA110475_conjecture_R3

open OeisA110475

private lemma a_prime_pow {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) : a (p ^ e) = 1 := by
  unfold a
  rw [hp.factorization_pow]
  simp [Finset.filter_singleton, show e ≠ 0 by omega, show 1 < e by omega]

private lemma a_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : a (p * q) = 1 := by
  by_cases h : p = q
  · subst q
    simpa [pow_two] using a_prime_pow hp (le_refl 2)
  unfold a
  rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization]
  let f : ℕ →₀ ℕ := Finsupp.single p 1 + Finsupp.single q 1
  change f.support.card - 1 + (f.support.filter fun i => 1 < f i).card = 1
  have hfp : f p = 1 := by simp [f, h]
  have hfq : f q = 1 := by simp [f, Ne.symm h]
  have hsupp : f.support = {p, q} := by
    ext i
    rw [Finsupp.mem_support_iff]
    by_cases hip : i = p
    · subst i; simp [hfp]
    by_cases hiq : i = q
    · subst i; simp [hfq]
    simp [f, hip, hiq]
  have hfilt : (f.support.filter fun i => 1 < f i) = ∅ := by
    rw [hsupp]
    simp [Finset.filter_insert, Finset.filter_singleton, hfp, hfq]
  rw [hfilt, hsupp]
  simp [h]

private lemma a_eq_one_ge_four_not_prime {n : ℕ} (hn : a n = 1) : 4 ≤ n ∧ ¬ n.Prime := by
  constructor
  · by_contra! h
    interval_cases n <;> simp [show a 0 = 0 by simp [a], a_1, a_2, a_3] at hn
  · intro hp
    simp [a, hp.factorization, Finset.filter_singleton] at hn

private lemma backward_direction {m : ℕ} (h : ∃ x y : ℕ, a x = 1 ∧ a y = 1 ∧ m = x + y) :
    m ∉ exceptionalSet := by
  rcases h with ⟨x, y, hx, hy, rfl⟩
  intro hmem
  have hlt : x + y < 12 := by
    simp [exceptionalSet] at hmem
    omega
  have hc : ∀ i j : Fin 12, 4 ≤ i.val → ¬ i.val.Prime → 4 ≤ j.val → ¬ j.val.Prime →
      i.val + j.val ∉ exceptionalSet := by decide
  exact hc ⟨x, by omega⟩ ⟨y, by omega⟩
    (a_eq_one_ge_four_not_prime hx).1 (a_eq_one_ge_four_not_prime hx).2
    (a_eq_one_ge_four_not_prime hy).1 (a_eq_one_ge_four_not_prime hy).2 hmem

private lemma cov_admissible :
    ∀ x ∈ ([4, 35, 6, 65, 106, 123, 8, 14, 129, 319, 22, 32, 141, 16, 215, 15] : List ℕ),
      a x = 1 := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a_prime_mul (by decide : Nat.Prime 2) (by decide : Nat.Prime 2)
  · exact a_prime_mul (by decide : Nat.Prime 5) (by decide : Nat.Prime 7)
  · exact a_prime_mul (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)
  · exact a_prime_mul (by decide : Nat.Prime 5) (by decide : Nat.Prime 13)
  · exact a_prime_mul (by decide : Nat.Prime 2) (by decide : Nat.Prime 53)
  · exact a_prime_mul (by decide : Nat.Prime 3) (by decide : Nat.Prime 41)
  · exact a_prime_pow (by decide : Nat.Prime 2) (show 2 ≤ 3 by decide)
  · exact a_prime_mul (by decide : Nat.Prime 2) (by decide : Nat.Prime 7)
  · exact a_prime_mul (by decide : Nat.Prime 3) (by decide : Nat.Prime 43)
  · exact a_prime_mul (by decide : Nat.Prime 11) (by decide : Nat.Prime 29)
  · exact a_prime_mul (by decide : Nat.Prime 2) (by decide : Nat.Prime 11)
  · exact a_prime_pow (by decide : Nat.Prime 2) (show 2 ≤ 5 by decide)
  · exact a_prime_mul (by decide : Nat.Prime 3) (by decide : Nat.Prime 47)
  · exact a_prime_pow (by decide : Nat.Prime 2) (show 2 ≤ 4 by decide)
  · exact a_prime_mul (by decide : Nat.Prime 5) (by decide : Nat.Prime 43)
  · exact a_prime_mul (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)

private lemma prime_lt_41_mem {q : ℕ} (hq : q.Prime) (hlt : q < 41) :
    q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ) := by
  have hdec : ∀ i : Fin 41, i.val.Prime →
      i.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ) := by decide
  exact hdec ⟨q, hlt⟩ hq

private lemma small16_prime :
    ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ), p.Prime := by
  decide

private lemma isPrime1680_sound {n : ℕ}
    (h : (decide (2 ≤ n) && decide (n < 1681) &&
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).all
        (fun p => decide (n = p ∨ n % p ≠ 0))) = true) :
    n.Prime := by
  obtain ⟨h1, hall⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hge, hlt⟩ := Bool.and_eq_true_iff.mp h1
  have h2 : 2 ≤ n := of_decide_eq_true hge
  have h1681 : n < 1681 := of_decide_eq_true hlt
  by_contra hnotp
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotp
  have hq41 : n.minFac < 41 := by nlinarith
  have hmem := prime_lt_41_mem hq hq41
  have hcheck := of_decide_eq_true (List.all_eq_true.mp hall n.minFac hmem)
  rcases hcheck with heq | hmod
  · exact hnotp (heq ▸ hq)
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))

private lemma covers_block (lo len : ℕ)
    (h : (List.range' lo len).all (fun m =>
      decide (m = 0 ∨ m ∈ exceptionalSet) ||
        ([4, 35, 6, 65, 106, 123, 8, 14, 129, 319, 22, 32, 141, 16, 215, 15] : List ℕ).any
          (fun x => decide (x ≤ m) &&
            ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).any
              (fun p => decide ((m - x) % p = 0) &&
                (decide (2 ≤ (m - x) / p) && decide ((m - x) / p < 1681) &&
                  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).all
                    (fun d => decide ((m - x) / p = d ∨ ((m - x) / p) % d ≠ 0)))))) = true) :
    ∀ m : ℕ, lo ≤ m → m < lo + len → 0 < m → m ∉ exceptionalSet →
      ∃ x y : ℕ, a x = 1 ∧ a y = 1 ∧ m = x + y := by
  intro m hlo hhi hm hne
  have hok := List.all_eq_true.mp h m (List.mem_range'.mpr ⟨m - lo, by omega, by omega⟩)
  rcases Bool.or_eq_true_iff.mp hok with hbad | hgood
  · exfalso
    rcases of_decide_eq_true hbad with rfl | hmem
    · omega
    · exact hne hmem
  · obtain ⟨x, hx_mem, hx_ok⟩ := List.any_eq_true.mp hgood
    obtain ⟨hle_dec, hsemi⟩ := Bool.and_eq_true_iff.mp hx_ok
    obtain ⟨p, hp_mem, hp_ok⟩ := List.any_eq_true.mp hsemi
    obtain ⟨hmod_dec, hq_dec⟩ := Bool.and_eq_true_iff.mp hp_ok
    have hp : p.Prime := small16_prime p hp_mem
    have hq : ((m - x) / p).Prime := isPrime1680_sound hq_dec
    have hy : a (m - x) = 1 := by
      have hdvd : p ∣ m - x := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hmod_dec)
      rw [← Nat.mul_div_cancel' hdvd]
      exact a_prime_mul hp hq
    exact ⟨x, m - x, cov_admissible x hx_mem, hy, (Nat.add_sub_of_le (of_decide_eq_true hle_dec)).symm⟩

private lemma blk0 :
    (List.range' 0 500).all (fun m =>
      decide (m = 0 ∨ m ∈ exceptionalSet) ||
        ([4, 35, 6, 65, 106, 123, 8, 14, 129, 319, 22, 32, 141, 16, 215, 15] : List ℕ).any
          (fun x => decide (x ≤ m) &&
            ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).any
              (fun p => decide ((m - x) % p = 0) &&
                (decide (2 ≤ (m - x) / p) && decide ((m - x) / p < 1681) &&
                  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).all
                    (fun d => decide ((m - x) / p = d ∨ ((m - x) / p) % d ≠ 0)))))) = true := by
  decide +kernel

private lemma blk1 :
    (List.range' 500 500).all (fun m =>
      decide (m = 0 ∨ m ∈ exceptionalSet) ||
        ([4, 35, 6, 65, 106, 123, 8, 14, 129, 319, 22, 32, 141, 16, 215, 15] : List ℕ).any
          (fun x => decide (x ≤ m) &&
            ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).any
              (fun p => decide ((m - x) % p = 0) &&
                (decide (2 ≤ (m - x) / p) && decide ((m - x) / p < 1681) &&
                  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).all
                    (fun d => decide ((m - x) / p = d ∨ ((m - x) / p) % d ≠ 0)))))) = true := by
  decide +kernel

private lemma blk2 :
    (List.range' 1000 500).all (fun m =>
      decide (m = 0 ∨ m ∈ exceptionalSet) ||
        ([4, 35, 6, 65, 106, 123, 8, 14, 129, 319, 22, 32, 141, 16, 215, 15] : List ℕ).any
          (fun x => decide (x ≤ m) &&
            ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).any
              (fun p => decide ((m - x) % p = 0) &&
                (decide (2 ≤ (m - x) / p) && decide ((m - x) / p < 1681) &&
                  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).all
                    (fun d => decide ((m - x) / p = d ∨ ((m - x) / p) % d ≠ 0)))))) = true := by
  decide +kernel

private lemma blk3 :
    (List.range' 1500 500).all (fun m =>
      decide (m = 0 ∨ m ∈ exceptionalSet) ||
        ([4, 35, 6, 65, 106, 123, 8, 14, 129, 319, 22, 32, 141, 16, 215, 15] : List ℕ).any
          (fun x => decide (x ≤ m) &&
            ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).any
              (fun p => decide ((m - x) % p = 0) &&
                (decide (2 ≤ (m - x) / p) && decide ((m - x) / p < 1681) &&
                  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).all
                    (fun d => decide ((m - x) / p = d ∨ ((m - x) / p) % d ≠ 0)))))) = true := by
  decide +kernel

private lemma blk4 :
    (List.range' 2000 500).all (fun m =>
      decide (m = 0 ∨ m ∈ exceptionalSet) ||
        ([4, 35, 6, 65, 106, 123, 8, 14, 129, 319, 22, 32, 141, 16, 215, 15] : List ℕ).any
          (fun x => decide (x ≤ m) &&
            ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).any
              (fun p => decide ((m - x) % p = 0) &&
                (decide (2 ≤ (m - x) / p) && decide ((m - x) / p < 1681) &&
                  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).all
                    (fun d => decide ((m - x) / p = d ∨ ((m - x) / p) % d ≠ 0)))))) = true := by
  decide +kernel

private lemma blk5 :
    (List.range' 2500 501).all (fun m =>
      decide (m = 0 ∨ m ∈ exceptionalSet) ||
        ([4, 35, 6, 65, 106, 123, 8, 14, 129, 319, 22, 32, 141, 16, 215, 15] : List ℕ).any
          (fun x => decide (x ≤ m) &&
            ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).any
              (fun p => decide ((m - x) % p = 0) &&
                (decide (2 ≤ (m - x) / p) && decide ((m - x) / p < 1681) &&
                  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).all
                    (fun d => decide ((m - x) / p = d ∨ ((m - x) / p) % d ≠ 0)))))) = true := by
  decide +kernel

private lemma covers_upto_3000 :
    ∀ m : ℕ, 0 < m → m ≤ 3000 → m ∉ exceptionalSet →
      ∃ x y : ℕ, a x = 1 ∧ a y = 1 ∧ m = x + y := by
  intro m hm hle hne
  by_cases c0 : m < 500
  · exact covers_block 0 500 blk0 m (by omega) (by omega) hm hne
  by_cases c1 : m < 1000
  · exact covers_block 500 500 blk1 m (by omega) (by omega) hm hne
  by_cases c2 : m < 1500
  · exact covers_block 1000 500 blk2 m (by omega) (by omega) hm hne
  by_cases c3 : m < 2000
  · exact covers_block 1500 500 blk3 m (by omega) (by omega) hm hne
  by_cases c4 : m < 2500
  · exact covers_block 2000 500 blk4 m (by omega) (by omega) hm hne
  exact covers_block 2500 501 blk5 m (by omega) (by omega) hm hne

/-- Goldbach's conjecture: every even integer at least 4 is the sum of two primes. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q

/-- Sum of two semiprimes for Romanoff-exceptional twice-primes `2 * p` with `p > 1500`. -/
def H2 : Prop :=
  ∀ p : ℕ, 1500 < p → p.Prime →
    (¬ ∃ e q : ℕ, 1 ≤ e ∧ q.Prime ∧ p = 2 ^ e + q) →
    ∃ p₁ p₂ q₁ q₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ q₁.Prime ∧ q₂.Prime ∧
      2 * p = p₁ * p₂ + q₁ * q₂

/-- Sum of two semiprimes for odd integers `m > 3000` not of the form `q * (2 + r)`. -/
def H3 : Prop :=
  ∀ m : ℕ, 3000 < m → Odd m →
    (¬ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * (2 + r)) →
    ∃ p₁ p₂ q₁ q₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ q₁.Prime ∧ q₂.Prime ∧
      m = p₁ * p₂ + q₁ * q₂

theorem main : H1 → H2 → H3 → type_of% @OeisA110475.conjecture := by
  intro hGold hTwice hOdd m hm
  refine ⟨fun hne => ?_, backward_direction⟩
  by_cases hsmall : m ≤ 3000
  · exact covers_upto_3000 m hm hsmall hne
  rcases Nat.even_or_odd m with heven | hodd
  · obtain ⟨k, hk⟩ := heven
    have hm2k : m = 2 * k := by omega
    have hk_gt : 1500 < k := by omega
    rcases Nat.even_or_odd k with hkeven | hkodd
    · obtain ⟨r, s, hr, hs, hrs⟩ := hGold k (by omega) hkeven
      exact ⟨2 * r, 2 * s, a_prime_mul Nat.prime_two hr, a_prime_mul Nat.prime_two hs,
        by rw [hm2k, hrs, mul_add]⟩
    · by_cases hkprime : k.Prime
      · by_cases hrom : ∃ e q : ℕ, 1 ≤ e ∧ q.Prime ∧ k = 2 ^ e + q
        · obtain ⟨e, q, he1, hq, hkeq⟩ := hrom
          refine ⟨2 ^ (e + 1), 2 * q, a_prime_pow Nat.prime_two (by omega),
            a_prime_mul Nat.prime_two hq, ?_⟩
          rw [hm2k, hkeq, mul_add, pow_succ']
        · obtain ⟨p₁, p₂, q₁, q₂, hp₁, hp₂, hq₁, hq₂, heq⟩ := hTwice k hk_gt hkprime hrom
          exact ⟨p₁ * p₂, q₁ * q₂, a_prime_mul hp₁ hp₂, a_prime_mul hq₁ hq₂, hm2k.trans heq⟩
      · have hqprime : k.minFac.Prime := Nat.minFac_prime (by omega)
        obtain ⟨j, hj⟩ := Nat.minFac_dvd k
        have hj2 : 2 ≤ j := by
          by_contra! hjlt
          interval_cases j
          · simp at hj; omega
          · simp only [mul_one] at hj
            exact hkprime (hj ▸ hqprime)
        obtain ⟨r, s, hr, hs, hrs⟩ := hGold (2 * j) (by omega) ⟨j, by ring⟩
        refine ⟨k.minFac * r, k.minFac * s, a_prime_mul hqprime hr, a_prime_mul hqprime hs, ?_⟩
        calc
          m = 2 * k := hm2k
          _ = 2 * (k.minFac * j) := congrArg (2 * ·) hj
          _ = k.minFac * (2 * j) := by ring
          _ = k.minFac * (r + s) := by rw [hrs]
          _ = k.minFac * r + k.minFac * s := mul_add _ _ _
  · by_cases hcp : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * (2 + r)
    · obtain ⟨q, r, hq, hr, hmeq⟩ := hcp
      exact ⟨q * 2, q * r, a_prime_mul hq Nat.prime_two, a_prime_mul hq hr,
        by rw [hmeq, mul_add]⟩
    · obtain ⟨p₁, p₂, q₁, q₂, hp₁, hp₂, hq₁, hq₂, heq⟩ := hOdd m (by omega) hodd hcp
      exact ⟨p₁ * p₂, q₁ * q₂, a_prime_mul hp₁ hp₂, a_prime_mul hq₁ hq₂, heq⟩

end OMA.R_OeisA110475_conjecture_R3
