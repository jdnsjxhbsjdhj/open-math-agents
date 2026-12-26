import OMAReductions.R_SternPrime_isSternPrime_iff_R2

/-
Proof of SternPrime.isSternPrime_iff.R2.H1.

Every prime `q < 50000` outside `{2, 3, 17, 137, 227, 977, 1187, 1493}` admits a representation
`q = p + 2 * b ^ 2` with `p` prime and `1 ≤ b ≤ 87`. Certified via trial division by the 47 odd
primes `≤ 223` (`50175 < 227 ^ 2 = 51529`) and power-of-two divide-and-conquer blocks verified
by kernel `rfl`.

Credit: @seionwon
-/

namespace SternPrimeR2H1Proof

def oddPrimes223 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

lemma oddPrimes223_prime : ∀ p ∈ oddPrimes223, Nat.Prime p := by
  intro p hp
  simp only [oddPrimes223, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | k + 1, lo => allPow2 f k lo && allPow2 f k (lo + 2 ^ k)

lemma allPow2_sound (f : ℕ → Bool) :
    ∀ (k lo : ℕ), allPow2 f k lo = true → ∀ x : ℕ, lo ≤ x → x < lo + 2 ^ k → f x = true
  | 0, lo, h, x, hxlo, hxhi => by
      have : x = lo := by omega
      subst this
      exact h
  | k + 1, lo, h, x, hxlo, hxhi => by
      simp only [allPow2, Bool.and_eq_true] at h
      rw [Nat.pow_succ] at hxhi
      by_cases hx : x < lo + 2 ^ k
      · exact allPow2_sound f k lo h.1 x hxlo hx
      · exact allPow2_sound f k (lo + 2 ^ k) h.2 x (by omega) (by omega)

def checkSmall226 (q : ℕ) : Bool :=
  !Nat.ble q 226 ||
  Nat.blt q 3 ||
  Nat.beq (q % 2) 0 ||
  oddPrimes223.any (fun p => Nat.beq p q) ||
  ([3, 5, 7, 11, 13] : List ℕ).any (fun d => Nat.blt d q && Nat.beq (q % d) 0)

lemma checkSmall226_all : allPow2 checkSmall226 8 0 = true := rfl

lemma mem_oddPrimes223_of_prime {q : ℕ} (hq : q.Prime) (hodd : q % 2 = 1) (hle : q ≤ 226) :
    q ∈ oddPrimes223 := by
  have h := allPow2_sound checkSmall226 8 0 checkSmall226_all q (Nat.zero_le _) (by omega)
  simp only [checkSmall226, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, List.any_eq_true,
    Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with (((hgt | hlt) | heven) | ⟨p, hp, rfl⟩) | ⟨d, hd, hdlt, hdmod⟩
  · have hle_b : Nat.ble q 226 = true := Nat.ble_eq.mpr hle
    rw [hle_b] at hgt; cases hgt
  · have := hq.two_le; omega
  · omega
  · exact hp
  · have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hdmod
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | heq <;> omega

def isOddPrime223 (m : ℕ) : Bool :=
  Nat.ble 3 m && Nat.beq (m % 2) 1 &&
    oddPrimes223.all (fun p => Nat.ble m p || !(Nat.beq (m % p) 0))

lemma isOddPrime223_sound {m : ℕ} (hm : m < 51529) (h : isOddPrime223 m = true) : m.Prime := by
  unfold isOddPrime223 at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨hm3, hmod2⟩, hall⟩ := h
  by_contra hnp
  have hq_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hq_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hq_le : m.minFac ≤ 226 := by nlinarith
  have hq_lt : m.minFac < m := by
    have h2 := hq_prime.two_le
    nlinarith
  have hq_odd : m.minFac % 2 = 1 := by
    by_contra hne
    have h2dvd : 2 ∣ m.minFac := Nat.dvd_of_mod_eq_zero (by omega)
    have : 2 ∣ m := dvd_trans h2dvd hq_dvd
    omega
  have hq_mem : m.minFac ∈ oddPrimes223 := mem_oddPrimes223_of_prime hq_prime hq_odd hq_le
  rcases hall m.minFac hq_mem with hle | hmod
  · omega
  · have h0 : Nat.beq (m % m.minFac) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hq_dvd)
    rw [h0] at hmod
    cases hmod

lemma isOddPrime223_complete {m : ℕ} (hp : m.Prime) (hodd : m % 2 = 1) :
    isOddPrime223 m = true := by
  unfold isOddPrime223
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq, Nat.beq_eq]
  refine ⟨⟨?_, hodd⟩, fun p hp_mem => ?_⟩
  · have := hp.two_le; omega
  · by_cases hmp : m ≤ p
    · exact Or.inl hmp
    · right
      cases hmod : Nat.beq (m % p) 0
      · rfl
      · exfalso
        have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hmod)
        have hpp : p.Prime := oddPrimes223_prime p hp_mem
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | hpm
        · exact hpp.ne_one h1
        · omega

def bList : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87]

lemma bList_pos : ∀ b ∈ bList, 1 ≤ b := by
  intro b hb
  have h : bList.all (fun x => Nat.ble 1 x) = true := rfl
  exact Nat.ble_eq.mp (List.all_eq_true.mp h b hb)

def checkOdd (k : ℕ) : Bool :=
  let q := 2 * k + 1
  !isOddPrime223 q ||
  Nat.beq q 3 || Nat.beq q 17 || Nat.beq q 137 || Nat.beq q 227 ||
  Nat.beq q 977 || Nat.beq q 1187 || Nat.beq q 1493 ||
  bList.any (fun b => Nat.blt (2 * b * b) q && isOddPrime223 (q - 2 * b * b))

lemma blk0 : allPow2 checkOdd 11 0 = true := rfl
lemma blk1 : allPow2 checkOdd 11 2048 = true := rfl
lemma blk2 : allPow2 checkOdd 11 4096 = true := rfl
lemma blk3 : allPow2 checkOdd 11 6144 = true := rfl
lemma blk4 : allPow2 checkOdd 11 8192 = true := rfl
lemma blk5 : allPow2 checkOdd 11 10240 = true := rfl
lemma blk6 : allPow2 checkOdd 11 12288 = true := rfl
lemma blk7 : allPow2 checkOdd 11 14336 = true := rfl
lemma blk8 : allPow2 checkOdd 11 16384 = true := rfl
lemma blk9 : allPow2 checkOdd 11 18432 = true := rfl
lemma blk10 : allPow2 checkOdd 11 20480 = true := rfl
lemma blk11 : allPow2 checkOdd 11 22528 = true := rfl
lemma blk12 : allPow2 checkOdd 9 24576 = true := rfl

lemma checkOdd_all {k : ℕ} (hk : k < 25000) : checkOdd k = true := by
  by_cases h0 : k < 2048
  · exact allPow2_sound checkOdd 11 0 blk0 k (by omega) (by omega)
  ·
    by_cases h1 : k < 4096
    · exact allPow2_sound checkOdd 11 2048 blk1 k (by omega) (by omega)
    ·
      by_cases h2 : k < 6144
      · exact allPow2_sound checkOdd 11 4096 blk2 k (by omega) (by omega)
      ·
        by_cases h3 : k < 8192
        · exact allPow2_sound checkOdd 11 6144 blk3 k (by omega) (by omega)
        ·
          by_cases h4 : k < 10240
          · exact allPow2_sound checkOdd 11 8192 blk4 k (by omega) (by omega)
          ·
            by_cases h5 : k < 12288
            · exact allPow2_sound checkOdd 11 10240 blk5 k (by omega) (by omega)
            ·
              by_cases h6 : k < 14336
              · exact allPow2_sound checkOdd 11 12288 blk6 k (by omega) (by omega)
              ·
                by_cases h7 : k < 16384
                · exact allPow2_sound checkOdd 11 14336 blk7 k (by omega) (by omega)
                ·
                  by_cases h8 : k < 18432
                  · exact allPow2_sound checkOdd 11 16384 blk8 k (by omega) (by omega)
                  ·
                    by_cases h9 : k < 20480
                    · exact allPow2_sound checkOdd 11 18432 blk9 k (by omega) (by omega)
                    ·
                      by_cases h10 : k < 22528
                      · exact allPow2_sound checkOdd 11 20480 blk10 k (by omega) (by omega)
                      ·
                        by_cases h11 : k < 24576
                        · exact allPow2_sound checkOdd 11 22528 blk11 k (by omega) (by omega)
                        · exact allPow2_sound checkOdd 9 24576 blk12 k (by omega) (by omega)

end SternPrimeR2H1Proof

theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R2.H1 := by
  intro q hlt ⟨hq_prime, hno⟩
  by_cases h2 : q = 2
  · subst h2; simp
  · have hodd_p : Odd q := hq_prime.odd_of_ne_two h2
    obtain ⟨k, rfl⟩ := hodd_p
    have hk_lt : k < 25000 := by omega
    have hchk := SternPrimeR2H1Proof.checkOdd_all hk_lt
    simp only [SternPrimeR2H1Proof.checkOdd, Bool.or_eq_true, Bool.not_eq_true',
      Nat.beq_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at hchk
    have hqp_b : SternPrimeR2H1Proof.isOddPrime223 (2 * k + 1) = true :=
      SternPrimeR2H1Proof.isOddPrime223_complete hq_prime (by omega)
    rcases hchk with (((((((hnp | h3) | h17) | h137) | h227) | h977) | h1187) | h1493) | ⟨b, hb_mem, hlt_b, hp_b⟩
    · rw [hqp_b] at hnp; cases hnp
    · rw [h3]; simp
    · rw [h17]; simp
    · rw [h137]; simp
    · rw [h227]; simp
    · rw [h977]; simp
    · rw [h1187]; simp
    · rw [h1493]; simp
    · exfalso
      have hp_prime : (2 * k + 1 - 2 * b * b).Prime :=
        SternPrimeR2H1Proof.isOddPrime223_sound (by omega) hp_b
      have hb_pos : 1 ≤ b := SternPrimeR2H1Proof.bList_pos b hb_mem
      have hsq : 2 * b ^ 2 = 2 * b * b := by ring
      exact hno ⟨2 * k + 1 - 2 * b * b, b, hp_prime, hb_pos, by omega⟩
