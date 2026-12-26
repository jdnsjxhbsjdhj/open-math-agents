import OMAReductions.R_oeis_a231557_R1_H2_R1_H1_R1

-- Step oeis-a231557.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a231557.R1.H2.R1.H1.R1
-- Credit: @justinehler

namespace OeisA231557R1H2R1H1R1H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isSmallPrime (n : ℕ) : Bool :=
  2 ≤ n && n < 1369 && smallPrimes.all (fun d => d ≥ n || n % d != 0)

private theorem smallPrimes_complete : ∀ p ≤ 36, p.Prime → p ∈ smallPrimes := by
  intro p hle hp
  interval_cases p <;> simp [smallPrimes] at hp ⊢ <;> norm_num at hp

private theorem prime_of_isSmallPrime {n : ℕ} (h : isSmallPrime n = true) : n.Prime := by
  simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨h2, hlt⟩, hdiv⟩
  by_contra hnp
  have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hle : Nat.minFac n ≤ 36 := by nlinarith
  have hmem : Nat.minFac n ∈ smallPrimes := smallPrimes_complete _ hle hp
  have hd := hdiv _ hmem
  have hmin_lt : Nat.minFac n < n :=
    lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hp))
  have hmod : n % Nat.minFac n = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases hd with hge | hne
  · omega
  · exact hne hmod

private def powModAcc (fuel base exp acc n : ℕ) : ℕ :=
  match fuel with
  | 0 => acc % n
  | fuel + 1 =>
    if exp == 0 then acc % n
    else
      let acc' := if exp % 2 == 1 then (acc * base) % n else acc
      powModAcc fuel ((base * base) % n) (exp / 2) acc' n

private theorem powModAcc_eq (fuel base exp acc n : ℕ) (h : exp < 2 ^ fuel) :
    powModAcc fuel base exp acc n = (acc * base ^ exp) % n := by
  induction fuel generalizing base exp acc with
  | zero =>
    have he : exp = 0 := by omega
    simp [powModAcc, he]
  | succ k ih =>
    unfold powModAcc
    by_cases he : exp = 0
    · simp [he]
    · have hhalf : exp / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      simp only [beq_iff_eq, he, ↓reduceIte]
      rw [ih ((base * base) % n) (exp / 2) _ hhalf]
      have hpow_mod : ((base * base) % n) ^ (exp / 2) % n = (base * base) ^ (exp / 2) % n := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hdecomp : exp = 2 * (exp / 2) + 1 := by omega
        calc (((acc * base) % n) * ((base * base) % n) ^ (exp / 2)) % n
            = (((acc * base) % n) * (((base * base) % n) ^ (exp / 2) % n)) % n := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (((acc * base) % n) * ((base * base) ^ (exp / 2) % n)) % n := by
                rw [hpow_mod]
          _ = ((acc * base) * (base * base) ^ (exp / 2)) % n := by
                rw [← Nat.mul_mod]
          _ = (acc * base ^ (2 * (exp / 2) + 1)) % n := by
                congr 1; rw [pow_add, pow_one, pow_mul, sq]; ring
          _ = (acc * base ^ exp) % n := by rw [← hdecomp]
      · simp only [hodd, ↓reduceIte]
        have hdecomp : exp = 2 * (exp / 2) := by omega
        calc (acc * ((base * base) % n) ^ (exp / 2)) % n
            = (acc * (((base * base) % n) ^ (exp / 2) % n)) % n := by
                simp only [Nat.mul_mod, Nat.mod_mod]
          _ = (acc * ((base * base) ^ (exp / 2) % n)) % n := by
                rw [hpow_mod]
          _ = (acc * (base * base) ^ (exp / 2)) % n := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (acc * base ^ (2 * (exp / 2))) % n := by
                congr 1; rw [pow_mul, sq]
          _ = (acc * base ^ exp) % n := by rw [← hdecomp]

private def powMod (a e n : ℕ) : ℕ :=
  powModAcc 64 (a % n) e 1 n

private theorem powMod_eq (a e n : ℕ) (he : e < 2 ^ 64) : powMod a e n = a ^ e % n := by
  unfold powMod
  rw [powModAcc_eq 64 (a % n) e 1 n he, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

private inductive Cert
  | small (p : ℕ)
  | lucas (p a : ℕ) (factors : List (Cert × ℕ))

private def Cert.p : Cert → ℕ
  | .small p => p
  | .lucas p _ _ => p

private def prodPowers : List (Cert × ℕ) → ℕ
  | [] => 1
  | (c, k) :: rest => c.p ^ k * prodPowers rest

mutual
private def checkCert : Cert → Bool
  | .small p => isSmallPrime p
  | .lucas p a fs =>
    2 ≤ p &&
    p < 2 ^ 64 &&
    a < p &&
    prodPowers fs == p - 1 &&
    powMod a (p - 1) p == 1 &&
    checkFactors p a fs

private def checkFactors (p a : ℕ) : List (Cert × ℕ) → Bool
  | [] => true
  | (c, k) :: rest =>
    checkCert c &&
    0 < k &&
    (powMod a ((p - 1) / c.p) p != 1) &&
    checkFactors p a rest
end

private theorem prime_dvd_of_dvd_prodPowers {q : ℕ} (hq : q.Prime) :
    ∀ {fs : List (Cert × ℕ)},
      (∀ c k, (c, k) ∈ fs → c.p.Prime) →
      q ∣ prodPowers fs →
      ∃ c k, (c, k) ∈ fs ∧ q = c.p
  | [], _, hd => by
    have := Nat.eq_one_of_dvd_one hd
    exact absurd this hq.ne_one
  | (c, k) :: rest, hp, hd => by
    simp only [prodPowers] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · have hqd : q ∣ c.p := hq.dvd_of_dvd_pow h1
      have hcp : c.p.Prime := hp c k (by simp)
      exact ⟨c, k, by simp, (Nat.prime_dvd_prime_iff_eq hq hcp).mp hqd⟩
    · rcases prime_dvd_of_dvd_prodPowers hq (fun c' k' hm => hp c' k' (by simp [hm])) h2 with
        ⟨c', k', hm, heq⟩
      exact ⟨c', k', by simp [hm], heq⟩

mutual
private theorem checkFactors_sound (p a : ℕ) :
    ∀ fs : List (Cert × ℕ),
      checkFactors p a fs = true →
      ∀ c k, (c, k) ∈ fs → c.p.Prime ∧ powMod a ((p - 1) / c.p) p ≠ 1
  | [], _, c, k, hm => by cases hm
  | (c, k) :: rest, h, c', k', hm => by
    simp only [checkFactors, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨hc, _⟩, hpow⟩, htl⟩
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨checkCert_sound c hc, hpow⟩
    · exact checkFactors_sound p a rest htl c' k' hm'

private theorem checkCert_sound : ∀ c : Cert, checkCert c = true → c.p.Prime
  | .small p, h => prime_of_isSmallPrime h
  | .lucas p a fs, h => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hp2, hplt⟩, _⟩, hprod⟩, hfermat⟩, hfs⟩
    have : Fact (1 < p) := ⟨by omega⟩
    have hcert := checkFactors_sound p a fs hfs
    have hlt64 : p - 1 < 2 ^ 64 := by omega
    have hfermat_zmod : (a : ZMod p) ^ (p - 1) = 1 := by
      rw [powMod_eq a (p - 1) p hlt64] at hfermat
      have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((a ^ (p - 1) % p : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _).symm
      rw [← Nat.cast_pow, hcast, hfermat, Nat.cast_one]
    refine lucas_primality p (a : ZMod p) hfermat_zmod ?_
    intro q hq hdvd
    rw [← hprod] at hdvd
    rcases prime_dvd_of_dvd_prodPowers hq (fun c k hm => (hcert c k hm).1) hdvd with ⟨c, k, hm, rfl⟩
    have hne : powMod a ((p - 1) / c.p) p ≠ 1 := (hcert c k hm).2
    have hdiv_lt : (p - 1) / c.p < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt64
    rw [powMod_eq a ((p - 1) / c.p) p hdiv_lt] at hne
    intro heq
    have hcast : ((a ^ ((p - 1) / c.p) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa [Nat.cast_pow] using heq
    have hmod_eq : a ^ ((p - 1) / c.p) % p = 1 % p :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1] at hmod_eq
    exact hne hmod_eq
end

private def certs : List Cert := [
  .lucas 8589934741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 1319, 1), (.lucas 108541 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1), (.small 67, 1)], 1)],
  .lucas 32957 12 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 107, 1)],
  .lucas 8387 2 [(.small 2, 1), (.small 7, 1), (.small 599, 1)],
  .lucas 576460752303423649 11 [(.small 2, 5), (.small 3, 1), (.lucas 10427867 2 [(.small 2, 1), (.small 113, 1), (.lucas 46141 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 769, 1)], 1)], 1), (.lucas 575841589 13 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.lucas 360803 2 [(.small 2, 1), (.small 13, 1), (.lucas 13877 2 [(.small 2, 2), (.lucas 3469 2 [(.small 2, 2), (.small 3, 1), (.small 17, 2)], 1)], 1)], 1)], 1)],
  .lucas 2297 5 [(.small 2, 3), (.small 7, 1), (.small 41, 1)],
  .lucas 2311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)],
  .lucas 2333 2 [(.small 2, 2), (.small 11, 1), (.small 53, 1)],
  .lucas 2351 13 [(.small 2, 1), (.small 5, 2), (.small 47, 1)],
  .lucas 2371 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 79, 1)],
  .lucas 33091 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 1103, 1)],
  .lucas 8543 5 [(.small 2, 1), (.lucas 4271 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 61, 1)], 1)],
  .lucas 131431 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 337, 1)],
  .lucas 2423 5 [(.small 2, 1), (.small 7, 1), (.small 173, 1)],
  .lucas 2147484007 5 [(.small 2, 1), (.small 3, 2), (.small 19, 1), (.small 59, 1), (.lucas 106427 2 [(.small 2, 1), (.small 127, 1), (.small 419, 1)], 1)],
  .lucas 33151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.small 17, 1)],
  .lucas 2447 5 [(.small 2, 1), (.small 1223, 1)],
  .lucas 131479 12 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 1289, 1)],
  .lucas 33199 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 503, 1)],
  .lucas 8389039 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.lucas 199739 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 1297, 1)], 1)]
]

private theorem certs_valid : certs.all checkCert = true := by decide

private theorem big_prime_of_mem_certs {p : ℕ} (h : ∃ c ∈ certs, c.p = p) : p.Prime := by
  rcases h with ⟨c, hc, rfl⟩
  exact checkCert_sound c (List.all_eq_true.mp certs_valid c hc)

private def witnessTable : List (ℕ × ℕ) := [
  (165, 2), (171, 2), (183, 16), (185, 2), (201, 2), (203, 2), (205, 7), (209, 6), (213, 2), (215, 2), (217, 3), (221, 29), (231, 2), (243, 2), (245, 2), (249, 4), (255, 2), (261, 5), (275, 5), (285, 2), (287, 2), (291, 2), (295, 4), (297, 5), (299, 3), (301, 3), (305, 2), (315, 5), (319, 3), (321, 2), (323, 2), (325, 4), (329, 3), (335, 5), (339, 7), (341, 2), (351, 4), (357, 2), (361, 4), (365, 6), (371, 2), (377, 8), (381, 4), (387, 5), (391, 15), (395, 2), (399, 7), (403, 3), (407, 2), (411, 5), (413, 2), (423, 2), (425, 8), (437, 2), (441, 2), (447, 7), (451, 3), (455, 11), (465, 2)
]

private def checkRow (m j : ℕ) : Bool :=
  let v := m + 2 * (4 ^ j - (j + 1))
  2 ≤ j && 2 * j + 2 < m && (isSmallPrime v || certs.any (fun c => c.p == v))

private theorem witnessTable_valid : witnessTable.all (fun p => checkRow p.1 p.2) = true := by
  decide

private theorem cover_check :
    (List.range 151).all (fun k =>
      let m := 2 * k + 165
      isSmallPrime m || isSmallPrime (m + 4) || witnessTable.any (fun p => p.1 == m)) = true := by
  decide

end OeisA231557R1H2R1H1R1H1

theorem OMA.solution : OMA.R_oeis_a231557_R1_H2_R1_H1_R1.H1 := by
  intro m hlo hhi hodd hnp1 hnp2
  have hk_lt : (m - 165) / 2 < 151 := by omega
  have hm_eq : 2 * ((m - 165) / 2) + 165 = m := by omega
  have hcov := List.all_eq_true.mp OeisA231557R1H2R1H1R1H1.cover_check ((m - 165) / 2)
    (List.mem_range.mpr hk_lt)
  simp only [hm_eq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hcov
  rcases hcov with (hp1 | hp2) | ⟨⟨m', j⟩, hmem, hm'⟩
  · exact absurd (OeisA231557R1H2R1H1R1H1.prime_of_isSmallPrime hp1) hnp1
  · exact absurd (OeisA231557R1H2R1H1R1H1.prime_of_isSmallPrime hp2) hnp2
  · dsimp only at hm'
    subst hm'
    have hrow := List.all_eq_true.mp OeisA231557R1H2R1H1R1H1.witnessTable_valid (m', j) hmem
    simp only [OeisA231557R1H2R1H1R1H1.checkRow, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨hj2, hlt⟩, hps | ⟨c, hc, hcp⟩⟩
    · exact ⟨j, hj2, hlt, OeisA231557R1H2R1H1R1H1.prime_of_isSmallPrime hps⟩
    · exact ⟨j, hj2, hlt, OeisA231557R1H2R1H1R1H1.big_prime_of_mem_certs ⟨c, hc, hcp⟩⟩
