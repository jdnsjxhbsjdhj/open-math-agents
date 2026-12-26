import OMAReductions.R_OeisA236566_conjecture_2_R1_H2_R1_H1_R1

/-
Proof of OeisA236566.conjecture_2.R1.H2.R1.H1.R1.H1.

Every `n ∈ (4000, 5000]` with `2n + 1` prime and `2n + 1 - 2p` composite for `p ∈ {3, 5, 11}`
admits a prime `p` from the 13-element admissible set
`[31, 43, 67, 107, 199, 499, 911, 1163, 1187, 1303, 1429, 1783, 1831]` such that
`(Nat.nth Nat.Prime (p + 1) + 2).Prime` and `(2 * n + 1 - 2 * p).Prime`.

Credit: @seionwon
-/

namespace OeisA236566H1Proof

def smallPrimes127 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

lemma smallPrimes127_prime : ∀ p ∈ smallPrimes127, Nat.Prime p := by
  intro p hp
  simp only [smallPrimes127, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def checkSmall127 (q : ℕ) : Bool :=
  Nat.blt q 2 ||
  smallPrimes127.any (fun p => Nat.beq p q) ||
  ([2, 3, 5, 7, 11] : List ℕ).any (fun d => Nat.blt d q && Nat.beq (q % d) 0)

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

lemma checkSmall127_all : allPow2 checkSmall127 7 0 = true := rfl

lemma mem_smallPrimes127_of_prime {q : ℕ} (hq : q.Prime) (hle : q ≤ 127) :
    q ∈ smallPrimes127 := by
  have h := allPow2_sound checkSmall127 7 0 checkSmall127_all q (Nat.zero_le _) (by omega)
  simp only [checkSmall127, Bool.or_eq_true, Nat.blt_eq, List.any_eq_true,
    Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with (hlt | ⟨p, hp, rfl⟩) | ⟨d, hd, hdlt, hdmod⟩
  · have := hq.two_le; omega
  · exact hp
  · have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hdmod
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | heq <;> omega

def isPrime127 (m : ℕ) : Bool :=
  Nat.ble 2 m && smallPrimes127.all (fun p => Nat.ble m p || !(Nat.beq (m % p) 0))

lemma isPrime127_iff {m : ℕ} (hm : m < 16129) : isPrime127 m = true ↔ m.Prime := by
  unfold isPrime127
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq]
  constructor
  · rintro ⟨hm2, hall⟩
    by_contra hnp
    have hq_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hq_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hq_le : m.minFac ≤ 127 := by nlinarith
    have hq_lt : m.minFac < m := by
      have h2 := hq_prime.two_le
      nlinarith
    have hq_mem : m.minFac ∈ smallPrimes127 := mem_smallPrimes127_of_prime hq_prime hq_le
    rcases hall m.minFac hq_mem with hle | hmod
    · omega
    · have h0 : Nat.beq (m % m.minFac) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hq_dvd)
      rw [h0] at hmod
      cases hmod
  · intro hp
    refine ⟨hp.two_le, fun q hq => ?_⟩
    by_cases hmq : m ≤ q
    · exact Or.inl hmq
    · right
      cases hmod : Nat.beq (m % q) 0
      · rfl
      · exfalso
        have hdvd : q ∣ m := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hmod)
        have hqp : q.Prime := smallPrimes127_prime q hq
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | hqm
        · exact hqp.ne_one h1
        · omega

lemma count_prime_step {k : ℕ} (hk : k < 16129) :
    Nat.count Nat.Prime (k + 1) =
      Nat.count Nat.Prime k + if isPrime127 k then 1 else 0 := by
  rw [Nat.count_succ]
  by_cases h : isPrime127 k = true
  · rw [if_pos h, if_pos ((isPrime127_iff hk).mp h)]
  · have hf : isPrime127 k = false := Bool.eq_false_iff.mpr h
    rw [hf, if_neg (by decide : false ≠ true), if_neg (mt (isPrime127_iff hk).mpr h)]

def countRange : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if Nat.beq len 0 then 0 else if isPrime127 lo then 1 else 0
  | d + 1, lo, len =>
      match len with
      | 0 => 0
      | 1 => if isPrime127 lo then 1 else 0
      | n + 2 =>
          let half := (n + 2) / 2
          countRange d lo half + countRange d (lo + half) (n + 2 - half)

lemma countRange_spec :
    ∀ (d lo len : ℕ), len ≤ 2 ^ d → lo + len ≤ 16129 →
      Nat.count Nat.Prime lo + countRange d lo len = Nat.count Nat.Prime (lo + len)
  | 0, lo, len, hlen, hbd => by
      match len with
      | 0 => simp [countRange]
      | 1 =>
        simp only [countRange]
        exact (count_prime_step (by omega)).symm
      | n + 2 => omega
  | d + 1, lo, len, hlen, hbd => by
      match len with
      | 0 => simp [countRange]
      | 1 =>
        simp only [countRange]
        exact (count_prime_step (by omega)).symm
      | n + 2 =>
        simp only [countRange]
        set half := (n + 2) / 2
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
        have h1 := countRange_spec d lo half (by omega) (by omega)
        have h2 := countRange_spec d (lo + half) (n + 2 - half) (by omega) (by omega)
        have hadd : lo + half + (n + 2 - half) = lo + (n + 2) := by omega
        rw [hadd] at h2
        omega

def witnessTargets : List (ℕ × ℕ) :=
  [(31, 137), (43, 197), (67, 347), (107, 599), (199, 1229), (499, 3581),
   (911, 7127), (1163, 9419), (1187, 9629), (1303, 10709), (1429, 11939),
   (1783, 15287), (1831, 15731)]

def checkTargetsChain (prevQ prevCnt : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, q) :: rest =>
      let cnt := prevCnt + countRange 14 prevQ (q - prevQ)
      Nat.ble prevQ q &&
      Nat.ble (q + 2) 16128 &&
      Nat.ble p 16128 &&
      Nat.beq cnt (p + 1) && isPrime127 p && isPrime127 q && isPrime127 (q + 2) &&
        checkTargetsChain q cnt rest

lemma checkTargetsChain_sound :
    ∀ (ts : List (ℕ × ℕ)) (prevQ prevCnt : ℕ),
      prevCnt = Nat.count Nat.Prime prevQ →
      checkTargetsChain prevQ prevCnt ts = true →
      ∀ pq ∈ ts, pq.1.Prime ∧ (Nat.nth Nat.Prime (pq.1 + 1) + 2).Prime
  | [], _, _, _, _, _, hmem => by cases hmem
  | (p, q) :: rest, prevQ, prevCnt, hprev, hchk, pq, hmem => by
      simp only [checkTargetsChain, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hchk
      obtain ⟨⟨⟨⟨⟨⟨⟨hle_pq, hq_bd⟩, hp_bd⟩, hcnt_eq⟩, hp_b⟩, hq_b⟩, hq2_b⟩, hrest⟩ := hchk
      have hcnt_spec : prevCnt + countRange 14 prevQ (q - prevQ) = Nat.count Nat.Prime q := by
        rw [hprev]
        have h := countRange_spec 14 prevQ (q - prevQ) (by omega) (by omega)
        rwa [show prevQ + (q - prevQ) = q by omega] at h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hp_p : p.Prime := (isPrime127_iff (by omega)).mp hp_b
        have hq_p : q.Prime := (isPrime127_iff (by omega)).mp hq_b
        have hq2_p : (q + 2).Prime := (isPrime127_iff (by omega)).mp hq2_b
        have hnth : Nat.nth Nat.Prime (p + 1) = q := by
          have hc : Nat.count Nat.Prime q = p + 1 := hcnt_spec.symm.trans hcnt_eq
          rw [← hc]
          exact Nat.nth_count hq_p
        exact ⟨hp_p, hnth ▸ hq2_p⟩
      · exact checkTargetsChain_sound rest q _ hcnt_spec hrest pq hmem'

lemma targets_chain_ok : checkTargetsChain 0 0 witnessTargets = true := rfl

lemma witnessTargets_admissible :
    ∀ pq ∈ witnessTargets, pq.1.Prime ∧ (Nat.nth Nat.Prime (pq.1 + 1) + 2).Prime :=
  checkTargetsChain_sound witnessTargets 0 0 (by simp) targets_chain_ok

def witnessList : List ℕ := witnessTargets.map Prod.fst

lemma witnessList_admissible {p : ℕ} (hp : p ∈ witnessList) :
    13 ≤ p ∧ p ≤ 1831 ∧ p.Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime := by
  have hbd : ∀ x ∈ witnessList, 13 ≤ x ∧ x ≤ 1831 := by decide
  obtain ⟨⟨p', q'⟩, hmem, rfl⟩ := List.mem_map.mp hp
  have hadm := witnessTargets_admissible (p', q') hmem
  exact ⟨(hbd p' hp).1, (hbd p' hp).2, hadm.1, hadm.2⟩

def checkOne (n : ℕ) : Bool :=
  !isPrime127 (2 * n + 1) ||
  isPrime127 (2 * n + 1 - 6) ||
  isPrime127 (2 * n + 1 - 10) ||
  isPrime127 (2 * n + 1 - 22) ||
  witnessList.any (fun p => isPrime127 (2 * n + 1 - 2 * p))

def checkOneBounded (n : ℕ) : Bool :=
  !Nat.ble n 5000 || checkOne n

lemma interval_ok : allPow2 checkOneBounded 10 4001 = true := rfl

lemma no_small_mod_of_prime {n p : ℕ} (hp : 2 * p ≤ 2 * n + 1)
    (hq : (2 * n + 1 - 2 * p).Prime) :
    ∀ s : ℕ, s.Prime → 3 ≤ s → s ^ 2 ≤ 2 * n + 1 - 2 * p → ¬ (2 * p ≡ 2 * n + 1 [MOD s]) := by
  intro s hs hs3 hsq hmod
  have hsub : s ∣ (2 * n + 1 - 2 * p) := by
    have hzd : (s : ℤ) ∣ ((2 * n + 1 : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ) :=
      Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod)
    have hcast : (((2 * n + 1 - 2 * p : ℕ) : ℤ)) = ((2 * n + 1 : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ) :=
      Nat.cast_sub hp
    rw [← hcast] at hzd
    exact Int.ofNat_dvd.mp hzd
  rcases (Nat.dvd_prime hq).mp hsub with h1 | heq
  · omega
  · nlinarith

end OeisA236566H1Proof

theorem OMA.solution : OMA.R_OeisA236566_conjecture_2_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi hprime hfixed _
  have hchk0 := OeisA236566H1Proof.allPow2_sound OeisA236566H1Proof.checkOneBounded 10 4001
    OeisA236566H1Proof.interval_ok n (by omega) (by omega)
  simp only [OeisA236566H1Proof.checkOneBounded, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq] at hchk0
  have hchk : OeisA236566H1Proof.checkOne n = true := by
    rcases hchk0 with hgt | hok
    · exfalso; have hle_b : Nat.ble n 5000 = true := Nat.ble_eq.mpr hhi
      rw [hle_b] at hgt; cases hgt
    · exact hok
  simp only [OeisA236566H1Proof.checkOne, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  have h2n1_t : OeisA236566H1Proof.isPrime127 (2 * n + 1) = true :=
    (OeisA236566H1Proof.isPrime127_iff (by omega)).mpr hprime
  have hnp3 : OeisA236566H1Proof.isPrime127 (2 * n + 1 - 6) ≠ true := by
    intro ht
    exact hfixed 3 (by decide) ((OeisA236566H1Proof.isPrime127_iff (by omega)).mp ht)
  have hnp5 : OeisA236566H1Proof.isPrime127 (2 * n + 1 - 10) ≠ true := by
    intro ht
    exact hfixed 5 (by decide) ((OeisA236566H1Proof.isPrime127_iff (by omega)).mp ht)
  have hnp11 : OeisA236566H1Proof.isPrime127 (2 * n + 1 - 22) ≠ true := by
    intro ht
    exact hfixed 11 (by decide) ((OeisA236566H1Proof.isPrime127_iff (by omega)).mp ht)
  have hany : OeisA236566H1Proof.witnessList.any
      (fun p => OeisA236566H1Proof.isPrime127 (2 * n + 1 - 2 * p)) = true := by
    rcases hchk with (((h1 | h2) | h3) | h4) | h5
    · rw [h2n1_t] at h1; cases h1
    · exact (hnp3 h2).elim
    · exact (hnp5 h3).elim
    · exact (hnp11 h4).elim
    · exact h5
  obtain ⟨p, hp_mem, hp_ok⟩ := List.any_eq_true.mp hany
  obtain ⟨hp13, hp_le, hp_prime, hp_adm⟩ := OeisA236566H1Proof.witnessList_admissible hp_mem
  have hq_prime : (2 * n + 1 - 2 * p).Prime :=
    (OeisA236566H1Proof.isPrime127_iff (by omega)).mp hp_ok
  exact ⟨p, hp13, by omega, hp_prime, hp_adm,
    OeisA236566H1Proof.no_small_mod_of_prime (by omega) hq_prime⟩
