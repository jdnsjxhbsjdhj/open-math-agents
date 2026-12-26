import OMAReductions.R_oeis_a088054_R2_H1_R1
import Mathlib.FieldTheory.Finite.Basic

-- Step oeis-a088054.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a088054.R2.H1.R1
-- Credit: @chrisneeley

private def trialOdd : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else trialOdd fuel n (d + 2)

private def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else trialOdd 20 n 3

private lemma trialOdd_true (fuel n d : ℕ) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (h : trialOdd fuel n d = true) :
    ∀ k, d ≤ k → k % 2 = 1 → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [trialOdd] at h
  | succ fuel ih =>
    simp only [trialOdd] at h
    split_ifs at h with h1 h2
    · intro k hk1 _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · intro k hk1 hkodd hk2
      rcases eq_or_lt_of_le hk1 with rfl | hlt
      · intro hdvd
        have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h2
      · exact ih (d + 2) (by omega) (by omega) h k (by omega) hkodd hk2

private lemma fastPrime_sound (n : ℕ) (h : fastPrime n = true) : n.Prime := by
  unfold fastPrime at h
  split_ifs at h with h1 h2 h3
  · have : n = 2 := by simpa using h2
    subst this; decide
  · have hall := trialOdd_true 20 n 3 (by omega) (by omega) h
    have hn2 : 2 < n := by
      have : n ≠ 2 := by simpa using h2
      omega
    have hnodd : n % 2 ≠ 0 := by simpa using h3
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun m hmlt hm => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hm0 | hm1
    · have : m = 0 := by omega
      subst this; simp at hm; omega
    · obtain ⟨q, hq⟩ := hm
      have hq2 : 2 ≤ q := by nlinarith
      have hmodd : m % 2 = 1 := by
        by_contra hev
        have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := h2m.trans ⟨q, hq⟩
        exact hnodd (Nat.mod_eq_zero_of_dvd h2n)
      have hqodd : q % 2 = 1 := by
        by_contra hev
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := h2q.trans ⟨m, by rw [Nat.mul_comm]; exact hq⟩
        exact hnodd (Nat.mod_eq_zero_of_dvd h2n)
      rcases le_or_gt (m * m) n with hmm | hmm
      · exact hall m (by omega) hmodd hmm ⟨q, hq⟩
      · have hqq : q * q ≤ n := by nlinarith
        exact hall q (by omega) hqodd hqq ⟨m, by rw [Nat.mul_comm]; exact hq⟩

private def factMod : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m => ((n + 1) * factMod n m) % m

private lemma factMod_eq (n m : ℕ) : factMod n m = n.factorial % m := by
  induction n with
  | zero => simp [factMod]
  | succ n ih =>
    simp only [factMod, ih, Nat.factorial_succ, Nat.mul_mod_mod]

private def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e == 0 then 1 % m
    else
      let half := modPow fuel ((a * a) % m) (e / 2) m
      if e % 2 == 1 then (half * (a % m)) % m else half

private lemma modPow_lt (fuel a e m : ℕ) (hm : 2 ≤ m) (hfuel : e < 2 ^ fuel) :
    modPow fuel a e m < m := by
  induction fuel generalizing a e with
  | zero => simp [modPow]; omega
  | succ fuel ih =>
    simp only [modPow]
    by_cases he : e = 0
    · subst he; simp; exact Nat.mod_lt 1 (by omega)
    · have hbeq : (e == 0) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      by_cases hodd : e % 2 = 1
      · have hbeqo : (e % 2 == 1) = true := by simp [hodd]
        simp only [hbeqo, ↓reduceIte]
        exact Nat.mod_lt _ (by omega)
      · have hbeqo : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeqo, Bool.false_eq_true, ↓reduceIte]
        exact ih _ _ hlt

private lemma modPow_zmod (fuel a e m : ℕ) (hfuel : e < 2 ^ fuel) :
    ((modPow fuel a e m : ℕ) : ZMod m) = ((a : ZMod m) ^ e) := by
  induction fuel generalizing a e with
  | zero =>
    have he : e = 0 := by omega
    subst he; simp [modPow]
  | succ fuel ih =>
    simp only [modPow]
    by_cases he : e = 0
    · subst he; simp
    · have hbeq : (e == 0) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih1 := ih ((a * a) % m) (e / 2) hlt
      have hcast_aa : (((a * a) % m : ℕ) : ZMod m) = (a : ZMod m) * (a : ZMod m) := by
        rw [ZMod.natCast_mod]; push_cast; rfl
      rw [hcast_aa] at ih1
      by_cases hodd : e % 2 = 1
      · have hbeqo : (e % 2 == 1) = true := by simp [hodd]
        simp only [hbeqo, ↓reduceIte]
        rw [ZMod.natCast_mod]; push_cast
        rw [ih1, ZMod.natCast_mod]
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp]
        rw [pow_add, pow_one, pow_mul, sq]
      · have hbeqo : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeqo, Bool.false_eq_true, ↓reduceIte]
        rw [ih1]
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp]
        rw [pow_mul, sq]


private def modPowBig : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | b + 1, a, e, m =>
    if e == 0 then 1 % m
    else
      let B := 2 ^ 200
      let hi := modPowBig b (modPow 201 a B m) (e / B) m
      (hi * modPow 200 a (e % B) m) % m

private lemma modPowBig_lt (b a e m : ℕ) (hm : 2 ≤ m) (hb : e < (2 ^ 200) ^ b) :
    modPowBig b a e m < m := by
  cases b with
  | zero => simp [modPowBig]; omega
  | succ b =>
    simp only [modPowBig]
    split_ifs
    · exact Nat.mod_lt 1 (by omega)
    · exact Nat.mod_lt _ (by omega)

private lemma modPowBig_zmod (b a e m : ℕ) (hb : e < (2 ^ 200) ^ b) :
    ((modPowBig b a e m : ℕ) : ZMod m) = ((a : ZMod m) ^ e) := by
  induction b generalizing a e with
  | zero =>
    have he : e = 0 := by simp at hb; omega
    subst he; simp [modPowBig]
  | succ b ih =>
    simp only [modPowBig]
    by_cases he : e = 0
    · subst he; simp
    · have hbeq : (e == 0) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hBpos : 0 < 2 ^ 200 := by positivity
      have hBlt : 2 ^ 200 < 2 ^ 201 := by
        rw [show (201 : ℕ) = 200 + 1 by rfl, pow_succ]; omega
      have hqlt : e / 2 ^ 200 < (2 ^ 200) ^ b := by
        rw [Nat.div_lt_iff_lt_mul hBpos]
        rw [pow_succ] at hb; exact hb
      have hrlt : e % 2 ^ 200 < 2 ^ 200 := Nat.mod_lt e hBpos
      rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ hqlt,
          modPow_zmod 201 a (2 ^ 200) m hBlt,
          modPow_zmod 200 a (e % 2 ^ 200) m hrlt,
          ← pow_mul, ← pow_add, Nat.div_add_mod]

private lemma not_prime_of_fermat2 (N : ℕ) (hN : 3 ≤ N) (hlt : N - 1 < (2 ^ 200) ^ 13)
    (hmp : modPowBig 13 2 (N - 1) N ≠ 1) : ¬ N.Prime := by
  intro hp
  have : Fact N.Prime := ⟨hp⟩
  have h2ne : ((2 : ℕ) : ZMod N) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  have hflt : ((2 : ℕ) : ZMod N) ^ (N - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  rw [← modPowBig_zmod 13 2 (N - 1) N hlt] at hflt
  have hmlt : modPowBig 13 2 (N - 1) N < N := modPowBig_lt 13 2 (N - 1) N (by omega) hlt
  have hval := congrArg ZMod.val hflt
  rw [ZMod.val_natCast_of_lt hmlt, ZMod.val_one] at hval
  exact hmp hval

private def checkCert (n : ℕ) (c : ℕ × ℕ) : Bool :=
  let (tag, p) := c
  if tag == 0 then fastPrime (n + 1)
  else if tag == 1 then
    decide (2 ≤ p ∧ (10 ≤ n ∨ p < n.factorial - 1) ∧ factMod n p = 1)
  else if tag == 2 then
    decide (2 ≤ p ∧ (10 ≤ n ∨ p < n.factorial + 1) ∧ factMod n p = p - 1)
  else if tag == 3 then
    let N := n.factorial - 1
    decide (3 ≤ N ∧ N - 1 < (2 ^ 200) ^ 13 ∧ modPowBig 13 2 (N - 1) N ≠ 1)
  else if tag == 4 then
    let N := n.factorial + 1
    decide (3 ≤ N ∧ N - 1 < (2 ^ 200) ^ 13 ∧ modPowBig 13 2 (N - 1) N ≠ 1)
  else false

private lemma fact_ge_of_ge_ten (n : ℕ) (hn : 10 ≤ n) : 3628800 ≤ n.factorial := by
  have h := Nat.factorial_le hn
  have h10 : (10 : ℕ).factorial = 3628800 := by decide
  omega

private lemma checkCert_sound (n : ℕ) (hn : 4 ≤ n) (c : ℕ × ℕ)
    (hp_lt : c.2 < 500000) (h : checkCert n c = true) :
    ¬ (n + 1).Prime → (n.factorial - 1).Prime → ¬ (n.factorial + 1).Prime := by
  rcases c with ⟨tag, p⟩
  simp only [] at hp_lt
  simp only [checkCert] at h
  have hf4 : 24 ≤ n.factorial := by
    have h4 := Nat.factorial_le hn
    have : (4 : ℕ).factorial = 24 := by decide
    omega
  split_ifs at h with ht0 ht1 ht2 ht3 ht4
  · intro hn1 _ _; exact hn1 (fastPrime_sound (n + 1) h)
  · simp only [decide_eq_true_eq] at h
    rcases h with ⟨hp2, hplt, hfm⟩
    intro _ hm1 _
    rw [factMod_eq] at hfm
    have hdvd : p ∣ n.factorial - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hdiv := Nat.div_add_mod n.factorial p
      have h1 : n.factorial - 1 = p * (n.factorial / p) := by omega
      rw [h1, Nat.mul_mod_right]
    have hlt : p < n.factorial - 1 := by
      rcases hplt with h10 | hlt
      · have := fact_ge_of_ge_ten n h10; omega
      · exact hlt
    rcases hm1.eq_one_or_self_of_dvd p hdvd with rfl | heq <;> omega
  · simp only [decide_eq_true_eq] at h
    rcases h with ⟨hp2, hplt, hfm⟩
    intro _ _ hp1
    rw [factMod_eq] at hfm
    have hdvd : p ∣ n.factorial + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hdiv := Nat.div_add_mod n.factorial p
      have h1 : n.factorial + 1 = p * (n.factorial / p + 1) := by rw [mul_add, mul_one]; omega
      rw [h1, Nat.mul_mod_right]
    have hlt : p < n.factorial + 1 := by
      rcases hplt with h10 | hlt
      · have := fact_ge_of_ge_ten n h10; omega
      · exact hlt
    rcases hp1.eq_one_or_self_of_dvd p hdvd with rfl | heq <;> omega
  · simp only [decide_eq_true_eq] at h
    rcases h with ⟨hN3, hNlt, hmp⟩
    intro _ hm1 _
    exact not_prime_of_fermat2 (n.factorial - 1) hN3 hNlt hmp hm1
  · simp only [decide_eq_true_eq] at h
    rcases h with ⟨hN3, hNlt, hmp⟩
    intro _ _ hp1
    exact not_prime_of_fermat2 (n.factorial + 1) hN3 hNlt hmp hp1

private def certs : Array (ℕ × ℕ) := #[
  (0,0), (0,0), (1,61), (0,0), (1,67), (2,149), (0,0), (1,307), (1,467), (0,0), (0,0), (2,6379), (2,233), (0,0), (2,4139), (0,0), (0,0), (2,449), (2,123259), (0,0), (3,0), (0,0), (1,661), (2,109), (0,0), (1,193), (1,1847), (4,0), (0,0), (1,149), (0,0), (0,0), (1,188701), (0,0), (0,0), (2,1907), (0,0), (3,0), (3,0), (1,3257), (1,137), (1,139), (2,2671), (0,0), (2,401), (0,0), (1,503), (2,34031), (0,0), (0,0), (1,3947), (1,641), (2,227), (2,4219), (0,0), (0,0), (3,0), (3,0), (0,0), (1,389), (1,461), (0,0), (3,0), (0,0), (1,233), (1,2251), (0,0), (1,397), (1,467), (0,0), (0,0), (3,0), (1,691), (3,0), (2,557), (0,0), (0,0), (2,12907), (0,0), (0,0), (1,983), (1,209953), (1,300581), (1,1787), (2,1301), (0,0), (1,51109), (3,0), (2,797), (1,2287), (2,311), (0,0), (1,727), (0,0), (0,0), (2,389), (0,0), (1,857), (1,277), (0,0), (0,0), (1,1493), (2,991), (1,1889), (2,967), (0,0), (2,307), (2,1559), (0,0), (1,34841), (1,809), (0,0), (2,797), (3,0), (0,0), (0,0), (1,401), (2,593), (0,0), (2,607), (0,0), (0,0), (3,0), (2,54829), (2,1597), (2,467), (0,0), (1,619), (2,1907), (2,1877), (2,461), (1,37537), (2,38113), (0,0), (1,2441), (0,0), (0,0), (2,887), (0,0), (1,593), (1,2699), (2,131519), (2,619), (3,0), (1,607), (0,0), (3,0), (2,607), (0,0), (2,7937), (3,0)
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
private lemma all_ok :
    (List.range 151).all (fun i =>
      let c := certs.getD i (9, 0)
      decide (c.2 < 500000) && checkCert (40 + 2 * i) c) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a088054_R2_H1_R1.H1 := by
  intro n hlo hhi heven
  rcases heven with ⟨k, rfl⟩
  have hmod : (k + k) % 2 = 0 := by omega
  have h := List.all_eq_true.mp all_ok (((k + k) - 40) / 2) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [show 40 + 2 * (((k + k) - 40) / 2) = k + k by omega] at h
  exact checkCert_sound (k + k) (by omega) _ h.1 h.2
