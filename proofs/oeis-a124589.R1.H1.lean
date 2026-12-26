-- Credit: @longvvy
import OMAReductions.R_oeis_a124589_R1

namespace OMA.P_oeis_a124589_R1_H1

private def noDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel'

private def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false else noDivFrom n 2 (Nat.sqrt n + 2)

private lemma noDivFrom_iff (n : ℕ) :
    ∀ fuel d, 2 ≤ d → Nat.sqrt n + 1 < d + fuel →
      (noDivFrom n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hlt
    simp only [noDivFrom, true_iff]
    intro k hk hkk
    have hle : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr hkk
    omega
  | succ fuel' ih =>
    intro d hd hlt
    unfold noDivFrom
    by_cases hsq : d * d > n
    · simp only [hsq, ↓reduceIte, true_iff]; intro k hk hkk; nlinarith
    · simp only [hsq, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · simp only [hdvd, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff,
          not_forall, Classical.not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero hdvd⟩
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro h k hk hkk hkn
          rcases eq_or_lt_of_le hk with rfl | hlt'
          · exact hdvd (Nat.mod_eq_zero_of_dvd hkn)
          · exact h k (by omega) hkk hkn
        · intro h k hk hkk; exact h k (by omega) hkk

private lemma fastPrime_iff (n : ℕ) : fastPrime n = true ↔ Nat.Prime n := by
  unfold fastPrime
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [h2, ↓reduceIte]
    rw [noDivFrom_iff n (Nat.sqrt n + 2) 2 (by omega) (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro h
      refine ⟨by omega, fun m hm2 hmlt hmn => ?_⟩
      have hdiv : n / m ∣ n := Nat.div_dvd_of_dvd hmn
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmn
      have hq2 : 2 ≤ n / m := by
        by_contra hq
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n / m ≤ 1) with h0 | h1
        · rw [h0, mul_zero] at hmul; omega
        · rw [h1, mul_one] at hmul; omega
      by_cases hle : m ≤ n / m
      · exact h m hm2 (by nlinarith) hmn
      · exact h (n / m) hq2 (by nlinarith) hdiv
    · rintro ⟨_, h⟩ k hk hkk hkn
      have hlt : k < n := by nlinarith
      exact h k hk hlt hkn

private def countPow (lo : ℕ) : ℕ → ℕ
  | 0 => if fastPrime lo then 1 else 0
  | k + 1 => countPow lo k + countPow (lo + 2 ^ k) k

private lemma countPow_eq (lo k : ℕ) :
    countPow lo k = Nat.count Nat.Prime (lo + 2 ^ k) - Nat.count Nat.Prime lo := by
  induction k generalizing lo with
  | zero =>
    simp only [countPow, pow_zero, Nat.count_succ]
    by_cases hp : Nat.Prime lo
    · have hfp : fastPrime lo = true := (fastPrime_iff lo).mpr hp
      simp [hp, hfp]
    · have hfp : fastPrime lo = false := Bool.eq_false_iff.mpr fun h => hp ((fastPrime_iff lo).mp h)
      simp [hp, hfp]
  | succ k ih =>
    simp only [countPow]
    rw [ih lo, ih (lo + 2 ^ k)]
    have hpow : lo + 2 ^ k + 2 ^ k = lo + 2 ^ (k + 1) := by ring
    rw [hpow]
    have h1 : Nat.count Nat.Prime lo ≤ Nat.count Nat.Prime (lo + 2 ^ k) :=
      Nat.count_monotone Nat.Prime (Nat.le_add_right lo (2 ^ k))
    have h2 : Nat.count Nat.Prime (lo + 2 ^ k) ≤ Nat.count Nat.Prime (lo + 2 ^ (k + 1)) :=
      Nat.count_monotone Nat.Prime (by rw [← hpow]; exact Nat.le_add_right _ _)
    omega

private lemma count_step (a k c : ℕ) (hv : countPow a k = c) :
    Nat.count Nat.Prime (a + 2 ^ k) = Nat.count Nat.Prime a + c := by
  have h := countPow_eq a k
  have hm : Nat.count Nat.Prime a ≤ Nat.count Nat.Prime (a + 2 ^ k) :=
    Nat.count_monotone Nat.Prime (Nat.le_add_right a (2 ^ k))
  omega

private lemma count_569 : Nat.count Nat.Prime 569 = 103 := by
  have h0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
  have h1 : Nat.count Nat.Prime 256 = Nat.count Nat.Prime 0 + 54 := count_step 0 8 54 (by decide +kernel)
  have h2 : Nat.count Nat.Prime 512 = Nat.count Nat.Prime 256 + 43 := count_step 256 8 43 (by decide +kernel)
  have h3 : Nat.count Nat.Prime 544 = Nat.count Nat.Prime 512 + 3 := count_step 512 5 3 (by decide +kernel)
  have h4 : Nat.count Nat.Prime 560 = Nat.count Nat.Prime 544 + 2 := count_step 544 4 2 (by decide +kernel)
  have h5 : Nat.count Nat.Prime 568 = Nat.count Nat.Prime 560 + 1 := count_step 560 3 1 (by decide +kernel)
  have h6 : Nat.count Nat.Prime 569 = Nat.count Nat.Prime 568 + 0 := count_step 568 0 0 (by decide +kernel)
  omega

private lemma count_571 : Nat.count Nat.Prime 571 = 104 := by
  have h1 : Nat.count Nat.Prime 570 = Nat.count Nat.Prime 569 + 1 := count_step 569 0 1 (by decide +kernel)
  have h2 : Nat.count Nat.Prime 571 = Nat.count Nat.Prime 570 + 0 := count_step 570 0 0 (by decide +kernel)
  have h0 := count_569
  omega

theorem solution : OMA.R_oeis_a124589_R1.H1 := by
  intro M _ hM
  have hp103 : Nat.nth Nat.Prime 103 = 569 := by
    have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 569)
    rwa [count_569] at h
  have hp104 : Nat.nth Nat.Prime 104 = 571 := by
    have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 571)
    rwa [count_571] at h
  refine ⟨103, by omega, Or.inl ⟨?_, ?_⟩⟩
  · rw [hp103]
  · rw [hp103, hp104]

end OMA.P_oeis_a124589_R1_H1

theorem OMA.solution : OMA.R_oeis_a124589_R1.H1 :=
  OMA.P_oeis_a124589_R1_H1.solution
