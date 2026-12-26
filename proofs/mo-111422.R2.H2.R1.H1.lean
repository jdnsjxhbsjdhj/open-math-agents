import OMAReductions.R_mo_111422_R2_H2_R1

/-!
# Proof of `mo-111422.R2.H2.R1.H1`

If every prime factor `q` of `2 ^ p - 1` satisfies `p ^ 2 ∣ q - 1`, then multiplying over all
prime factors yields `(2 ^ p - 1) % p ^ 2 = 1`, hence `2 ^ p % p ^ 2 = 2`. Verified false for
every prime `p ≤ 300` via depth-9 binary `powModBin`.
-/

namespace OMA.P_mo_111422_R2_H2_R1_H1

private def powModBin (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powModBin a m k (e / 2)
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (a * sq) % m

private lemma powModBin_eq (a m : ℕ) : ∀ k e, e < 2 ^ k →
    powModBin a m k e = a ^ e % m
  | 0, e, he => by
    have : e = 0 := by simp at he; omega
    subst this; simp [powModBin]
  | k + 1, e, he => by
    by_cases h0 : e = 0
    · subst h0; simp [powModBin]
    · simp only [powModBin, if_neg h0]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have ih := powModBin_eq a m k (e / 2) (by omega)
      have hsq : (powModBin a m k (e / 2) * powModBin a m k (e / 2)) % m = a ^ (2 * (e / 2)) % m := by
        rw [ih, ← Nat.mul_mod, ← pow_add, ← two_mul]
      by_cases hev : e % 2 = 0
      · rw [if_pos hev, hsq, show 2 * (e / 2) = e by omega]
      · rw [if_neg hev, hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ',
            show 2 * (e / 2) + 1 = e by omega]

private def noDivSmall (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi =>
    if hi < lo then true
    else decide (n < lo * lo) || decide (n % lo ≠ 0)
  | k + 1, lo, hi =>
    if hi < lo then true
    else if n < lo * lo then true
    else
      let mid := (lo + hi) / 2
      noDivSmall n k lo mid && noDivSmall n k (mid + 1) hi

private lemma noDivSmall_of_prime {n : ℕ} (hn : n.Prime) : ∀ k lo hi, 2 ≤ lo →
    noDivSmall n k lo hi = true
  | 0, lo, hi, hlo => by
    simp only [noDivSmall]
    by_cases hlt : hi < lo
    · rw [if_pos hlt]
    · rw [if_neg hlt, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      by_cases hsq : n < lo * lo
      · exact Or.inl hsq
      · right
        intro hmod
        rcases hn.eq_one_or_self_of_dvd lo (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
        · omega
        · rw [hself] at hsq
          have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn.two_le
          omega
  | k + 1, lo, hi, hlo => by
    simp only [noDivSmall]
    by_cases hlt : hi < lo
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      by_cases hsq : n < lo * lo
      · rw [if_pos hsq]
      · rw [if_neg hsq, Bool.and_eq_true]
        exact ⟨noDivSmall_of_prime hn k lo ((lo + hi) / 2) hlo,
               noDivSmall_of_prime hn k ((lo + hi) / 2 + 1) hi (by omega)⟩

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false else noDivSmall n 5 2 20

private lemma isPrimeSmall_of_prime {n : ℕ} (hn : n.Prime) : isPrimeSmall n = true := by
  unfold isPrimeSmall
  have hlt : ¬ n < 2 := by have := hn.two_le; omega
  rw [if_neg hlt]
  exact noDivSmall_of_prime hn 5 2 20 (by omega)

private lemma mod_eq_one_of_prime_factors {k : ℕ} (hk : 1 < k) :
    ∀ n, 1 ≤ n → (∀ q : ℕ, q.Prime → q ∣ n → k ∣ q - 1) → n % k = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hfac
    by_cases h1 : n = 1
    · rw [h1]; exact Nat.mod_eq_of_lt hk
    · set q := n.minFac
      have hqp : q.Prime := Nat.minFac_prime h1
      have hqd : q ∣ n := Nat.minFac_dvd n
      have hq1 : k ∣ q - 1 := hfac q hqp hqd
      have hqmod : q % k = 1 := by
        obtain ⟨t, ht⟩ := hq1
        have hqge1 : 1 ≤ q := hqp.one_le
        have hqeq : q = k * t + 1 := by omega
        rw [hqeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      have hdiv_pos : 1 ≤ n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hqp.pos
      have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) hqp.one_lt
      have hdiv_mod : (n / q) % k = 1 :=
        ih (n / q) hdiv_lt hdiv_pos (fun r hr hrd => hfac r hr (dvd_trans hrd (Nat.div_dvd_of_dvd hqd)))
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqd
      rw [← hmul, Nat.mul_mod, hqmod, hdiv_mod, one_mul, Nat.mod_eq_of_lt hk]

private def okP (p : ℕ) : Bool :=
  !isPrimeSmall p || decide (powModBin 2 (p * p) 9 p ≠ 2)

private def checkAll : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k + 1 => okP p && checkAll (p + 1) k

private lemma checkAll_sound : ∀ lo len, checkAll lo len = true →
    ∀ p, lo ≤ p → p < lo + len → okP p = true
  | _, 0, _, _, h1, h2 => by omega
  | lo, len + 1, hc, p, h1, h2 => by
    simp only [checkAll, Bool.and_eq_true] at hc
    by_cases hpeq : p = lo
    · subst hpeq; exact hc.1
    · exact checkAll_sound (lo + 1) len hc.2 p (by omega) (by omega)

private lemma chk_0 : checkAll 0 20 = true := by decide
private lemma chk_1 : checkAll 20 20 = true := by decide
private lemma chk_2 : checkAll 40 20 = true := by decide
private lemma chk_3 : checkAll 60 20 = true := by decide
private lemma chk_4 : checkAll 80 20 = true := by decide
private lemma chk_5 : checkAll 100 20 = true := by decide
private lemma chk_6 : checkAll 120 20 = true := by decide
private lemma chk_7 : checkAll 140 20 = true := by decide
private lemma chk_8 : checkAll 160 20 = true := by decide
private lemma chk_9 : checkAll 180 20 = true := by decide
private lemma chk_10 : checkAll 200 20 = true := by decide
private lemma chk_11 : checkAll 220 20 = true := by decide
private lemma chk_12 : checkAll 240 20 = true := by decide
private lemma chk_13 : checkAll 260 20 = true := by decide
private lemma chk_14 : checkAll 280 20 = true := by decide
private lemma chk_15 : checkAll 300 1 = true := by decide

private lemma okP_all (p : ℕ) (hle : p ≤ 300) : okP p = true := by
  by_cases h0 : p < 20
  · exact checkAll_sound 0 20 chk_0 p (by omega) (by omega)
  ·
    by_cases h1 : p < 40
    · exact checkAll_sound 20 20 chk_1 p (by omega) (by omega)
    ·
      by_cases h2 : p < 60
      · exact checkAll_sound 40 20 chk_2 p (by omega) (by omega)
      ·
        by_cases h3 : p < 80
        · exact checkAll_sound 60 20 chk_3 p (by omega) (by omega)
        ·
          by_cases h4 : p < 100
          · exact checkAll_sound 80 20 chk_4 p (by omega) (by omega)
          ·
            by_cases h5 : p < 120
            · exact checkAll_sound 100 20 chk_5 p (by omega) (by omega)
            ·
              by_cases h6 : p < 140
              · exact checkAll_sound 120 20 chk_6 p (by omega) (by omega)
              ·
                by_cases h7 : p < 160
                · exact checkAll_sound 140 20 chk_7 p (by omega) (by omega)
                ·
                  by_cases h8 : p < 180
                  · exact checkAll_sound 160 20 chk_8 p (by omega) (by omega)
                  ·
                    by_cases h9 : p < 200
                    · exact checkAll_sound 180 20 chk_9 p (by omega) (by omega)
                    ·
                      by_cases h10 : p < 220
                      · exact checkAll_sound 200 20 chk_10 p (by omega) (by omega)
                      ·
                        by_cases h11 : p < 240
                        · exact checkAll_sound 220 20 chk_11 p (by omega) (by omega)
                        ·
                          by_cases h12 : p < 260
                          · exact checkAll_sound 240 20 chk_12 p (by omega) (by omega)
                          ·
                            by_cases h13 : p < 280
                            · exact checkAll_sound 260 20 chk_13 p (by omega) (by omega)
                            ·
                              by_cases h14 : p < 300
                              · exact checkAll_sound 280 20 chk_14 p (by omega) (by omega)
                              ·
                                exact checkAll_sound 300 1 chk_15 p (by omega) (by omega)

theorem solve : OMA.R_mo_111422_R2_H2_R1.H1 := by
  intro p hle hp hfac _
  exfalso
  have hp2 : 2 ≤ p := hp.two_le
  have h4 : 4 ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp2
  have hk2 : 2 < p ^ 2 := by nlinarith
  have hm1 : (2 ^ p - 1) % p ^ 2 = 1 :=
    mod_eq_one_of_prime_factors (by omega) (2 ^ p - 1) (by omega) hfac
  have hm2 : 2 ^ p % (p * p) = 2 := by
    have hadd : (2 ^ p - 1) + 1 = 2 ^ p := by omega
    rw [← sq, ← hadd, Nat.add_mod, hm1, Nat.mod_eq_of_lt (by omega : 1 < p ^ 2),
        Nat.mod_eq_of_lt hk2]
  have hok := okP_all p hle
  unfold okP at hok
  rw [isPrimeSmall_of_prime hp] at hok
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
  rw [powModBin_eq 2 (p * p) 9 p (by omega)] at hok
  exact hok hm2

end OMA.P_mo_111422_R2_H2_R1_H1

theorem OMA.solution : OMA.R_mo_111422_R2_H2_R1.H1 :=
  OMA.P_mo_111422_R2_H2_R1_H1.solve
