import OMAReductions.R_oeis_a000043_R1_H2_R2_H1_R1

namespace OeisA000043H1Proof

private def isPrime361 (m : ℕ) : Bool :=
  m ≥ 2 &&
    (m == 2 || m == 3 || m == 5 || m == 7 || m == 11 || m == 13 || m == 17 ||
      (m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0 && m % 11 != 0 &&
       m % 13 != 0 && m % 17 != 0))

private lemma isPrime361_prime (m : ℕ) (hm : m < 361) (h : isPrime361 m = true) : m.Prime := by
  unfold isPrime361 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨hm2, hsmall | hndiv⟩
  · rcases hsmall with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  · rcases hndiv with ⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hlt : Nat.minFac m < 19 := by nlinarith
    have hge : 2 ≤ Nat.minFac m := hp.two_le
    interval_cases q : Nat.minFac m
    all_goals first
      | (exfalso; exact absurd hp (by decide))
      | (have := Nat.mod_eq_zero_of_dvd hdvd; omega)

private def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e == 0 then 1 % m
    else
      let half := modPow fuel ((a * a) % m) (e / 2) m
      if e % 2 == 1 then (half * (a % m)) % m else half

private lemma modPow_eq (fuel a e m : ℕ) (hfuel : e < 2 ^ fuel) :
    modPow fuel a e m = a ^ e % m := by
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
      rw [ih1]
      have hpow_sq : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, pow_mul, sq]
      rw [hpow_sq]
      by_cases hodd : e % 2 = 1
      · have hbeqo : (e % 2 == 1) = true := by simp [hodd]
        simp only [hbeqo, ↓reduceIte]
        rw [← Nat.mul_mod, ← pow_succ]
        have : 2 * (e / 2) + 1 = e := by omega
        rw [this]
      · have hbeqo : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeqo, Bool.false_eq_true, ↓reduceIte]
        have : 2 * (e / 2) = e := by omega
        rw [this]

private def checkOne (k : ℕ) : Bool :=
  k < 2 || isPrime361 k || (modPow 10 2 k k != 2 % k)

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => checkOne lo && checkRange (lo + 1) n

private lemma checkRange_spec (lo n k : ℕ) (h : checkRange lo n = true)
    (h1 : lo ≤ k) (h2 : k < lo + n) : checkOne k = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hne : k = lo
    · subst hne; exact h.1
    · exact ih (lo + 1) h.2 (by omega) (by omega)

private lemma cr0 : checkRange 0 100 = true := by decide
private lemma cr1 : checkRange 100 100 = true := by decide
private lemma cr2 : checkRange 200 102 = true := by decide

private lemma checkOne_le301 (k : ℕ) (hk : k ≤ 301) : checkOne k = true := by
  by_cases h1 : k < 100
  · exact checkRange_spec 0 100 k cr0 (by omega) h1
  · by_cases h2 : k < 200
    · exact checkRange_spec 100 100 k cr1 (by omega) h2
    · exact checkRange_spec 200 102 k cr2 (by omega) (by omega)

end OeisA000043H1Proof

open OeisA000043H1Proof in
theorem OMA.solution :
    OMA.R_oeis_a000043_R1_H2_R2_H1_R1.H1 := by
  intro k hlo hle hnp hdvd _ _ _
  exfalso
  have hchk := checkOne_le301 k hle
  unfold checkOne at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
  rcases hchk with (hlt2 | hpr) | hmod
  · omega
  · exact hnp (isPrime361_prime k (by omega) hpr)
  · have hlt : k < 2 ^ 10 := by omega
    rw [modPow_eq 10 2 k k hlt] at hmod
    have hge2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcong : 2 ^ k ≡ 2 [MOD k] := ((Nat.modEq_iff_dvd' hge2).mpr hdvd).symm
    exact hmod hcong
