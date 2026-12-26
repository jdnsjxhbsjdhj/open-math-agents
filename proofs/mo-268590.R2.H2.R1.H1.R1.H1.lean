import OMAReductions.R_mo_268590_R2_H2_R1_H1_R1

-- Step mo-268590.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction mo-268590.R2.H2.R1.H1.R1
-- Credit: @remuonageru

open OMA.S_mo_268590

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-268590.R2.H2.R1.lean
-- Alternating-sum and odd-length lemmas by @xmx-114514.
/-- An even-length palindrome in base b is divisible by b + 1.
This is the alternating-sum argument used in the upstream reductions. -/
private theorem evenLengthDvdNextBase {b N : ℕ} (h : NontrivPalindrome b N)
    (he : Even (Nat.digits b N).length) : b + 1 ∣ N := by
  let digits := (Nat.digits b N).map (fun d : ℕ => (d : ℤ))
  have hpal : digits.Palindrome := (List.Palindrome.of_reverse_eq h.2).map _
  have he' : Even digits.length := by simpa [digits] using he
  have hdvd : ((b + 1 : ℕ) : ℤ) ∣ (b : ℤ) - (-1) := ⟨1, by push_cast; ring⟩
  rw [Nat.dvd_iff_dvd_ofDigits (b + 1) b (-1) hdvd, Nat.ofDigits_neg_one]
  refine ⟨0, (show digits.alternatingSum = 0 from ?_)⟩
  have hreverse := digits.alternatingSum_reverse
  rw [hpal.reverse_eq, pow_succ', he'.neg_one_pow, mul_one, neg_one_zsmul] at hreverse
  exact eq_zero_of_neg_eq hreverse.symm

private theorem oddLengthWithNext {b N : ℕ} (hb : 2 ≤ b) (h : NontrivPalindrome b N)
    (hnext : NontrivPalindrome (b + 1) N) : Odd (Nat.digits b N).length := by
  rcases Nat.even_or_odd (Nat.digits b N).length with he | ho
  · exfalso
    have hdvd := evenLengthDvdNextBase h he
    have hpos : N ≠ 0 := by
      intro hzero
      simpa [hzero] using hnext.1
    have hhead : (Nat.digits (b + 1) N).head! = 0 := by
      rw [Nat.head!_digits (by omega : b + 1 ≠ 1), Nat.mod_eq_zero_of_dvd hdvd]
    have hlast := congrArg List.head? hnext.2
    rw [List.head?_reverse, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hpos)] at hlast
    exact Nat.getLast_digit_ne_zero (b + 1) hpos
      ((List.head!_of_head? hlast.symm).symm.trans hhead)
  · exact ho

-- A three-position palindrome is controlled by just two bounded variables.
private lemma pairForm {b N : ℕ} (hb : 1 < b) (hp : NontrivPalindrome b N)
    (hlen : (Nat.digits b N).length = 3) :
    ∃ a c : ℕ, a < b ∧ c < b ∧ N = a + b * (c + b * a) := by
  obtain ⟨a, c, z, hd⟩ := List.length_eq_three.mp hlen
  have hz : z = a := by simpa [hd] using congrArg List.head! hp.2
  subst z
  refine ⟨a, c, Nat.digits_lt_base (m := N) hb ?_, Nat.digits_lt_base (m := N) hb ?_, ?_⟩
  · simp [hd]
  · simp [hd]
  · simpa [hd, Nat.ofDigits] using (Nat.ofDigits_digits b N).symm

-- Three consecutive three-digit palindromes require starting base at least six.
set_option maxHeartbeats 1200000 in
private lemma smallTriple {b N : ℕ} (hb : 2 ≤ b) (hsmall : b < 6) (hN : 0 < N)
    (hp : ∀ i < 4, NontrivPalindrome (b + i) N)
    (hlen : ∀ i ≤ 2, (Nat.digits (b + i) N).length = 3) : False := by
  obtain ⟨a, c, ha, hc, h⟩ := pairForm (by omega) (hp 0 (by decide)) (hlen 0 (by decide))
  obtain ⟨u, v, hu, hv, g⟩ := pairForm (by omega) (hp 1 (by decide)) (hlen 1 (by decide))
  obtain ⟨x, y, hx, hy, f⟩ := pairForm (by omega) (hp 2 (by decide)) (hlen 2 (by decide))
  interval_cases b <;> norm_num at ha hc h hu hv g hx hy f <;>
    interval_cases a <;> interval_cases c <;> omega

theorem OMA.solution : OMA.R_mo_268590_R2_H2_R1_H1_R1.H1 := by
  intro N b hN hb hdrop hsmall heq hp
  have h0 : NontrivPalindrome b N := hp 0 (by decide)
  have hodd := oddLengthWithNext hb h0 (hp 1 (by decide))
  have hlow := (hp 3 (by decide)).1
  have hb' : 1 < b := hb
  have h2 : 1 < b + 2 := by omega
  -- If there are at least five digits in the third base, that base is four.
  -- The number would then have far fewer digits in base four than in base two.
  have hlen : (Nat.digits b N).length = 3 := by
    by_contra hn
    obtain ⟨k, hk⟩ := hodd
    have h4 : (b+2)^4 ≤ N := (Nat.lt_digits_length_iff h2 N).mp (by omega)
    have hb2 : b = 2 := by
      by_contra hne
      have hge := Nat.pow_le_pow_left (show 5 ≤ b+2 by omega) 4
      omega
    subst b
    have h5 := (Nat.digits_length_le_iff (b := 2+2) (k := 5) (by decide) N).mpr
      (by norm_num; omega)
    have h6 := (Nat.lt_digits_length_iff (b := 2) (k := 5) (by decide) N).mpr
      (by norm_num at h4 ⊢; omega)
    omega
  have hlo : (b + 2)^2 ≤ N := (Nat.lt_digits_length_iff h2 N).mp (by omega)
  have hhi : N < b^3 := (Nat.digits_length_le_iff hb' N).mp hlen.le
  apply smallTriple hb (by omega) (lt_of_lt_of_le (by positivity) hlo) hp
  intro i hi
  have hbi : 1 < b+i := by omega
  apply Nat.le_antisymm
  · exact (Nat.digits_length_le_iff hbi N).mpr
      (hhi.trans_le (Nat.pow_le_pow_left (by omega) 3))
  · exact (Nat.lt_digits_length_iff hbi N).mpr
      ((Nat.pow_le_pow_left (by omega) 2).trans hlo)
