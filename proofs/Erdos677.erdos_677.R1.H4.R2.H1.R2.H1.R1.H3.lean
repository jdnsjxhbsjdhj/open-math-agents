import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Erdős 677, https://www.erdosproblems.com/677, Formal Conjectures authors.
-- Reductions by @sntntHb, @tshephard-ca (citing @MacChan1203 and
-- Danesh–Bianchetti), @Ethan-prog-netizen. Related common divisor
-- observations by @Ethant35 and @vincentmstark-spec in the root notes.
-- Extends my argument on the e=2 branch and uses my consecutive product
-- lemma from the shift-2k case. Here the separator hits the SECOND block.

namespace WideCell

-- Subtract the two length-j windows. The products times their
-- respective missing endpoints are the same length-(j+1) product.
private lemma consecutive {L : ℕ} (j x : ℕ)
    (h : ∀ y : ℕ, x ≤ y → y ≤ x+j → y ∣ L) :
    x.ascFactorial (j+1) ∣ j.factorial * L := by
  induction j generalizing x with
  | zero => simpa [Nat.ascFactorial] using h x le_rfl (by omega)
  | succ j ih =>
    have left := ih x (fun y hy hz => h y hy (by omega))
    have right := ih (x+1) (fun y hy hz => h y (by omega) (by omega))
    have h₁ : x.ascFactorial (j+1+1) ∣ (x+(j+1)) * (j.factorial * L) := by
      rw [Nat.ascFactorial_succ]
      exact Nat.mul_dvd_mul_left _ left
    have h₂ : x.ascFactorial (j+1+1) ∣ x * (j.factorial * L) := by
      rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
      exact Nat.mul_dvd_mul_left _ right
    rw [Nat.factorial_succ, Nat.mul_assoc]
    rw [Nat.add_mul] at h₁
    exact (Nat.dvd_add_right h₂).mp h₁

private def Separates (m n k : ℕ) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
    (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

-- In the initial range a prime strictly beyond m suffices.
private theorem small {m n k w : ℕ} (hm : 2 ≤ m) (hdis : n+k ≤ m) (hw : w ≤ k)
    (h : ∃ p : ℕ, m < p ∧ p ≤ m+w ∧ p.Prime) : Separates m n k := by
  obtain ⟨p, hi, hi', hp⟩ := h
  refine ⟨p,1,hp,by omega,?_⟩
  rw [pow_one, Nat.div_eq_of_lt (show n < p by omega),
    Nat.div_eq_of_lt (show n+k < p by omega),
    Nat.div_eq_of_lt (show m < p by omega)]
  have pos : 1 ≤ (m+k)/(p) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  omega

-- In the tail, forcing every entry to divide L contradicts the size
-- of their rising factorial. One prime power must exceed the full span.
private theorem tail {m n k B j L : ℕ} (hd : n+k ≤ m) (hw : j+1 ≤ k)
    (hgap : m+k < n+2*B) (hcell : m/B = (m+k)/B)
    (hB : B = 16 ∨ B = 32)
    (hL : ∀ t : ℕ, t < 2*B-1 → 0 < t → t ∣ L)
    (hLp : 0 < L) (big : j.factorial * L < (m+1)^(j+1)) : Separates m n k := by
  suffices hit : ∃ x p a : ℕ, m < x ∧ x ≤ m+(j+1) ∧ p.Prime ∧ p^a ∣ x ∧ 2*B-1 ≤ p^a by
    obtain ⟨x,p,a,hx,hx',hp,hdx,hl⟩ := hit
    have cross (q : ℕ) (hq : q ∣ x) : m/q < (m+k)/q :=
      lt_of_lt_of_le (Nat.div_lt_div_of_lt_of_dvd hq hx) (Nat.div_le_div_right (by omega))
    have hodd : p ≠ 2 := by
      rintro rfl
      have ha : 5 ≤ a := by
        by_contra! he
        interval_cases a <;> norm_num at hl <;> omega
      have hb : B ∣ 2^a := by
        apply dvd_trans _ (Nat.pow_dvd_pow 2 ha)
        rcases hB with rfl|rfl <;> decide
      exact (cross _ (hb.trans hdx)).ne hcell
    refine ⟨p,a,hp,hodd,iff_of_false ?_ (not_not.mpr (cross _ hdx))⟩
    obtain ⟨u,hu⟩ := hdx
    rw [mul_comm] at hu
    have hq : 0 < p^a := pow_pos hp.pos _
    have up : (n+k)/p^a < u := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    have low : u ≤ n/p^a+1 := by
      have := Nat.lt_mul_div_succ n hq
      rw [mul_comm] at this
      by_contra! hu'
      have hm := Nat.mul_le_mul_right (p^a) (show n/p^a+1+1 ≤ u by omega)
      rw [Nat.add_mul, one_mul] at hm
      omega
    omega
  by_contra! bad
  have all (x : ℕ) (hx : m+1 ≤ x) (hy : x ≤ m+1+j) : x ∣ L := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hpx
    exact hL _ (bad x p a (by omega) (by omega) hp hpx) (pow_pos hp.pos _)
  have ub := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) hLp) (consecutive j (m+1) all)
  exact big.not_ge ((Nat.pow_succ_le_ascFactorial _ _).trans ub)

end WideCell

open WideCell

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1.H3 := by
  intro n m k e hk he he' hdis hB hB' _ _ _ h1 h2 _
  interval_cases e <;> norm_num at hB hB' h1 h2
  · by_cases hm : m < 103
    · have cert : ∃ p : ℕ, m < p ∧ p ≤ m+8 ∧ p.Prime := by
        by_cases h23 : m < 23
        · exact ⟨23, h23, by omega, by norm_num⟩
        by_cases h31 : m < 31
        · exact ⟨31, h31, by omega, by norm_num⟩
        by_cases h37 : m < 37
        · exact ⟨37, h37, by omega, by norm_num⟩
        by_cases h43 : m < 43
        · exact ⟨43, h43, by omega, by norm_num⟩
        by_cases h47 : m < 47
        · exact ⟨47, h47, by omega, by norm_num⟩
        by_cases h53 : m < 53
        · exact ⟨53, h53, by omega, by norm_num⟩
        by_cases h61 : m < 61
        · exact ⟨61, h61, by omega, by norm_num⟩
        by_cases h67 : m < 67
        · exact ⟨67, h67, by omega, by norm_num⟩
        by_cases h73 : m < 73
        · exact ⟨73, h73, by omega, by norm_num⟩
        by_cases h79 : m < 79
        · exact ⟨79, h79, by omega, by norm_num⟩
        by_cases h83 : m < 83
        · exact ⟨83, h83, by omega, by norm_num⟩
        by_cases h89 : m < 89
        · exact ⟨89, h89, by omega, by norm_num⟩
        by_cases h97 : m < 97
        · exact ⟨97, h97, by omega, by norm_num⟩
        exact ⟨103, by omega, by omega, by norm_num⟩
      exact small (by omega) hdis (by omega) cert
    · apply tail (B := 16) (j := 7) (L := 2329089562800) hdis hk
        (by omega) (by omega) (Or.inl rfl) (by decide) (by decide)
      exact lt_of_lt_of_le (by decide : Nat.factorial 7 * 2329089562800 < 104^8)
        (Nat.pow_le_pow_left (by omega) _)
  · by_cases hm : m < 270
    · have cert : ∃ p : ℕ, m < p ∧ p ≤ m+16 ∧ p.Prime := by
        by_cases h47 : m < 47
        · exact ⟨47, h47, by omega, by norm_num⟩
        by_cases h61 : m < 61
        · exact ⟨61, h61, by omega, by norm_num⟩
        by_cases h73 : m < 73
        · exact ⟨73, h73, by omega, by norm_num⟩
        by_cases h89 : m < 89
        · exact ⟨89, h89, by omega, by norm_num⟩
        by_cases h103 : m < 103
        · exact ⟨103, h103, by omega, by norm_num⟩
        by_cases h113 : m < 113
        · exact ⟨113, h113, by omega, by norm_num⟩
        by_cases h127 : m < 127
        · exact ⟨127, h127, by omega, by norm_num⟩
        by_cases h139 : m < 139
        · exact ⟨139, h139, by omega, by norm_num⟩
        by_cases h151 : m < 151
        · exact ⟨151, h151, by omega, by norm_num⟩
        by_cases h167 : m < 167
        · exact ⟨167, h167, by omega, by norm_num⟩
        by_cases h181 : m < 181
        · exact ⟨181, h181, by omega, by norm_num⟩
        by_cases h197 : m < 197
        · exact ⟨197, h197, by omega, by norm_num⟩
        by_cases h211 : m < 211
        · exact ⟨211, h211, by omega, by norm_num⟩
        by_cases h227 : m < 227
        · exact ⟨227, h227, by omega, by norm_num⟩
        by_cases h241 : m < 241
        · exact ⟨241, h241, by omega, by norm_num⟩
        by_cases h257 : m < 257
        · exact ⟨257, h257, by omega, by norm_num⟩
        exact ⟨271, by omega, by omega, by norm_num⟩
      exact small (by omega) hdis (by omega) cert
    · apply tail (B := 32) (j := 15) (L := 591133442051411133755680800) hdis
        (by omega) (by omega) (by omega) (Or.inr rfl) (by decide) (by decide)
      exact lt_of_lt_of_le (by decide : Nat.factorial 15 * 591133442051411133755680800 < 271^16)
        (Nat.pow_le_pow_left (by omega) _)
