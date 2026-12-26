import OMAReductions.R_mo_331984_R1_H2_R1

/-!
Proof of `mo-331984.R1.H2.R1.H1`.
Every prime `p ≤ 300` has `2 * p - 1` either a prime power `q ^ e` (19 cases) or
of the form `a ^ i * b ^ j * (a + b - 1)` with distinct primes `a, b` (43 cases),
so the two exclusion hypotheses are vacuously contradictory for all `p ≤ 300`.
-/

namespace OMA.P_mo_331984_R1_H2_R1_H1

private def noDivBin (n : ℕ) : ℕ → ℕ → Bool
  | 0, k => decide (n < k * k) || decide (n % k ≠ 0)
  | d + 1, lo => if n < lo * lo then true else noDivBin n d lo && noDivBin n d (lo + 2 ^ d)

private lemma noDivBin_sound (n : ℕ) : ∀ d lo, noDivBin n d lo = true →
    ∀ x, lo ≤ x → x < lo + 2 ^ d → n < x * x ∨ n % x ≠ 0
  | 0, lo, h, x, h1, h2 => by
    have hx : x = lo := by omega
    subst hx
    simp only [noDivBin, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h
  | d + 1, lo, h, x, h1, h2 => by
    simp only [noDivBin] at h
    by_cases hlt : n < lo * lo
    · left
      have hmul : lo * lo ≤ x * x := Nat.mul_le_mul h1 h1
      omega
    · rw [if_neg hlt, Bool.and_eq_true] at h
      by_cases hmid : x < lo + 2 ^ d
      · exact noDivBin_sound n d lo h.1 x h1 hmid
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
        exact noDivBin_sound n d (lo + 2 ^ d) h.2 x (by omega) (by omega)

private lemma noDivBin_false (n : ℕ) : ∀ d lo, noDivBin n d lo = false →
    ∃ x, lo ≤ x ∧ x * x ≤ n ∧ n % x = 0
  | 0, lo, h => by
    simp only [noDivBin, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_not] at h
    exact ⟨lo, le_refl lo, h.1, h.2⟩
  | d + 1, lo, h => by
    simp only [noDivBin] at h
    by_cases hlt : n < lo * lo
    · rw [if_pos hlt] at h; cases h
    · rw [if_neg hlt, Bool.and_eq_false_iff] at h
      rcases h with h1 | h2
      · exact noDivBin_false n d lo h1
      · obtain ⟨x, hx1, hx2, hx3⟩ := noDivBin_false n d (lo + 2 ^ d) h2
        exact ⟨x, le_trans (Nat.le_add_right lo (2 ^ d)) hx1, hx2, hx3⟩

private def isPrimeBin (d n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < (2 ^ d + 2) ^ 2) && noDivBin n d 2

private lemma isPrimeBin_sound (d n : ℕ) (h : isPrimeBin d n = true) : n.Prime := by
  simp only [isPrimeBin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hbound⟩, hnd⟩ := h
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmlt : n.minFac < 2 + 2 ^ d := by
    by_contra hge
    have hmul : (2 ^ d + 2) * (2 ^ d + 2) ≤ n.minFac * n.minFac :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hbound
    omega
  have hmdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases noDivBin_sound n d 2 hnd n.minFac hm.two_le hmlt with hlt | hne
  · omega
  · exact hne hmdvd

private lemma isPrimeBin_iff (d n : ℕ) (hn : n < (2 ^ d + 2) ^ 2) :
    isPrimeBin d n = true ↔ n.Prime := by
  refine ⟨isPrimeBin_sound d n, fun hp => ?_⟩
  simp only [isPrimeBin, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hp.two_le, hn⟩, ?_⟩
  cases hnd : noDivBin n d 2 with
  | true => rfl
  | false =>
    obtain ⟨x, hx2, hxsq, hxmod⟩ := noDivBin_false n d 2 hnd
    have hdvd : x ∣ n := Nat.dvd_of_mod_eq_zero hxmod
    have hxlt : x < n := by
      have : 2 * x ≤ x * x := Nat.mul_le_mul_right x hx2
      omega
    rcases hp.eq_one_or_self_of_dvd x hdvd with rfl | rfl <;> omega

private def ppWit : ℕ → ℕ × ℕ
  | 2 => (3, 1)
  | 3 => (5, 1)
  | 5 => (3, 2)
  | 7 => (13, 1)
  | 13 => (5, 2)
  | 19 => (37, 1)
  | 31 => (61, 1)
  | 37 => (73, 1)
  | 41 => (3, 4)
  | 61 => (11, 2)
  | 79 => (157, 1)
  | 97 => (193, 1)
  | 139 => (277, 1)
  | 157 => (313, 1)
  | 181 => (19, 2)
  | 199 => (397, 1)
  | 211 => (421, 1)
  | 229 => (457, 1)
  | 271 => (541, 1)
  | _ => (0, 0)

private def abWit : ℕ → ℕ × ℕ × ℕ × ℕ
  | 11 => (3, 5, 1, 0)
  | 17 => (3, 31, 0, 0)
  | 23 => (3, 13, 1, 0)
  | 29 => (3, 17, 1, 0)
  | 43 => (3, 83, 0, 0)
  | 47 => (3, 29, 1, 0)
  | 53 => (3, 5, 1, 1)
  | 59 => (3, 11, 2, 0)
  | 67 => (3, 131, 0, 0)
  | 71 => (3, 139, 0, 0)
  | 73 => (7, 139, 0, 0)
  | 83 => (3, 53, 1, 0)
  | 89 => (5, 173, 0, 0)
  | 101 => (3, 199, 0, 0)
  | 103 => (5, 37, 1, 0)
  | 107 => (3, 211, 0, 0)
  | 109 => (7, 211, 0, 0)
  | 113 => (3, 23, 2, 0)
  | 127 => (3, 251, 0, 0)
  | 131 => (5, 257, 0, 0)
  | 137 => (3, 89, 1, 0)
  | 149 => (3, 31, 2, 0)
  | 151 => (7, 37, 1, 0)
  | 163 => (5, 61, 1, 0)
  | 167 => (3, 109, 1, 0)
  | 173 => (3, 113, 1, 0)
  | 179 => (5, 17, 0, 1)
  | 191 => (3, 379, 0, 0)
  | 193 => (3, 383, 0, 0)
  | 197 => (5, 389, 0, 0)
  | 223 => (3, 443, 0, 0)
  | 227 => (3, 149, 1, 0)
  | 233 => (3, 463, 0, 0)
  | 239 => (3, 157, 1, 0)
  | 241 => (3, 479, 0, 0)
  | 251 => (3, 499, 0, 0)
  | 257 => (3, 17, 3, 0)
  | 263 => (3, 5, 1, 2)
  | 269 => (17, 521, 0, 0)
  | 277 => (7, 73, 1, 0)
  | 281 => (5, 557, 0, 0)
  | 283 => (3, 563, 0, 0)
  | 293 => (3, 13, 1, 1)
  | _ => (0, 0, 0, 0)

private def chk (p : ℕ) : Bool :=
  !isPrimeBin 5 p ||
  (isPrimeBin 5 (ppWit p).1 && decide (0 < (ppWit p).2) &&
    decide (2 * p - 1 = (ppWit p).1 ^ (ppWit p).2)) ||
  (isPrimeBin 5 (abWit p).1 && isPrimeBin 5 (abWit p).2.1 &&
    decide ((abWit p).1 ≠ (abWit p).2.1) &&
    decide (2 * p - 1 = (abWit p).1 ^ (abWit p).2.2.1 * (abWit p).2.1 ^ (abWit p).2.2.2 *
      ((abWit p).1 + (abWit p).2.1 - 1)))

private def chkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chk lo && chkRange (lo + 1) n

private lemma chkRange_sound (lo n : ℕ) (h : chkRange lo n = true) :
    ∀ m, lo ≤ m → m < lo + n → chk m = true := by
  induction n generalizing lo with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    simp only [chkRange, Bool.and_eq_true] at h
    intro m h1 h2
    by_cases heq : m = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

private lemma chk_0 : chkRange 0 20 = true := by decide
private lemma chk_1 : chkRange 20 20 = true := by decide
private lemma chk_2 : chkRange 40 20 = true := by decide
private lemma chk_3 : chkRange 60 20 = true := by decide
private lemma chk_4 : chkRange 80 20 = true := by decide
private lemma chk_5 : chkRange 100 20 = true := by decide
private lemma chk_6 : chkRange 120 20 = true := by decide
private lemma chk_7 : chkRange 140 20 = true := by decide
private lemma chk_8 : chkRange 160 20 = true := by decide
private lemma chk_9 : chkRange 180 20 = true := by decide
private lemma chk_10 : chkRange 200 20 = true := by decide
private lemma chk_11 : chkRange 220 20 = true := by decide
private lemma chk_12 : chkRange 240 20 = true := by decide
private lemma chk_13 : chkRange 260 20 = true := by decide
private lemma chk_14 : chkRange 280 20 = true := by decide
private lemma chk_15 : chkRange 300 1 = true := by decide

private lemma chk_all (m : ℕ) (hlo : 0 ≤ m) (hm : m < 301) : chk m = true := by
  if h0 : m < 20 then
    exact chkRange_sound 0 20 chk_0 m (by omega) h0
  else
  if h1 : m < 40 then
    exact chkRange_sound 20 20 chk_1 m (by omega) h1
  else
  if h2 : m < 60 then
    exact chkRange_sound 40 20 chk_2 m (by omega) h2
  else
  if h3 : m < 80 then
    exact chkRange_sound 60 20 chk_3 m (by omega) h3
  else
  if h4 : m < 100 then
    exact chkRange_sound 80 20 chk_4 m (by omega) h4
  else
  if h5 : m < 120 then
    exact chkRange_sound 100 20 chk_5 m (by omega) h5
  else
  if h6 : m < 140 then
    exact chkRange_sound 120 20 chk_6 m (by omega) h6
  else
  if h7 : m < 160 then
    exact chkRange_sound 140 20 chk_7 m (by omega) h7
  else
  if h8 : m < 180 then
    exact chkRange_sound 160 20 chk_8 m (by omega) h8
  else
  if h9 : m < 200 then
    exact chkRange_sound 180 20 chk_9 m (by omega) h9
  else
  if h10 : m < 220 then
    exact chkRange_sound 200 20 chk_10 m (by omega) h10
  else
  if h11 : m < 240 then
    exact chkRange_sound 220 20 chk_11 m (by omega) h11
  else
  if h12 : m < 260 then
    exact chkRange_sound 240 20 chk_12 m (by omega) h12
  else
  if h13 : m < 280 then
    exact chkRange_sound 260 20 chk_13 m (by omega) h13
  else
  if h14 : m < 300 then
    exact chkRange_sound 280 20 chk_14 m (by omega) h14
  else
    exact chkRange_sound 300 1 chk_15 m (by omega) hm

theorem solve : OMA.R_mo_331984_R1_H2_R1.H1 := by
  intro p hle hp hnoab hnopp
  exfalso
  have hpB : isPrimeBin 5 p = true := (isPrimeBin_iff 5 p (by omega)).mpr hp
  have hc := chk_all p (Nat.zero_le _) (by omega)
  unfold chk at hc
  simp only [hpB, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hq, he⟩, hpeq⟩ | ⟨⟨⟨ha, hb⟩, hne⟩, habeq⟩
  · exact hnopp ⟨(ppWit p).1, (ppWit p).2, isPrimeBin_sound 5 _ hq, he, hpeq⟩
  · exact hnoab ⟨(abWit p).1, (abWit p).2.1, (abWit p).2.2.1, (abWit p).2.2.2,
      isPrimeBin_sound 5 _ ha, isPrimeBin_sound 5 _ hb, hne, habeq⟩

end OMA.P_mo_331984_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_331984_R1_H2_R1.H1 :=
  OMA.P_mo_331984_R1_H2_R1_H1.solve
