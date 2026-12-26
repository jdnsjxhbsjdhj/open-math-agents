import OMAReductions.R_mo_268590_R2
import Mathlib

/-!
The mixed-length case starts with at least nine digits. The digit-drop
bound in R2 makes initial lengths through seven a finite search.
For this search the last base has at most six digits, so generating
palindromes there requires at most three independently chosen digits.
-/

namespace FourBaseMixed

open OMA.S_mo_268590

private def palindromes (base : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => (List.range base).map (fun digit => [digit])
  | len + 2 => (List.range base).flatMap (fun digit =>
      (palindromes base len).map (fun row => digit :: (row ++ [digit])))

private theorem digits_mem_palindromes {base : ℕ} {row : List ℕ}
    (palindrome : row.Palindrome) (valid : ∀ d ∈ row, d < base) :
    row ∈ palindromes base row.length := by
  induction palindrome with
  | nil => simp [palindromes]
  | singleton digit =>
    exact List.mem_map.mpr ⟨digit, List.mem_range.mpr (valid digit (by simp)), rfl⟩
  | @cons_concat digit row inner ih =>
    have len : (digit :: (row ++ [digit])).length = row.length + 2 := by simp
    rw [len, palindromes]
    apply List.mem_flatMap.mpr
    refine ⟨digit, List.mem_range.mpr (valid digit (by simp)), List.mem_map.mpr ⟨row, ?_, rfl⟩⟩
    exact ih (fun d mem => valid d (by simp [mem]))

private def shortCandidate (b len number : ℕ) : Prop :=
  let first := b.digits number
  let second := (b + 1).digits number
  let third := (b + 2).digits number
  b ^ len ≤ number ∧ number < b ^ 7 ∧
    first.reverse = first ∧ second.reverse = second ∧ third.reverse = third

private instance (b len number : ℕ) : Decidable (shortCandidate b len number) := by
  unfold shortCandidate
  infer_instance

private def checks (b : ℕ) : Bool :=
  (List.range' 2 5).all (fun len =>
    (palindromes (b + 3) len).all (fun row => decide (¬ shortCandidate b len (Nat.ofDigits (b + 3) row))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checks02 : (List.range' 2 4).all checks = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checks06 : (List.range' 6 4).all checks = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checks10 : (List.range' 10 3).all checks = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checks13 : (List.range' 13 3).all checks = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checks16 : (List.range' 16 2).all checks = true := by decide +kernel

private theorem checks_of_small_base {b : ℕ} (hlo : 2 ≤ b) (hhi : b < 18) : checks b = true := by
  by_cases h6 : b < 6
  · exact List.all_eq_true.mp checks02 b (List.mem_range'_1.mpr ⟨hlo, by omega⟩)
  by_cases h10 : b < 10
  · exact List.all_eq_true.mp checks06 b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : b < 13
  · exact List.all_eq_true.mp checks10 b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h16 : b < 16
  · exact List.all_eq_true.mp checks13 b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp checks16 b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem no_short_mixed {b number : ℕ} (hlo : 2 ≤ b) (hhi : b < 18)
    (drop : ((b + 3).digits number).length < (b.digits number).length)
    (short : (b.digits number).length ≤ 7) (pals : ∀ i < 4, NontrivPalindrome (b + i) number) :
    False := by
  let row := (b + 3).digits number
  have len : row.length < 7 := drop.trans_le short
  have last := pals 3 (by decide)
  have sound : row ∈ palindromes (b + 3) row.length :=
    digits_mem_palindromes (List.Palindrome.of_reverse_eq last.2)
      (fun digit mem => Nat.digits_lt_base (by omega) mem)
  have checked := checks_of_small_base hlo hhi
  unfold checks at checked
  have check := List.all_eq_true.mp checked row.length
    (List.mem_range'_1.mpr ⟨last.1, len⟩)
  have reject : ¬ shortCandidate b row.length (Nat.ofDigits (b + 3) row) :=
    of_decide_eq_true (List.all_eq_true.mp check row sound)
  have h0 : NontrivPalindrome b number := by simpa using pals 0 (by decide)
  have h1 := pals 1 (by decide)
  have h2 := pals 2 (by decide)
  apply reject
  rw [show Nat.ofDigits (b + 3) row = number from Nat.ofDigits_digits _ _]
  exact ⟨(Nat.lt_digits_length_iff (by omega : 1 < b) number).mp drop,
    (Nat.digits_length_le_iff (by omega : 1 < b) number).mp short, h0.2, h1.2, h2.2⟩

end FourBaseMixed

namespace OMA.R_mo_268590_R2_H2_R2

open OMA.S_mo_268590

-- The following parity argument is adapted from mo-268590.R2.
private theorem even_palindrome_dvd_succ {base number : ℕ}
    (pal : NontrivPalindrome base number) (even : Even (base.digits number).length) :
    base + 1 ∣ number := by
  let row := (base.digits number).map (fun digit : ℕ => (digit : ℤ))
  have hpal : row.Palindrome := (List.Palindrome.of_reverse_eq pal.2).map _
  have heven : Even row.length := by simpa [row] using even
  have hdiv : ((base + 1 : ℕ) : ℤ) ∣ (base : ℤ) - (-1) := ⟨1, by push_cast; ring⟩
  rw [Nat.dvd_iff_dvd_ofDigits (base + 1) base (-1) hdiv, Nat.ofDigits_neg_one]
  refine ⟨0, (show row.alternatingSum = 0 from ?_)⟩
  have hrev := row.alternatingSum_reverse
  rw [hpal.reverse_eq, pow_succ', heven.neg_one_pow, mul_one, neg_one_zsmul] at hrev
  exact eq_zero_of_neg_eq hrev.symm

private theorem first_length_odd {b number : ℕ} (hb : 2 ≤ b)
    (first : NontrivPalindrome b number) (second : NontrivPalindrome (b + 1) number) :
    Odd (b.digits number).length := by
  rcases Nat.even_or_odd (b.digits number).length with even | odd
  · exfalso
    have hdiv := even_palindrome_dvd_succ first even
    have hn : number ≠ 0 := by
      rintro rfl
      simpa using second.1
    have hhead : ((b + 1).digits number).head! = 0 := by
      rw [Nat.head!_digits (by omega : b + 1 ≠ 1), Nat.mod_eq_zero_of_dvd hdiv]
    have hlast := congrArg List.head? second.2
    rw [List.head?_reverse, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn)] at hlast
    exact Nat.getLast_digit_ne_zero (b + 1) hn ((List.head!_of_head? hlast.symm).symm.trans hhead)
  · exact odd

/-- The remaining cases ending in an even-length palindrome. -/
def H1 : Prop :=
  ∀ number b : ℕ, 2 ≤ b →
    ((b + 3).digits number).length < (b.digits number).length →
    b < 3 * ((b.digits number).length - 1) → 9 ≤ (b.digits number).length →
    Even ((b + 3).digits number).length → b + 4 ∣ number →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) number)

/-- The remaining cases ending in an odd-length palindrome lose at least two digits. -/
def H2 : Prop :=
  ∀ number b : ℕ, 2 ≤ b →
    ((b + 3).digits number).length + 2 ≤ (b.digits number).length →
    b < 3 * ((b.digits number).length - 1) → 9 ≤ (b.digits number).length →
    Odd ((b + 3).digits number).length →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) number)

theorem main : H1 → H2 → OMA.R_mo_268590_R2.H2 := by
  intro evenLast oddLast number b hb drop bounded pals
  by_cases short : (b.digits number).length ≤ 7
  · exact FourBaseMixed.no_short_mixed hb (by omega) drop short pals
  have h0 : NontrivPalindrome b number := by simpa using pals 0 (by decide)
  obtain ⟨k, hk⟩ := first_length_odd hb h0 (pals 1 (by decide))
  have firstLong : 9 ≤ (b.digits number).length := by omega
  rcases Nat.even_or_odd ((b + 3).digits number).length with even | odd
  · exact evenLast number b hb drop bounded firstLong even
      (even_palindrome_dvd_succ (pals 3 (by decide)) even) pals
  · obtain ⟨l, hl⟩ := odd
    exact oddLast number b hb (by omega) bounded firstLong ⟨l, hl⟩ pals

end OMA.R_mo_268590_R2_H2_R2
