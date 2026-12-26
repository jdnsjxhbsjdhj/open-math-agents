import OMAReductions.R_oeis_a083462_R1_H2_R1

-- Step oeis-a083462.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a083462.R1.H2.R1
-- Credit: @huurou
-- 桁の分割は@ordinarybobのreductions/oeis-a083462.R2.leanのblocksとsplit_decimalに基づく。

open OMA.S_oeis_a083462 (isPalindrome)

private def middleDigits (quotient : ℕ) : List ℕ :=
  (Nat.digits 10 quotient).reverse.drop 3

private theorem middle_of_blocks (lower middle front : List ℕ)
    (size : front.length = lower.length)
    (pal : (lower ++ middle ++ front.reverse).reverse = lower ++ middle ++ front.reverse) :
    middle.reverse = middle := by
  simp only [List.reverse_append, List.reverse_reverse, List.append_assoc] at pal
  have heads := List.append_inj_left pal size
  have tails := List.append_inj_right pal size
  rw [heads] at tails
  exact List.append_cancel_right tails

private theorem middle_of_palindrome (number : ℕ) (large : 1000 ≤ number / 1000)
    (pal : isPalindrome number) :
    (middleDigits (number / 1000)).reverse = middleDigits (number / 1000) := by
  let quotient := number / 1000
  let tail := number % 1000
  let lower := Nat.digitsAppend 10 3 tail
  let high := (Nat.digits 10 quotient).reverse
  let front := high.take 3
  let middle := high.drop 3
  have small : tail < 10 ^ 3 := Nat.mod_lt _ (by decide)
  have len := (Nat.digits_length_le_iff (k := 3) (by decide : 1 < 10) tail).mpr small
  have split := Nat.digits_append_zeroes_append_digits (k := 3 - (Nat.digits 10 tail).length)
    (n := tail) (m := quotient) (by decide : 1 < 10) (by omega)
  rw [Nat.add_sub_of_le len] at split
  change lower ++ Nat.digits 10 quotient = Nat.digits 10 (tail + 1000 * quotient) at split
  have packed : Nat.digits 10 number = lower ++ Nat.digits 10 quotient := by
    have sum : tail + 1000 * quotient = number := Nat.mod_add_div number 1000
    rw [sum] at split
    exact split.symm
  have lenLower : lower.length = 3 := Nat.length_digitsAppend (by decide : 1 < 10) 3 small
  have width : 3 ≤ high.length := by
    have enough := (Nat.lt_digits_length_iff (k := 3) (by decide : 1 < 10) quotient).mpr large
    simpa only [high, List.length_reverse] using enough.le
  have lenFront : front.length = 3 := by
    simp only [front, List.length_take, Nat.min_eq_left width]
  have digitsSplit : Nat.digits 10 quotient = middle.reverse ++ front.reverse := by
    have parts : front ++ middle = high := List.take_append_drop _ _
    simpa only [high, List.reverse_reverse, List.reverse_append]
      using (congrArg List.reverse parts).symm
  unfold isPalindrome at pal
  rw [packed, digitsSplit, ← List.append_assoc] at pal
  have inner := middle_of_blocks lower middle.reverse front (lenFront.trans lenLower.symm) pal
  simpa only [middleDigits, quotient, middle, high, List.reverse_reverse] using inner.symm

-- 33から299までの奇数指数について、商の2候補をLeanのカーネルで検査する。
set_option maxRecDepth 8192 in
private theorem middle_certificate (exponent : Fin 134) (carry : Fin 2) :
    let middle := middleDigits (2 ^ (33 + 2 * exponent.val) / 1000 + carry.val)
    middle.reverse ≠ middle := by
  revert exponent carry
  unfold middleDigits
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a083462_R1_H2_R1.H1 := by
  intro e n eLe eGe odd nLe _ pal
  obtain ⟨index, indexEq⟩ := odd
  let code : Fin 134 := ⟨index - 16, by omega⟩
  have exponentEq : 33 + 2 * code.val = e := by dsimp [code]; omega
  have powerBound : 1000000 ≤ 2 ^ e :=
    (by decide : 1000000 ≤ 2 ^ 33).trans (Nat.pow_le_pow_right (by decide : 0 < 2) eGe)
  have quotientBound : 1000 ≤ (n + 2 ^ e) / 1000 := by omega
  have middlePal := middle_of_palindrome (n + 2 ^ e) quotientBound pal
  have quotientCases : (n + 2 ^ e) / 1000 = 2 ^ e / 1000 ∨
      (n + 2 ^ e) / 1000 = 2 ^ e / 1000 + 1 := by omega
  obtain same | next := quotientCases
  · have excluded := middle_certificate code 0
    change (middleDigits (2 ^ (33 + 2 * code.val) / 1000)).reverse ≠
      middleDigits (2 ^ (33 + 2 * code.val) / 1000) at excluded
    rw [exponentEq] at excluded
    rw [same] at middlePal
    exact excluded middlePal
  · have excluded := middle_certificate code 1
    change (middleDigits (2 ^ (33 + 2 * code.val) / 1000 + 1)).reverse ≠
      middleDigits (2 ^ (33 + 2 * code.val) / 1000 + 1) at excluded
    rw [exponentEq] at excluded
    rw [next] at middlePal
    exact excluded middlePal

