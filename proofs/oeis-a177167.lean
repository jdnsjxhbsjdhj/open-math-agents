import OMAStatements.S_oeis_a177167
import Mathlib

/-!
Proof. `cv`: a (k + 2) = (sum over j of a j * a (k + 1 - j)) + (-1), read off from the list
definition (`ll`, `lc`: the list `aList n` has length n + 1 and entries a 0, ..., a n). So the
generating function F satisfies (1 - X) (F - 1 - X F^2) = X (9 - 10 * X), that is
(1 - X) S^2 = 1 - 5 * X - 32 * X ^ 2 + 40 * X ^ 3 for S = 1 - 2 X F. Differentiating and eliminating S^2
gives a first order linear equation for S (S is not a zero divisor), hence one for F with
polynomial coefficients; the recurrence is its coefficient of X^(m+4).
-/

open PowerSeries OMA.S_oeis_a177167

theorem ll : ∀ n, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, ll (n + 1)]

theorem lc (n i : ℕ) (h : i ≤ n) : (aList n).getD i 0 = a i := by
  induction h with
  | refl => rfl
  | @step n h ih =>
    rcases n with _ | n
    · cases h
      rfl
    · rw [aList, List.getD_append _ _ _ _ (by rw [ll]; exact Nat.lt_succ_of_le h), ih]

theorem cv (k : ℕ) : a (k + 1 + 1) - ∑ j ∈ Finset.range (k + 1 + 1), a j * a (k + 1 - j) = -1 := by
  change (aList (k + 2)).getD (k + 2) 0 - _ = _
  rw [aList, List.getD_append_right _ _ _ _ (by rw [ll])]
  simp (disch := (have := Finset.mem_range.1 ‹_›; omega)) only [ll, Nat.sub_self, List.getD_cons_zero, lc, sub_sub_cancel_left]

theorem OMA.solution : type_of% @OMA.S_oeis_a177167.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : derivative ℤ (OfNat.ofNat k : ℤ⟦X⟧) = 0 :=
    Derivation.map_natCast _ k
  set B := mk fun n => a (n + 1) - ∑ j ∈ Finset.range (n + 1), a j * a (n - j) with hB
  have e1 : mk a = 1 + X * (mk a * mk a + B) := by
    ext (_ | n)
    · simp [a, aList]
    · rw [map_add, coeff_succ_X_mul, map_add, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [hB]
  have e2 : (1 - X) * B = 9 - 10 * X := by
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | n) <;> simp [sub_mul, coeff_succ_X_mul, hB, cv, -eq_intCast] <;> decide
  have hs : (1 - X) * (1 - 2 * X * mk a) ^ 2 = 1 - 5 * X - 32 * X ^ 2 + 40 * X ^ 3 := by
    linear_combination (-4 * X) * ((1 - X) * e1 + X * e2)
  have t (i : ℕ) : coeff i (X * derivative ℤ (mk a)) = i * a i := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have hd := congrArg (derivative ℤ) hs
  simp [z] at hd
  have E : 4 * ((1 - X) * (1 - 5 * X - 32 * X ^ 2 + 40 * X ^ 3) * (mk a + X * derivative ℤ (mk a))
      - (1 + 16 * X - 38 * X ^ 2 + 20 * X ^ 3) * (1 - 2 * X * mk a)) = 0 :=
    (mul_eq_zero.1 (by
      linear_combination (-5 - 64 * X + 120 * X ^ 2) * hs - (1 - 5 * X - 32 * X ^ 2 + 40 * X ^ 3) * hd : (1 - 2 * X * mk a) * (4 * _) = 0)).resolve_left
      fun e => by simpa using congrArg constantCoeff e
  simp only [← map_ofNat (C (R := ℤ))] at E
  have c := congrArg (coeff (m + 4)) E
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, t, coeff_X, -eq_intCast] at c ⊢
  linarith
