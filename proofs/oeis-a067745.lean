import OMAStatements.S_oeis_a067745

-- Earlier proof: First Lean proof by @ShoQo (#23984), following Robert Israel's argument in OEIS.
-- Problem: A067745, the numerator of (3n-2)/(n^(2n-1)(2n-1)4^(n-1)) is the odd part of 3n-2.
-- First Lean proof: ShoQo (#23984).
-- Proof (after Robert Israel's sketch in the entry): write 3n-2 = 2^v * o with o odd.
-- o is coprime to n (a common factor divides 3n - (3n-2) = 2), to 2n-1 (since
-- 3(2n-1) - 2(3n-2) = 1) and to 4, and 2^v <= 3n-2 <= 4^(n-1), so 2^v cancels into the
-- denominator and o / (D / 2^v) is already in lowest terms.
open Nat OMA.S_oeis_a067745
theorem OMA.solution : type_of% @OMA.S_oeis_a067745.main := fun
  | k+1, _ => by
    have ⟨w,j⟩ := le.dest (factorization_le_of_le_pow (by rw [pow_mul]; induction k <;> grind : 3*k+1≤2^(2*k)))
    have e := ordProj_mul_ordCompl_eq_self (3*k+1) 2
    have ⟨u,i⟩ := (coprime_ordCompl prime_two (by omega : 3*k+1≠0)).odd_of_left
    set v := (3*k+1).factorization 2
    rw [i] at e
    zify at e
    rw [a]
    convert Rat.num_div_eq_of_coprime (a:=2*u+1) (b:=(k+1)^(2*k+1)*(2*k+1)*2^w) (by positivity) (Int.isCoprime_iff_gcd_eq_one.1 (.mul_right (.mul_right (.pow_right ⟨1+u*2^v,-3*u,by linear_combination u*e⟩) ⟨-2*2^v,3,by linear_combination -2*e⟩) (.pow_right ⟨1,-u,by ring⟩))) using 2 <;> push_cast
    · rw [show (4:ℚ)^k = 2^v*2^w by rw [←pow_add,j,pow_mul]; norm_num, show 3*((k:ℚ)+1)-2 = (3*k+1:ℤ) by push_cast; ring, ←e, show 2*((k:ℚ)+1)-1=2*k+1 by ring]
      push_cast
      field_simp
      rfl
    exact_mod_cast i
