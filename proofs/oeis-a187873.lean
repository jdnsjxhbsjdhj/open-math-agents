import OMAStatements.S_oeis_a187873

-- Galois connection: the value a n is below b iff at least two primes lie in (n^2, b); grind counts up to n^2 + 4.
open OMA.S_oeis_a187873 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a187873.main := forall₂_and.1 fun n h => by
  have i b := @lt_nth_iff_count_lt (fun p => p.Prime ∧ n ^ 2 < p) _
    ((infinite_setOfPred_prime.sdiff (Set.finite_Iic _)).mono fun _ => .imp_right not_le.1) 1 b
  grind (splits := 30) [a, A080149, Prime.eq_two_or_odd, count_of_forall_not, i (n ^ 2 + 4),
    Nat.pow_le_pow_left h 2]
