import FormalConjectures.OEIS.«181084»

open PowerSeries OeisA181084 Finset.Nat

theorem OMA.solution : type_of% @OeisA181084.a_3 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3})] <;>
    (try rintro (_|_|_|_|d)) <;>
    simp [pow_succ, coeff_mul, antidiagonal_succ] <;>
    simp [hannaLog]
  decide +kernel
