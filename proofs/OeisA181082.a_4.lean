import FormalConjectures.OEIS.«181082»

open PowerSeries OeisA181082 Finset.Nat

theorem OMA.solution : type_of% @OeisA181082.a_4 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3,4})] <;>
    (try rintro (_|_|_|_|_|_)) <;>
    simp [pow_succ, coeff_mul, antidiagonal_succ] <;>
    simp [hannaLog]
  decide +kernel
