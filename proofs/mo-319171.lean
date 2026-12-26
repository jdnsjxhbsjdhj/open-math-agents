import OMAStatements.S_mo_319171

/-!
Source: https://mathoverflow.net/questions/319171
Credit: @Kay0k1

Planar configuration spaces in arity n+1. Given the Arnold product recurrence for Betti numbers, the top rank is n factorial and vanishing in all degrees at least 2p holds exactly when n < 2p. Ranks are natural numbers even over a finite field. No formality assertion.
-/

open OMA.S_mo_319171

theorem OMA.solution : type_of% @OMA.S_mo_319171.main := by
  intro b h0 hz hr n p
  have above : ∀ i k, i < k → b i k = 0 := by
    intro i
    induction i with
    | zero =>
      rintro (_|k) hk
      · omega
      · exact hz k
    | succ i ih =>
      rintro (_|k) hk
      · omega
      · rw [hr, ih (k+1) (by omega), ih k (by omega), mul_zero, add_zero]
  have top : b n n = n.factorial := by
    induction n with
    | zero => simpa using h0 0
    | succ n ih => rw [hr, above n (n+1) (by omega), ih, zero_add, Nat.factorial_succ]
  refine ⟨top, ⟨?_, fun h k hk => above n k (by omega)⟩⟩
  intro h
  by_contra! hn
  exact Nat.factorial_ne_zero n (top.symm.trans (h n hn))
