import OMAStatements.S_mo_365467
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365467.main := by
  constructor
  · intro n hn
    constructor
    · intro hp p hpp hsq hdvd
      have heq := (hp.eq_one_or_self_of_dvd p hdvd).resolve_left hpp.ne_one
      subst heq
      nlinarith [hpp.two_le]
    · intro hno
      by_contra hnp
      let p := n.minFac
      exact hno p (Nat.minFac_prime (by omega)) (by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp) (Nat.minFac_dvd n)
  · intro n N B hn hB p hsq
    by_contra hgt
    push Not at hgt
    nlinarith
