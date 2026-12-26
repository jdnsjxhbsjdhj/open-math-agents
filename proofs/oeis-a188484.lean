import OMAStatements.S_oeis_a188484
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- The smallest counterexample to Kravitz's conjecture is listed in OEIS A188486.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188484.main) := by
  intro h
  apply h 550564 (by decide)
  refine ⟨101, ?_⟩
  rw [OMA.S_oeis_a188484.abundance, ← Nat.cast_sum,
    show (550564 : ℕ) = 4 * (49 * 2809) by decide,
    (by decide : Nat.Coprime 4 (49 * 2809)).sum_divisors_mul,
    (by decide : Nat.Coprime 49 2809).sum_divisors_mul]
  decide +kernel
