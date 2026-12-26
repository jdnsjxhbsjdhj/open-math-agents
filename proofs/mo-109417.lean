import OMAStatements.S_mo_109417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_109417.main := by
  constructor
  · dsimp only
    have hsig : ∀ n : ℕ, ∑ d ∈ n.divisors, d = ArithmeticFunction.sigma 1 n := by
      intro n
      simp [ArithmeticFunction.sigma_apply]
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro n m hcop
      simp_rw [hsig]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    · intro p k hp
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      change (p - 1) * ∑ x ∈ Finset.range (k + 1), p ^ x = p ^ (k + 1) - 1
      have hgeom : ∀ m : ℕ, (p - 1) * ∑ x ∈ Finset.range m, p ^ x = p ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
          have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
          have hp2 : 2 ≤ p := hp.two_le
          calc p ^ m - 1 + (p - 1) * p ^ m
              = (p ^ m - 1) + (p * p ^ m - p ^ m) := by rw [Nat.sub_mul, one_mul]
            _ = p ^ m * p - 1 := by
                have hle : p ^ m ≤ p * p ^ m := Nat.le_mul_of_pos_left _ hp.pos
                rw [mul_comm (p ^ m) p]
                omega
      exact hgeom (k + 1)
  · intro p0 p1 p2e p2o h2e h2o _ he ho h0
    have he0 : p2e = 0 := by linarith
    have ho0 : p2o = 0 := by linarith
    exact ⟨by linarith, by linarith, he0, ho0⟩
