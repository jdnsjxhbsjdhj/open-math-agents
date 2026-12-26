import OMAReductions.R_OeisA243512_conjecture_R2_H2_R1

/-!
Put `s = σ m ≥ m + 1` (as `m > 1`) and `u = 1 + p + ... + p^e ≥ p^e + 1`
(as `e > 0`). The equation gives `n * G = s * u - m * p^e ≥ u > p^e`, and
`G = gcd(m, s u) * gcd(p^e, s) ≤ m * s`. So `p^e < n * m * s`.
-/

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA243512_conjecture_R2_H2_R1.H3 := by
  intro n m p e hm hp he h
  dsimp only at h
  have hm0 : m ≠ 0 := by omega
  have hs : m + 1 ≤ σ 1 m := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.one_mem_divisors.2 hm0
      · exact Nat.mem_divisors_self _ hm0
    have h2 := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
    rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ m)] at h2
    omega
  have hu : p ^ e + 1 ≤ ∑ j ∈ Finset.range (e + 1), p ^ j := by
    have hsub : ({0, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Finset.mem_range]
      omega
    have h2 := Finset.sum_le_sum_of_subset (f := fun j => p ^ j) hsub
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ e)] at h2
    simp only [pow_zero] at h2
    omega
  generalize σ 1 m = s at hs h ⊢
  generalize ∑ j ∈ Finset.range (e + 1), p ^ j = u at hu h
  have hs0 : 0 < s := by omega
  have hG : m.gcd (s * u) * (p ^ e).gcd s ≤ m * s :=
    Nat.mul_le_mul (Nat.gcd_le_left _ (by omega)) (Nat.gcd_le_right _ hs0)
  generalize m.gcd (s * u) * (p ^ e).gcd s = G at hG h
  have f1 : (m + 1) * u ≤ s * u := Nat.mul_le_mul_right u hs
  have f2 : (m + 1) * u = m * u + u := by ring
  have f3 : m * p ^ e ≤ m * u := Nat.mul_le_mul_left m (by omega)
  have f4 : n * G ≤ n * (m * s) := Nat.mul_le_mul_left n hG
  have f5 : n * (m * s) = n * m * s := by ring
  omega
